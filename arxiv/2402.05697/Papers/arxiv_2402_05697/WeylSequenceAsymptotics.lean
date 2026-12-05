module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.BranchDerivativeAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Weyl-Sequence Asymptotics and Erratum 4 Counterexample (Eq. (2.9))

This module derives the Eq. (2.9) asymptotics for the Weyl sequence $M_{k1}, M_{k2}$ and refutes
the omitted constant exponential shift factor in the printed Branch 2 formula of Eq. (2.9) in
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `weylRes_branch1_asymptotics`, `tendsto_weylRes_branch1`:
  Eq. (2.9) for Branch 1, $M_{k1} = \frac{2}{a_1^2 l_1}(1 + O(1/k))$.
* `weylRes_branch2_asymptotics`, `tendsto_weylRes_branch2_zero`:
  repaired Eq. (2.9) for Branch 2 including the missing $\exp(2 i C_2 a_1 l_1)$ shift factor, and
  exponential decay $M_{k2} \to 0$.
* `counterexample_literal_weylM_k2_asymptotics_fails`:
  refutation of the literal printed Branch 2 asymptotic formula of Eq. (2.9) on
  `zeroPotentialJumpSL`, where the ratio converges to $\exp(-4\arctan 2) < 1/4 \ne 1$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 251–260 (Eq. (2.9)).

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), lines 255–257 (Eq. (2.9),
  statement discrepancy): the printed asymptotics for $M_{k2}$ omits the constant factor
  $\exp(2 i C_2 a_1 l_1)$ coming from the shift $C_2$ in $\rho_{k2} = k\pi/(a_2 l_2) + C_2 +
  O(1/k)$.
  On `zeroPotentialJumpSL` ($a_1 = 2i$, $a_2 = 1$, $l_1 = l_2 = 1$, $d_1 = 1$), this factor equals
  $\exp(-4\arctan 2) < 1/4 \ne 1$, refuting the literal printed asymptotic ratio
  (`counterexample_literal_weylM_k2_asymptotics_fails`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

private lemma norm_inv_sub_one_le_of_norm_sub_one_le {u : ℂ} {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hu : ‖u - 1‖ ≤ ε) :
    u ≠ 0 ∧ ‖u⁻¹ - 1‖ ≤ 2 * ε := by
  have hge : 1 / 2 ≤ ‖u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - u)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hu_ne, ?_⟩
  have hid : u⁻¹ - 1 = -(u - 1) / u := by field_simp [hu_ne]; ring
  rw [hid, norm_div, norm_neg]
  calc
    ‖u - 1‖ / ‖u‖ ≤ ε / (1 / 2) :=
      div_le_div₀ ((norm_nonneg _).trans hu) hu (by norm_num) hge
    _ = 2 * ε := by ring

private lemma norm_div_sub_one_le_of_norm_sub_one_le {u v : ℂ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₂_half : ε₂ ≤ 1 / 2)
    (hu : ‖u - 1‖ ≤ ε₁) (hv : ‖v - 1‖ ≤ ε₂) :
    v ≠ 0 ∧ ‖u / v - 1‖ ≤ 2 * (ε₁ + ε₂) := by
  obtain ⟨hv_ne, _⟩ := norm_inv_sub_one_le_of_norm_sub_one_le hε₂_half hv
  have hv_ge : 1 / 2 ≤ ‖v‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - v)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith
  refine ⟨hv_ne, ?_⟩
  have hid : u / v - 1 = ((u - 1) - (v - 1)) / v := by field_simp [hv_ne]; ring
  rw [hid, norm_div]
  have hnum : ‖(u - 1) - (v - 1)‖ ≤ ε₁ + ε₂ := (norm_sub_le _ _).trans (add_le_add hu hv)
  calc
    ‖(u - 1) - (v - 1)‖ / ‖v‖ ≤ (ε₁ + ε₂) / (1 / 2) :=
      div_le_div₀ (by linarith) hnum (by norm_num) hv_ge
    _ = 2 * (ε₁ + ε₂) := by ring

private lemma norm_mul_sub_one_le_of_norm_sub_one_le {u v : ℂ} {ε₁ ε₂ : ℝ}
    (hε₁_le : ε₁ ≤ 1) (hu : ‖u - 1‖ ≤ ε₁) (hv : ‖v - 1‖ ≤ ε₂) :
    ‖u * v - 1‖ ≤ ε₁ + 2 * ε₂ := by
  have hu_le : ‖u‖ ≤ 2 := by
    have htri : ‖u‖ ≤ ‖u - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (u - 1) 1
    rw [norm_one] at htri
    linarith
  have hid : u * v - 1 = (u - 1) + u * (v - 1) := by ring
  rw [hid]
  calc
    ‖(u - 1) + u * (v - 1)‖ ≤ ‖u - 1‖ + ‖u‖ * ‖v - 1‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ε₁ + 2 * ε₂ := add_le_add hu (mul_le_mul hu_le hv (norm_nonneg _) (by norm_num))

/-- **Eq. (2.9a)**: First-branch Weyl-number asymptotics
`M_{k1} = 2 / (a₁² l₁) + O(1 / k)` as `k → ∞`. -/
theorem weylRes_branch1_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      ‖weylRes L (L.lambdaBranch1 k) - 2 / (L.a₁ ^ 2 * (L.l₁ : ℂ))‖ ≤ C / (k : ℝ) := by
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
  obtain ⟨k₁, C₁, hC₁, hΔ₀⟩ := charDeltaZero_branch1_asymptotics L
  obtain ⟨k₂, C₂, hC₂, hΔ'⟩ := deriv_charDelta_branch1_asymptotics L
  set k₀ : ℕ := max (max k₁ k₂) (Nat.ceil (2 * C₂) + 1)
  set C : ℝ := ‖(2 : ℂ) / (L.a₁ ^ 2 * (L.l₁ : ℂ))‖ * (2 * (C₁ + C₂))
  refine ⟨k₀, C, by positivity, fun k hk ↦ ?_⟩
  have hk₁ : k₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk₂ : k₂ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hnat : 1 ≤ k := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hk)
    exact_mod_cast hnat
  have hC₂_half : C₂ / (k : ℝ) ≤ 1 / 2 := by
    have hnat : Nat.ceil (2 * C₂) + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hcast : ((Nat.ceil (2 * C₂) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    have h1 : 2 * C₂ ≤ (k : ℝ) := by linarith [Nat.le_ceil (2 * C₂)]
    rw [div_le_iff₀ hk_pos]; linarith
  set lead_num : ℂ := -(L.omegaMinusL / (2 * L.a₁)) *
    Complex.exp (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ)) *
    Complex.exp (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ))
  set lead_den : ℂ := -(L.a₁ * (L.l₁ : ℂ) * L.omegaMinusL / 4) *
    Complex.exp (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ)) *
    Complex.exp (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ))
  obtain ⟨_, hq⟩ := norm_div_sub_one_le_of_norm_sub_one_le (div_nonneg hC₁ hk_pos.le)
    (div_nonneg hC₂ hk_pos.le) hC₂_half (hΔ₀ k hk₁) (hΔ' k hk₂)
  have hlead_ratio : lead_num / lead_den = 2 / (L.a₁ ^ 2 * (L.l₁ : ℂ)) := by
    dsimp only [lead_num, lead_den]
    have hE2 := Complex.exp_ne_zero (-Complex.I * L.rhoBranch1 k * L.a₂ * (L.l₂ : ℂ))
    have hE1 := Complex.exp_ne_zero (Complex.I * L.rhoBranch1 k * L.a₁ * (L.l₁ : ℂ))
    field_simp [L.ha₁_ne, hl₁_ne, hwm, hE1, hE2]
    ring
  have hlead_den_ne : lead_den ≠ 0 := by
    dsimp only [lead_den]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero L.ha₁_ne hl₁_ne) hwm) (by norm_num)))
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hlead_num_ne : lead_num ≠ 0 := by
    dsimp only [lead_num]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hwm
      (mul_ne_zero two_ne_zero L.ha₁_ne))) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hweyl_eq : weylRes L (L.lambdaBranch1 k) - 2 / (L.a₁ ^ 2 * (L.l₁ : ℂ)) =
      (2 / (L.a₁ ^ 2 * (L.l₁ : ℂ))) *
        ((L.charDeltaZero (L.lambdaBranch1 k) / lead_num) /
          (deriv L.charDelta (L.lambdaBranch1 k) / lead_den) - 1) := by
    rw [weylRes_apply, ← hlead_ratio]
    field_simp [hlead_num_ne, hlead_den_ne]
  rw [hweyl_eq, norm_mul]
  calc
    ‖(2 : ℂ) / (L.a₁ ^ 2 * (L.l₁ : ℂ))‖ *
        ‖(L.charDeltaZero (L.lambdaBranch1 k) / lead_num) /
          (deriv L.charDelta (L.lambdaBranch1 k) / lead_den) - 1‖
        ≤ ‖(2 : ℂ) / (L.a₁ ^ 2 * (L.l₁ : ℂ))‖ * (2 * (C₁ / (k : ℝ) + C₂ / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ = C / (k : ℝ) := by dsimp only [C]; ring

/-- Limit corollary of Eq. (2.9a): `M_{k1} → 2 / (a₁² l₁)` as `k → ∞`. -/
theorem tendsto_weylRes_branch1 (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    Tendsto (fun k : ℕ ↦ weylRes L (L.lambdaBranch1 k)) atTop
      (𝓝 (2 / (L.a₁ ^ 2 * (L.l₁ : ℂ)))) := by
  obtain ⟨k₀, C, hC, hasymp⟩ := weylRes_branch1_asymptotics L
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max k₀ (Nat.ceil (C / ε) + 1), fun k hk ↦ ?_⟩
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hnat : 1 ≤ k := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hk)
    exact_mod_cast hnat
  have hk_gt : C / ε < (k : ℝ) := by
    have hnat : Nat.ceil (C / ε) + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hcast : ((Nat.ceil (C / ε) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C / ε)]
  rw [dist_eq_norm]
  exact (hasymp k hk₀).trans_lt ((div_lt_iff₀ hk_pos).mpr
    (((div_lt_iff₀ hε).mp hk_gt).trans_eq (mul_comm _ _)))

/-- **Repaired Eq. (2.9b)**: Second-branch Weyl-number asymptotics including the exact shift factor
`exp(2 i C₂ a₁ l₁)` omitted in the printed formula of `main.tex`, lines 255–257. -/
theorem weylRes_branch2_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr₂ : 0 < r₂)
    (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) :
    let α : ℝ := φ₁ - φ₂ + Real.pi / 2
    Real.cos α < 0 ∧
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      let lead : ℂ :=
        (8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))) *
          Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * (L.l₁ : ℂ)) *
          Complex.exp (((2 * (k : ℝ) * Real.pi * r₁ * L.l₁ / (r₂ * L.l₂) : ℝ) : ℂ) *
            ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)))
      ‖weylRes L (L.lambdaBranch2 k) / lead - 1‖ ≤ C / (k : ℝ) := by
  intro α
  have hcos_neg : Real.cos α < 0 := by
    have hcos_eq : Real.cos α = -Real.sin (φ₁ - φ₂) := by
      dsimp only [α]; exact Real.cos_add_pi_div_two (φ₁ - φ₂)
    rw [hcos_eq]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  refine ⟨hcos_neg, ?_⟩
  let F := canonicalBirkhoffSectorFSS L
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  obtain ⟨k_rho, C_ρ, hC_ρ, hrho⟩ := rhoBranch2_asymptotics L F
  obtain ⟨k₁, C₁, hC₁, hphiT⟩ := phiRight_T_branch2_asymptotics L
  obtain ⟨k₂, C₂, hC₂, hΔ'⟩ := deriv_charDelta_branch2_asymptotics L
  set β₁ : ℂ := -2 * Complex.I * L.a₁ * (L.l₁ : ℂ)
  set β₂ : ℂ := 2 * Complex.I * L.a₂ * (L.l₂ : ℂ)
  set C_e1 : ℝ := 2 * ‖β₁‖ * C_ρ
  set C_e2 : ℝ := 2 * ‖β₂‖ * C_ρ
  set C_ab : ℝ := C₁ + 2 * C₂
  set C_cd : ℝ := C_e1 + 2 * C_e2
  set C_prod : ℝ := C_ab + 2 * C_cd
  set C_out : ℝ := 2 * C_prod
  set k₀ : ℕ := max (max (max k_rho k₁) k₂)
    (max (max (Nat.ceil (C_ρ * (‖β₁‖ + ‖β₂‖ + 1)) + 1) (Nat.ceil C₁ + 1))
      (max (Nat.ceil C_e1 + 1) (max (Nat.ceil C_ab + 1) (Nat.ceil (2 * C_prod) + 1))))
  refine ⟨k₀, C_out, by positivity, fun k hk ↦ ?_⟩
  have hk_rho : k_rho ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) hk))
  have hk₁ : k₁ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) hk))
  have hk₂ : k₂ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hnat : 1 ≤ k := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)))
    exact_mod_cast hnat
  have hk_β : C_ρ * (‖β₁‖ + ‖β₂‖ + 1) ≤ (k : ℝ) := by
    have hnat : Nat.ceil (C_ρ * (‖β₁‖ + ‖β₂‖ + 1)) + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil (C_ρ * (‖β₁‖ + ‖β₂‖ + 1)) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hnat
    linarith [Nat.le_ceil (C_ρ * (‖β₁‖ + ‖β₂‖ + 1))]
  have hk_C1 : C₁ ≤ (k : ℝ) := by
    have hnat : Nat.ceil C₁ + 1 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil C₁ : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil C₁]
  have hk_Ce1 : C_e1 ≤ (k : ℝ) := by
    have hnat : Nat.ceil C_e1 + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
    have hcast : ((Nat.ceil C_e1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil C_e1]
  have hk_Cab : C_ab ≤ (k : ℝ) := by
    have hnat : Nat.ceil C_ab + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
    have hcast : ((Nat.ceil C_ab : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil C_ab]
  have hk_Cprod : 2 * C_prod ≤ (k : ℝ) := by
    have hnat : Nat.ceil (2 * C_prod) + 1 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
    have hcast : ((Nat.ceil (2 * C_prod) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (2 * C_prod)]
  set ρ := L.rhoBranch2 k
  have hΔ0 : L.charDelta (L.lambdaBranch2 k) = 0 := (hrho k hk_rho).2.1
  have hρ_dist : ‖ρ - L.asympRhoBranch2 k‖ ≤ C_ρ / (k : ℝ) := (hrho k hk_rho).2.2.2.1
  set lead_φ : ℂ := (L.omegaMinusL / (2 * L.a₂)) *
    Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
    Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))
  set lead_Δ' : ℂ := (L.a₂ * (L.l₂ : ℂ) * L.omegaMinusL / 4) *
    Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
    Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))
  set u₁ := L.phiRight (L.lambdaBranch2 k) L.T / lead_φ
  set u₂ := deriv L.charDelta (L.lambdaBranch2 k) / lead_Δ'
  set u₃ := Complex.exp (β₁ * (ρ - L.asympRhoBranch2 k))
  set u₄ := Complex.exp (β₂ * (ρ - L.asympRhoBranch2 k))
  have hu₁ : ‖u₁ - 1‖ ≤ C₁ / (k : ℝ) := hphiT k hk₁
  have hu₂ : ‖u₂ - 1‖ ≤ C₂ / (k : ℝ) := hΔ' k hk₂
  have hu₃ : ‖u₃ - 1‖ ≤ C_e1 / (k : ℝ) := by
    have harg : ‖β₁ * (ρ - L.asympRhoBranch2 k)‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖β₁‖ * C_ρ ≤ (k : ℝ) := by nlinarith [norm_nonneg β₂]
      calc
        ‖β₁‖ * ‖ρ - L.asympRhoBranch2 k‖ ≤ ‖β₁‖ * (C_ρ / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hρ_dist (norm_nonneg _)
        _ = ‖β₁‖ * C_ρ / (k : ℝ) := by ring
        _ ≤ 1 := (div_le_one hk_pos).mpr h1
    calc
      ‖u₃ - 1‖ ≤ 2 * ‖β₁ * (ρ - L.asympRhoBranch2 k)‖ := Complex.norm_exp_sub_one_le harg
      _ = 2 * ‖β₁‖ * ‖ρ - L.asympRhoBranch2 k‖ := by rw [norm_mul]; ring
      _ ≤ 2 * ‖β₁‖ * (C_ρ / (k : ℝ)) := by gcongr
      _ = C_e1 / (k : ℝ) := by dsimp only [C_e1]; ring
  have hu₄ : ‖u₄ - 1‖ ≤ C_e2 / (k : ℝ) := by
    have harg : ‖β₂ * (ρ - L.asympRhoBranch2 k)‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖β₂‖ * C_ρ ≤ (k : ℝ) := by nlinarith [norm_nonneg β₁]
      calc
        ‖β₂‖ * ‖ρ - L.asympRhoBranch2 k‖ ≤ ‖β₂‖ * (C_ρ / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hρ_dist (norm_nonneg _)
        _ = ‖β₂‖ * C_ρ / (k : ℝ) := by ring
        _ ≤ 1 := (div_le_one hk_pos).mpr h1
    calc
      ‖u₄ - 1‖ ≤ 2 * ‖β₂ * (ρ - L.asympRhoBranch2 k)‖ := Complex.norm_exp_sub_one_le harg
      _ = 2 * ‖β₂‖ * ‖ρ - L.asympRhoBranch2 k‖ := by rw [norm_mul]; ring
      _ ≤ 2 * ‖β₂‖ * (C_ρ / (k : ℝ)) := by gcongr
      _ = C_e2 / (k : ℝ) := by dsimp only [C_e2]; ring
  have hu12 : ‖u₁ * u₂ - 1‖ ≤ C_ab / (k : ℝ) :=
    (norm_mul_sub_one_le_of_norm_sub_one_le ((div_le_one hk_pos).mpr hk_C1) hu₁ hu₂).trans_eq
      (by dsimp only [C_ab]; ring)
  have hu34 : ‖u₃ * u₄ - 1‖ ≤ C_cd / (k : ℝ) :=
    (norm_mul_sub_one_le_of_norm_sub_one_le ((div_le_one hk_pos).mpr hk_Ce1) hu₃ hu₄).trans_eq
      (by dsimp only [C_cd]; ring)
  have hu_all : ‖(u₁ * u₂) * (u₃ * u₄) - 1‖ ≤ C_prod / (k : ℝ) :=
    (norm_mul_sub_one_le_of_norm_sub_one_le ((div_le_one hk_pos).mpr hk_Cab) hu12 hu34).trans_eq
      (by dsimp only [C_prod]; ring)
  have hCprod_half : C_prod / (k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
  obtain ⟨_, hinv⟩ := norm_inv_sub_one_le_of_norm_sub_one_le hCprod_half hu_all
  intro lead
  have hpolar_exp : Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₁ * (L.l₁ : ℂ)) =
      Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * (L.l₁ : ℂ)) *
      Complex.exp (((2 * (k : ℝ) * Real.pi * r₁ * L.l₁ / (r₂ * L.l₂) : ℝ) : ℂ) *
        ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ))) := by
    have htrig : ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) =
        Complex.I * Complex.exp (Complex.I * (φ₁ : ℂ)) / Complex.exp (Complex.I * (φ₂ : ℂ)) := by
      have heul : ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) =
          Complex.exp (Complex.I * (α : ℂ)) := by
        rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
      have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]
        simp
      calc
        ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) :=
          heul
        _ = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ₁ : ℂ)) / Complex.exp (Complex.I * (φ₂ : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_sub]
            congr 1; dsimp only [α]; push_cast; ring
        _ = Complex.I * Complex.exp (Complex.I * (φ₁ : ℂ)) /
              Complex.exp (Complex.I * (φ₂ : ℂ)) := by rw [hpi2]
    rw [← Complex.exp_add]
    congr 1
    rw [L.asympRhoBranch2_def, htrig, ha₁, ha₂]
    push_cast
    have hexp2_ne : Complex.exp (Complex.I * (φ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hr₂_ne, hl₂_ne, hexp2_ne]
    ring
  have hE2_c : Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₂ * (L.l₂ : ℂ)) =
      L.omegaPlusL / L.omegaMinusL := by
    have h1 := L.exp_neg_two_I_mul_asympRhoBranch2 k
    have h2 : Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₂ * (L.l₂ : ℂ)) =
        (Complex.exp (-2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * L.asympRhoBranch2 k))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [h2, h1, inv_div]
  have hratio_weyl : weylRes L (L.lambdaBranch2 k) / lead = ((u₁ * u₂) * (u₃ * u₄))⁻¹ := by
    rw [weylRes_apply, charDeltaZero_eq_inv_phiRight_T L hΔ0]
    have hlead_φ_ne : lead_φ ≠ 0 := by
      dsimp only [lead_φ]
      exact mul_ne_zero (mul_ne_zero (div_ne_zero hwm (mul_ne_zero two_ne_zero L.ha₂_ne))
        (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    have hlead_Δ'_ne : lead_Δ' ≠ 0 := by
      dsimp only [lead_Δ']
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero L.ha₂_ne hl₂_ne) hwm)
        (by norm_num)) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    have hlead_mul : lead_φ * lead_Δ' * lead = u₃ * u₄ := by
      dsimp only [lead_φ, lead_Δ', lead]
      rw [mul_assoc (8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))), ← hpolar_exp]
      have h1 : Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
          Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
          Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₁ * (L.l₁ : ℂ)) = u₃ := by
        dsimp only [u₃, β₁]
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) *
          Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) =
          (L.omegaPlusL / L.omegaMinusL) * u₄ := by
        rw [← hE2_c]
        dsimp only [u₄, β₂]
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have hring :
          ((L.omegaMinusL / (2 * L.a₂)) *
            Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
            Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))) *
          ((L.a₂ * (L.l₂ : ℂ) * L.omegaMinusL / 4) *
            Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
            Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))) *
          ((8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))) *
            Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₁ * (L.l₁ : ℂ))) =
          ((L.omegaMinusL / (2 * L.a₂)) * (L.a₂ * (L.l₂ : ℂ) * L.omegaMinusL / 4) *
            (8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ)))) *
          (Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
            Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) *
            Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₁ * (L.l₁ : ℂ))) *
          (Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) *
            Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ))) := by ring
      rw [hring, h1, h2]
      field_simp [L.ha₂_ne, hl₂_ne, hwm, hwp]
      ring
    dsimp only [u₁, u₂]
    calc
      (L.phiRight (L.lambdaBranch2 k) L.T)⁻¹ / deriv L.charDelta (L.lambdaBranch2 k) / lead
          = (L.phiRight (L.lambdaBranch2 k) L.T * deriv L.charDelta (L.lambdaBranch2 k) *
              lead)⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_inv, ← mul_inv]
      _ = ((L.phiRight (L.lambdaBranch2 k) L.T / lead_φ *
            (deriv L.charDelta (L.lambdaBranch2 k) / lead_Δ')) *
            (lead_φ * lead_Δ' * lead))⁻¹ := by
            congr 1
            field_simp [hlead_φ_ne, hlead_Δ'_ne]
      _ = ((L.phiRight (L.lambdaBranch2 k) L.T / lead_φ *
            (deriv L.charDelta (L.lambdaBranch2 k) / lead_Δ')) * (u₃ * u₄))⁻¹ := by
            rw [hlead_mul]
  rw [hratio_weyl]
  exact hinv.trans_eq (by dsimp only [C_out]; ring)

/-- Exponential-decay corollary of Eq. (2.9b): `M_{k2} → 0` as `k → ∞`. -/
theorem tendsto_weylRes_branch2_zero (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    Tendsto (fun k : ℕ ↦ weylRes L (L.lambdaBranch2 k)) atTop (𝓝 0) := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  obtain ⟨hcos_neg, k₀, C, hC, hasymp⟩ :=
    weylRes_branch2_asymptotics L hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂
  set α : ℝ := φ₁ - φ₂ + Real.pi / 2
  set c_dec : ℝ := -(2 * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂))
  have hc_dec_pos : 0 < c_dec := by
    dsimp only [c_dec]
    have hnum : 0 < 2 * Real.pi * r₁ * L.l₁ := by
      have := Real.pi_pos; have := L.hl₁_pos; positivity
    have hden : 0 < r₂ * L.l₂ := mul_pos hr₂ L.hl₂_pos
    have hneg : 2 * Real.pi * r₁ * L.l₁ * Real.cos α / (r₂ * L.l₂) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum hcos_neg) hden
    linarith
  set K_const : ℝ := ‖(8 : ℂ) / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))‖ *
    ‖Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * (L.l₁ : ℂ))‖
  have hnorm_bound : ∀ᶠ k : ℕ in atTop,
      ‖weylRes L (L.lambdaBranch2 k)‖ ≤ (2 * K_const) * Real.exp (-c_dec * (k : ℝ)) := by
    refine eventually_atTop.mpr ⟨max k₀ (Nat.ceil C + 1), fun k hk ↦ ?_⟩
    have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have hnat : 1 ≤ k := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hk)
      exact_mod_cast hnat
    have hC_le1 : C / (k : ℝ) ≤ 1 := by
      have hnat : Nat.ceil C + 1 ≤ k := le_trans (le_max_right _ _) hk
      have hcast : ((Nat.ceil C : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      have h1 : C ≤ (k : ℝ) := by linarith [Nat.le_ceil C]
      exact (div_le_one hk_pos).mpr h1
    set lead : ℂ :=
      (8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))) *
        Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * (L.l₁ : ℂ)) *
        Complex.exp (((2 * (k : ℝ) * Real.pi * r₁ * L.l₁ / (r₂ * L.l₂) : ℝ) : ℂ) *
          ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)))
    have hlead_ne : lead ≠ 0 := by
      dsimp only [lead]
      have hwp := IsRegularJumpSL.omegaPlus_ne (L := L)
      have hwm := IsRegularJumpSL.omegaMinus_ne (L := L)
      have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num)
        (mul_ne_zero (mul_ne_zero hwm hwp) hl₂_ne)) (Complex.exp_ne_zero _))
        (Complex.exp_ne_zero _)
    have hratio_le : ‖weylRes L (L.lambdaBranch2 k) / lead‖ ≤ 2 := by
      have h1 := (hasymp k hk₀).trans hC_le1
      have htri : ‖weylRes L (L.lambdaBranch2 k) / lead‖ ≤
          ‖weylRes L (L.lambdaBranch2 k) / lead - 1‖ + ‖(1 : ℂ)‖ := by
        simpa using norm_add_le (weylRes L (L.lambdaBranch2 k) / lead - 1) 1
      rw [norm_one] at htri
      linarith
    have hlead_norm : ‖lead‖ = K_const * Real.exp (-c_dec * (k : ℝ)) := by
      dsimp only [lead, K_const]
      rw [norm_mul, norm_mul]
      congr 1
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero, add_zero]
      dsimp only [c_dec]; ring
    have heq : weylRes L (L.lambdaBranch2 k) = (weylRes L (L.lambdaBranch2 k) / lead) * lead := by
      field_simp [hlead_ne]
    rw [heq, norm_mul, hlead_norm]
    calc
      ‖weylRes L (L.lambdaBranch2 k) / lead‖ * (K_const * Real.exp (-c_dec * (k : ℝ)))
          ≤ 2 * (K_const * Real.exp (-c_dec * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hratio_le (by positivity)
      _ = (2 * K_const) * Real.exp (-c_dec * (k : ℝ)) := by ring
  have hdec_tend : Tendsto (fun k : ℕ ↦ (2 * K_const) * Real.exp (-c_dec * (k : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ -c_dec * (k : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc_dec_pos) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ Real.exp (-c_dec * (k : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (2 * K_const)
  exact squeeze_zero_norm' hnorm_bound hdec_tend

/-- **Erratum 4 Counterexample (`main.tex`, lines 255–257)**:
On `zeroPotentialJumpSL` (`a₁ = 2i, a₂ = 1, l₁ = l₂ = 1, d₁ = 1, r₁ = 2, r₂ = 1, φ₁ = π/2, φ₂ = 0,
α = π`), the ratio of the true Branch 2 Weyl number `M_{k2}` to the literal printed Eq. (2.9)
expression `(8 / (ω₋ ω₊ l₂)) * exp((2 k π r₁ l₁ / (r₂ l₂)) * (cos α + i sin α))` converges to
`Real.exp (-4 * Real.arctan 2) < 1 / 4`, and therefore does NOT converge to `1`. -/
theorem counterexample_literal_weylM_k2_asymptotics_fails :
    let L := zeroPotentialJumpSL
    let α : ℝ := Real.pi / 2 - 0 + Real.pi / 2
    let printedLead : ℕ → ℂ := fun k ↦
      (8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))) *
        Complex.exp (((2 * (k : ℝ) * Real.pi * 2 * L.l₁ / (1 * L.l₂) : ℝ) : ℂ) *
          ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)))
    Tendsto (fun k : ℕ ↦ weylRes L (L.lambdaBranch2 k) / printedLead k) atTop
      (𝓝 ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ)) ∧
    Real.exp (-4 * Real.arctan 2) < 1 / 4 ∧
    ¬ Tendsto (fun k : ℕ ↦ weylRes L (L.lambdaBranch2 k) / printedLead k) atTop (𝓝 1) := by
  intro L α printedLead
  have ha₁ : L.a₁ = ((2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    simp only [L, zeroPotentialJumpSL_a₁, Complex.ofReal_ofNat, Complex.ofReal_div]
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp
  have ha₂ : L.a₂ = ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by
    simp [L, zeroPotentialJumpSL_a₂]
  obtain ⟨_, k₀, C, hC, hasymp⟩ := weylRes_branch2_asymptotics L
    (r₁ := 2) (r₂ := 1) (φ₁ := Real.pi / 2) (φ₂ := 0)
    zero_lt_one le_rfl (by positivity) (by linarith [Real.pi_pos]) ha₁ ha₂
  have hshift_eq :
      Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * (L.l₁ : ℂ)) =
        ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ) := by
    have hl₁ : L.l₁ = 1 := by simp [L]
    have hl₂ : L.l₂ = 1 := by simp [L]; norm_num
    have hωp : omegaPlus L.a₁ L.a₂ L.d₁ = 1 + 2 * Complex.I := by simp [L]
    have hωm : omegaMinus L.a₁ L.a₂ L.d₁ = 1 - 2 * Complex.I := by simp [L]
    have hquot : omegaPlus L.a₁ L.a₂ L.d₁ / omegaMinus L.a₁ L.a₂ L.d₁ =
        Complex.exp (Complex.I * ((2 * Real.arctan 2 : ℝ) : ℂ)) := by
      rw [hωp, hωm, mul_comm Complex.I, Complex.exp_mul_I]
      have hcos : Real.cos (2 * Real.arctan 2) = -3 / 5 := by
        rw [Real.cos_two_mul, Real.cos_arctan]
        have hsq : (1 / Real.sqrt (1 + (2 : ℝ) ^ 2)) ^ 2 = 1 / 5 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith
      have hsin : Real.sin (2 * Real.arctan 2) = 4 / 5 := by
        rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
        have hsq : Real.sqrt (1 + (2 : ℝ) ^ 2) * Real.sqrt (1 + (2 : ℝ) ^ 2) = 5 := by
          rw [Real.mul_self_sqrt (by norm_num)]; norm_num
        field_simp
        nlinarith [hsq]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      have hden_ne : (1 - 2 * Complex.I : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
      field_simp [hden_ne]
      apply Complex.ext <;> simp <;> norm_num
    have hlog : Complex.log (omegaPlus L.a₁ L.a₂ L.d₁ / omegaMinus L.a₁ L.a₂ L.d₁) =
        Complex.I * ((2 * Real.arctan 2 : ℝ) : ℂ) := by
      rw [hquot]
      have hθ_lo : -Real.pi < 2 * Real.arctan 2 := by
        have hpos : 0 < Real.arctan 2 := Real.arctan_pos.mpr (by norm_num)
        linarith [Real.pi_pos]
      have hθ_hi : 2 * Real.arctan 2 ≤ Real.pi := by
        have hlt := Real.arctan_lt_pi_div_two 2
        linarith
      have him : (Complex.I * ((2 * Real.arctan 2 : ℝ) : ℂ)).im = 2 * Real.arctan 2 := by simp
      exact Complex.log_exp (by rw [him]; exact hθ_lo) (by rw [him]; exact hθ_hi)
    rw [shiftConstC2_def, hlog, hl₁, hl₂, zeroPotentialJumpSL_a₁, zeroPotentialJumpSL_a₂]
    have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have harg : 2 * Complex.I * ((2 * Complex.I * 1 * (1 : ℝ))⁻¹ *
        (Complex.I * ((2 * Real.arctan 2 : ℝ) : ℂ))) * (2 * Complex.I) * (1 : ℝ) =
        ((-4 * Real.arctan 2 : ℝ) : ℂ) := by
      push_cast
      have hcancel : (2 * Complex.I) * (2 * Complex.I * 1 * 1)⁻¹ = 1 := by
        rw [mul_one, mul_one, mul_inv_cancel₀ h2I_ne]
      calc
        2 * Complex.I * ((2 * Complex.I * 1 * 1)⁻¹ * (Complex.I * (2 * (Real.arctan 2 : ℂ)))) *
            (2 * Complex.I) * 1
            = ((2 * Complex.I) * (2 * Complex.I * 1 * 1)⁻¹) *
                (Complex.I * Complex.I) * (4 * (Real.arctan 2 : ℂ)) := by ring
        _ = 1 * (-1) * (4 * (Real.arctan 2 : ℂ)) := by rw [hcancel, Complex.I_mul_I]
        _ = -4 * (Real.arctan 2 : ℂ) := by ring
    rw [harg, Complex.ofReal_exp]
  have hratio_tend : Tendsto (fun k : ℕ ↦ weylRes L (L.lambdaBranch2 k) / printedLead k) atTop
      (𝓝 ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun k : ℕ ↦
        weylRes L (L.lambdaBranch2 k) /
          (((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ) * printedLead k)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max k₀ (Nat.ceil (C / ε) + 1), fun k hk ↦ ?_⟩
      have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have hnat : 1 ≤ k := le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) hk)
        exact_mod_cast hnat
      have hk_gt : C / ε < (k : ℝ) := by
        have hnat : Nat.ceil (C / ε) + 1 ≤ k := le_trans (le_max_right _ _) hk
        have hcast : ((Nat.ceil (C / ε) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
        linarith [Nat.le_ceil (C / ε)]
      have hspec := hasymp k hk₀
      have hlead_eq :
          (8 / (L.omegaMinusL * L.omegaPlusL * (L.l₂ : ℂ))) *
            Complex.exp (2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₁ * (L.l₁ : ℂ)) *
            Complex.exp (((2 * (k : ℝ) * Real.pi * 2 * L.l₁ / (1 * L.l₂) : ℝ) : ℂ) *
              ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ))) =
          ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ) * printedLead k := by
        rw [hshift_eq]; dsimp only [printedLead]; ring
      rw [hlead_eq] at hspec
      rw [dist_eq_norm]
      exact hspec.trans_lt ((div_lt_iff₀ hk_pos).mpr
        (((div_lt_iff₀ hε).mp hk_gt).trans_eq (mul_comm _ _)))
    have h2 := h1.const_mul ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ)
    rw [mul_one] at h2
    refine h2.congr fun k ↦ ?_
    have hexp_ne : ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  have hexp_lt : Real.exp (-4 * Real.arctan 2) < 1 / 4 := by
    have harctan_gt : Real.pi / 4 < Real.arctan 2 := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono (by norm_num)
    have h4_gt : (2 : ℝ) < 4 * Real.arctan 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hlt1 : Real.exp (-4 * Real.arctan 2) < Real.exp (-2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h4_lt : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlt2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      simpa using h4_lt
    exact hlt1.trans hlt2
  refine ⟨hratio_tend, hexp_lt, fun h1 ↦ ?_⟩
  have heq := tendsto_nhds_unique hratio_tend h1
  have hre : ((Real.exp (-4 * Real.arctan 2) : ℝ) : ℂ).re = (1 : ℂ).re := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  linarith

end Papers.arxiv_2402_05697

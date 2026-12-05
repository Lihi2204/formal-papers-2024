module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bufetov, Kailun Chen, "Local central
   limit theorem for Mallows measure", arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10415.QPochhammerBasic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor

/-!
# Asymptotics of $q$-Pochhammer Symbols in the Critical Regime $q = 1 - \beta / N$

This module formalizes the uniform Taylor expansion and Section 4.1 asymptotics of
Alexey Bufetov and Kailun Chen, *Local central limit theorem for Mallows measure*
(`arXiv:2409.10415v1`): a uniform Taylor expansion for $\log (q^{\delta N + \eta + 1}; q)_\infty$
with $|\eta| \le (\delta / 2) N$, Corollary 4.3, the repaired floored and
unfloored Proposition 4.2, the counterexample
`paper_eq_lnqsqrtNq_counterexample` to the source preprint's literal floored statement, a
general perturbed-square-root bound `abs_log_qPochhammerInf_perturbed_sqrt_bound`, and the
first-order limit `tendsto_one_div_mul_log_qPochhammerInf_of_tendsto` for $m_N / N \to c$.

## Main declarations

* Uniform expansion & Corollary 4.3: `abs_log_qPochhammerInf_exp_sub_le_sharp`,
  `abs_log_qPochhammerInf_exp_sub_le`, `log_qPochhammerInf_realPow_asymptotics`,
  `log_qPochhammerInf_floor_asymptotics`.
* Repaired Proposition 4.2 & counterexamples:
  `log_qPochhammerInf_real_sqrt_asymptotics_of_isLittleO_sqrt`,
  `log_qPochhammerInf_real_sqrt_asymptotics`,
  `log_qPochhammerInf_floor_sqrt_asymptotics_of_isLittleO_sqrt`,
  `log_qPochhammerInf_floor_sqrt_asymptotics`,
  `log_qPochhammerInf_floor_sqrt_asymptotics_of_eventually_ge`,
  `paper_eq_lnqsqrtNq_counterexample`,
  `paper_eq_lnqsqrtNq_small_alpha_counterexample`.
* Perturbed and boundary-scale corollaries:
  `abs_log_qPochhammerInf_perturbed_sqrt_bound`,
  `abs_log_qPochhammerInf_nat_perturbed_sqrt_bound`,
  `monotone_qPochhammerInf_pow`,
  `tendsto_one_div_mul_log_qPochhammerInf_of_tendsto`.

## Source correspondence

Corresponds to Section 4.1 of
`main.tex` (`arXiv:2409.10415v1`).

## Formalization Notes

In Proposition 4.2, the statement sets
$s = \lfloor \delta N + \alpha \sqrt{N} \rfloor$, yet drops the floor in its proof. When
$\theta_N = \{\delta N + \alpha \sqrt{N}\}$ does not vanish, $\log (q^{s+1}; q)_\infty$ shifts by
$\theta_N \log(1 - e^{-\beta\delta}) = O(1) \neq O(\alpha^3/\sqrt{N} + \alpha^4/N)$ (counterexample
at $\beta = \delta = 1$, $\alpha = 1/2$, $N = (2m + 1)^2$ in `paper_eq_lnqsqrtNq_counterexample`).
Furthermore, even when $\{\delta N + \alpha\sqrt{N}\} = 0$, for decaying $\alpha$ such as
$\alpha(N) = N^{-1/4}$ along $N = (m + 1)^4$ the cross-term error $-\frac{e^{-1}}{1 - e^{-1}}
(m + 1)^{-3}$ dominates $|\alpha|^3/\sqrt{N} + \alpha^4/N = O((m + 1)^{-5})$
(`paper_eq_lnqsqrtNq_small_alpha_counterexample`), whereas $|\alpha_N| \ge c > 0$ restores the
exact $O(|\alpha|^3/\sqrt{N} + \alpha^4/N)$ bound
(`log_qPochhammerInf_floor_sqrt_asymptotics_of_eventually_ge`). The proof's closing
`\eqref{eq:lnqNq}` refers to `\eqref{eq:lnqsqrtNq}`.
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Uniform Taylor Bound, Corollary 4.3, and Repaired Proposition 4.2 -/

section UniformTaylorAndSection4

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

private lemma abs_eight_sum_le (a b c d e f g h : ℝ) :
    |a + b - c - d - e - f - g + h| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| := by
  linarith only [abs_add_le (a + b - c - d - e - f - g) h, abs_sub (a + b - c - d - e - f) g,
    abs_sub (a + b - c - d - e) f, abs_sub (a + b - c - d) e, abs_sub (a + b - c) d,
    abs_sub (a + b) c, abs_add_le a b]

private lemma abs_log_qPochhammerInf_EM_minus_main_le {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ C_tail > 0, ∀ N : ℕ, 1 ≤ N → 2 * β ≤ (N : ℝ) → ∀ η : ℝ, |η| ≤ (δ / 2) * N →
      |(-(MultipleZeta.polylog 2 (Real.exp (-((δ * N + η + 1) * (-Real.log (1 - β / N)))))) /
            (-Real.log (1 - β / N)) +
          (1 / 2) * Real.log (1 - Real.exp (-((δ * N + η + 1) * (-Real.log (1 - β / N)))))) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          η * Real.log (1 - Real.exp (-β * δ)) -
          η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))| ≤
        C_tail * ((N : ℝ)⁻¹ + |η| / N + |η| ^ 3 / N ^ 2) := by
  set a₀ : ℝ := β * δ / 2; set z₀ : ℝ := β * δ; set d₀ : ℝ := 1 - Real.exp (-a₀)
  set C_Δ : ℝ := β ^ 2 / 2 + (3 / 2 * δ + 1) * (2 / 3 * β ^ 3)
  set C₁ : ℝ := β + β * (1 + δ * β / 2) + C_Δ
  set C_B : ℝ := β * (1 + δ * β / 2) + C_Δ * (δ / 2 + 1)
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; positivity
  have hz₀_mem : z₀ ∈ Ici a₀ := by
    have hβδ : 0 < β * δ := mul_pos hβ hδ; dsimp only [z₀, a₀]; rw [mem_Ici]; linarith
  obtain ⟨hd₀, _, hd_F, hd_g, hd_neg_g, hd_neg_g₁, hg₁_bound, hg₂_bound⟩ :=
    exp_derivChain_bounds ha₀
  set F : ℝ → ℝ := fun z ↦ -MultipleZeta.polylog 2 (Real.exp (-z))
  set g : ℝ → ℝ := fun z ↦ Real.log (1 - Real.exp (-z))
  set g₁ : ℝ → ℝ := fun z ↦ Real.exp (-z) / (1 - Real.exp (-z))
  set Fz₀ : ℝ := F z₀; set gz₀ : ℝ := g z₀; set g₁z₀ : ℝ := g₁ z₀
  refine ⟨|Fz₀| * β + |gz₀| * C_Δ / β + |gz₀| * C₁ + |g₁z₀| * C_B +
    (1 / 2) * |g₁z₀| * C_B ^ 2 / β + (1 / 2) * |g₁z₀| * C₁ ^ 2 * (δ / 2 + 1) +
    (1 / 2) * d₀⁻¹ * C₁ + (d₀⁻¹ ^ 2 / 6) * (4 * C₁ ^ 3 / β) + 1, by positivity, ?_⟩
  intro N hN hβN η hη
  set κ : ℝ := -Real.log (1 - β / N); set A : ℝ := (δ * N + η + 1) * κ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set t : ℝ := β / (N : ℝ)
  have ht0 : 0 < t := div_pos hβ hNpos
  have ht1 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos two_pos]; linarith
  have hκ_cor := neg_log_one_sub_corollaries ht0 ht1
  have hκ_pos : 0 < κ := lt_of_lt_of_le ht0 hκ_cor.1
  have hκ_inv_le : κ⁻¹ ≤ (N : ℝ) / β := by
    have hinv := inv_anti₀ ht0 hκ_cor.1; dsimp only [κ, t] at hinv ⊢; rwa [inv_div] at hinv
  have hη_abs := abs_le.mp hη
  have hδN_ge : (δ / 2) * N ≤ δ * N + η + 1 := by linarith [hη_abs.1]
  have hδN_nn : 0 ≤ δ * N + η + 1 := (by positivity : (0 : ℝ) ≤ (δ / 2) * N).trans hδN_ge
  have hA_ge : a₀ ≤ A := by
    dsimp only [A, a₀]
    exact (by dsimp only [t]; field_simp [hNpos.ne'] : β * δ / 2 = ((δ / 2) * N) * t).symm ▸
      mul_le_mul hδN_ge hκ_cor.1 ht0.le hδN_nn
  have hA_mem : A ∈ Ici a₀ := hA_ge
  set Δ : ℝ := A - z₀
  have hκ_bnd := neg_log_one_sub_bounds ht0.le ht1
  set r_κ : ℝ := κ - (t + t ^ 2 / 2)
  have hr_κ0 : 0 ≤ r_κ := by dsimp only [r_κ, κ]; linarith [hκ_bnd.1]
  have hr_κ1 : r_κ ≤ 2 / 3 * t ^ 3 := by dsimp only [r_κ, κ]; linarith [hκ_bnd.2]
  set E_Δ : ℝ := (η + 1) * (t ^ 2 / 2) + (δ * N + η + 1) * r_κ
  have hΔ_eq : Δ = β * η / N + β * (1 + δ * β / 2) / N + E_Δ := by
    have hκeq : κ = t + t ^ 2 / 2 + r_κ := by dsimp only [r_κ]; ring
    dsimp only [Δ, A, z₀, E_Δ]; rw [hκeq]; dsimp only [t]; field_simp [hNpos.ne']; ring
  have hδN_le : |δ * N + η + 1| ≤ (3 / 2 * δ + 1) * N := by
    rw [abs_of_nonneg hδN_nn]; linarith [hη_abs.2, hNge1]
  have hE_Δ_bound : |E_Δ| ≤ C_Δ * ((|η| + 1) / (N : ℝ) ^ 2) := by
    have ht_sq : t ^ 2 / 2 = β ^ 2 / (2 * (N : ℝ) ^ 2) := by dsimp only [t]; ring
    have h1 : |(η + 1) * (t ^ 2 / 2)| ≤ β ^ 2 / 2 * ((|η| + 1) / (N : ℝ) ^ 2) := by
      rw [abs_mul, ht_sq, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / (2 * (N : ℝ) ^ 2))]
      exact (mul_le_mul_of_nonneg_right ((abs_add_le η 1).trans_eq (by rw [abs_one]))
        (by positivity)).trans_eq (by ring)
    have h2 : |(δ * N + η + 1) * r_κ| ≤
        (3 / 2 * δ + 1) * (2 / 3 * β ^ 3) * ((|η| + 1) / (N : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hr_κ0]
      have hmul := (mul_le_mul hδN_le hr_κ1 hr_κ0 (by positivity)).trans_eq
        (show ((3 / 2 * δ + 1) * N) * (2 / 3 * t ^ 3) =
          (3 / 2 * δ + 1) * (2 / 3 * β ^ 3) * (1 / (N : ℝ) ^ 2) by
          dsimp only [t]; field_simp [hNpos.ne'])
      exact hmul.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [abs_nonneg η]) (sq_nonneg _)) (by positivity))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C_Δ]; ring))
  have hη1_div : (|η| + 1) / (N : ℝ) ^ 2 ≤ (|η| + 1) / N :=
    div_le_div_of_nonneg_left (by positivity) hNpos (by nlinarith only [hNge1, hNpos])
  have hη1_divN : (|η| + 1) / (N : ℝ) ≤ δ / 2 + 1 := by
    rw [div_le_iff₀ hNpos]; nlinarith [hη_abs.1, hη_abs.2, hNge1]
  have hΔ_bound : |Δ| ≤ C₁ * ((|η| + 1) / N) := by
    rw [hΔ_eq]
    have h1 : |β * η / N| ≤ β * ((|η| + 1) / N) := by
      rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hNpos]
      calc
        β * |η| / N ≤ β * (|η| + 1) / N := by gcongr; linarith
        _ = β * ((|η| + 1) / N) := by ring
    have h2 : |β * (1 + δ * β / 2) / N| ≤ β * (1 + δ * β / 2) * ((|η| + 1) / N) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < β * (1 + δ * β / 2)), abs_of_pos hNpos]
      have h_one : (1 : ℝ) ≤ |η| + 1 := by linarith [abs_nonneg η]
      calc
        β * (1 + δ * β / 2) / N = β * (1 + δ * β / 2) * (1 / N) := by ring
        _ ≤ β * (1 + δ * β / 2) * ((|η| + 1) / N) := by gcongr
    have hc : |E_Δ| ≤ C_Δ * ((|η| + 1) / N) :=
      hE_Δ_bound.trans (mul_le_mul_of_nonneg_left hη1_div (by positivity))
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by dsimp only [C₁]; linarith)
  set B_Δ : ℝ := β * (1 + δ * β / 2) / N + E_Δ
  have hB_Δ_bound : |B_Δ| ≤ C_B * (N : ℝ)⁻¹ := by
    have hηN2 : (|η| + 1) / (N : ℝ) ^ 2 ≤ (δ / 2 + 1) * (N : ℝ)⁻¹ := by
      rw [sq, ← div_div]
      exact (div_le_div_of_nonneg_right hη1_divN hNpos.le).trans_eq (div_eq_mul_inv _ _)
    have hE_Δ_N := hE_Δ_bound.trans (mul_le_mul_of_nonneg_left hηN2 (by positivity))
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < β * (1 + δ * β / 2) / N), div_eq_mul_inv]
    dsimp only [C_B]; linarith [hE_Δ_N]
  set R_F : ℝ := F A - F z₀ - (-g z₀) * Δ - (1 / 2) * (-g₁ z₀) * Δ ^ 2
  have hRF_bound : |R_F| ≤ d₀⁻¹ ^ 2 / 6 * |Δ| ^ 3 :=
    abs_taylor2_remainder_le hz₀_mem hA_mem hd_F hd_neg_g hd_neg_g₁ hg₂_bound
  set E_κ : ℝ := κ⁻¹ - ((N : ℝ) / β - 1 / 2)
  have hE_κ_bound : |E_κ| ≤ β * (N : ℝ)⁻¹ := by
    have hinv := hκ_cor.2.2.2.2; dsimp only [t] at hinv; rw [inv_div] at hinv
    dsimp only [E_κ, κ]; simpa only [div_eq_mul_inv] using hinv
  have hE_κ_half : |-1 / 2 + E_κ| ≤ 1 := by
    have h1 : |E_κ| ≤ 1 / 2 := hE_κ_bound.trans (by rw [← div_eq_mul_inv]; exact ht1)
    linarith [abs_add_le (-1 / 2 : ℝ) E_κ, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hg_diff : |g A - g z₀| ≤ d₀⁻¹ * |Δ| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hd_g z hz).hasDerivWithinAt)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hg₁_bound z hz)
      (convex_Ici a₀) hz₀_mem hA_mem
  have hEM_split :
      (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ + (1 / 2) * Real.log (1 - Real.exp (-A))) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          η * Real.log (1 - Real.exp (-β * δ)) -
          η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ))) =
        R_F * κ⁻¹ + Fz₀ * E_κ - gz₀ * E_Δ * (N / β) - gz₀ * Δ * (-1 / 2 + E_κ) -
          g₁z₀ * η * B_Δ - (1 / 2) * g₁z₀ * B_Δ ^ 2 * (N / β) -
          (1 / 2) * g₁z₀ * Δ ^ 2 * (-1 / 2 + E_κ) + (1 / 2) * (g A - gz₀) := by
    have hFA : F A = Fz₀ - gz₀ * Δ - (1 / 2) * g₁z₀ * Δ ^ 2 + R_F := by
      dsimp only [R_F, Fz₀, gz₀, g₁z₀]; ring
    have hκinv : κ⁻¹ = (N : ℝ) / β - 1 / 2 + E_κ := by dsimp only [E_κ]; ring
    have hΔ_B : Δ = β * η / N + B_Δ := by dsimp only [B_Δ]; rw [hΔ_eq]; ring
    have hlhs : -(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
        (1 / 2) * Real.log (1 - Real.exp (-A)) = F A * κ⁻¹ + (1 / 2) * g A := by
      dsimp only [F, g]; ring
    have hrhs : -(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
        η * Real.log (1 - Real.exp (-β * δ)) -
        η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) =
        Fz₀ * ((N : ℝ) / β - 1 / 2) - η * gz₀ - η ^ 2 / N * (β * g₁z₀ / 2) -
          (1 + δ * β) / 2 * gz₀ := by
      dsimp only [Fz₀, gz₀, g₁z₀, F, g, g₁, z₀]
      field_simp [(one_sub_exp_neg_pos (mul_pos hβ hδ)).ne']; ring
    rw [hlhs, hrhs, hFA, hκinv]
    have h1 : gz₀ * Δ * (N / β) = gz₀ * η + gz₀ * (1 + δ * β / 2) + gz₀ * E_Δ * (N / β) := by
      rw [hΔ_eq]; field_simp [hβ.ne', hNpos.ne']
    have h2 : (1 / 2) * g₁z₀ * Δ ^ 2 * (N / β) =
        η ^ 2 / N * (β * g₁z₀ / 2) + g₁z₀ * η * B_Δ + (1 / 2) * g₁z₀ * B_Δ ^ 2 * (N / β) := by
      rw [hΔ_B]; field_simp [hβ.ne', hNpos.ne']; ring
    rw [← hκinv]; linear_combination -h1 - h2
  rw [hEM_split]
  have h12 : |(1 / 2) * (g A - gz₀)| = (1 / 2) * |g A - gz₀| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  refine (abs_eight_sum_le (R_F * κ⁻¹) (Fz₀ * E_κ) (gz₀ * E_Δ * (N / β))
    (gz₀ * Δ * (-1 / 2 + E_κ)) (g₁z₀ * η * B_Δ) ((1 / 2) * g₁z₀ * B_Δ ^ 2 * (N / β))
    ((1 / 2) * g₁z₀ * Δ ^ 2 * (-1 / 2 + E_κ)) ((1 / 2) * (g A - gz₀))).trans ?_
  rw [h12]
  exact (abs_EM_split_bound hβ hNpos hNge1 hκ_pos hd₀ (by dsimp only [C_Δ]; positivity)
    (by dsimp only [C₁]; positivity) (by dsimp only [C_B]; positivity)
    hκ_inv_le hη hΔ_bound hRF_bound hE_κ_bound hE_κ_half hE_Δ_bound hB_Δ_bound hg_diff).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- **Uniform non-asymptotic expansion bound (sharp version)** for
$\log (q^{\delta N + \eta + 1}; q)_\infty$ with $q = 1 - \beta / N$, valid uniformly for
$N \ge \max(1, 2\beta)$ and all $|\eta| \le (\delta / 2) N$, with sharp error
$C (N^{-1} + |\eta| / N + |\eta|^3 / N^2)$. -/
theorem abs_log_qPochhammerInf_exp_sub_le_sharp {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 2 * β ≤ (N : ℝ) → ∀ η : ℝ, |η| ≤ (δ / 2) * N →
      |Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (δ * N + η + 1)) (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          η * Real.log (1 - Real.exp (-β * δ)) -
          η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))| ≤
        C * ((N : ℝ)⁻¹ + |η| / N + |η| ^ 3 / N ^ 2) := by
  obtain ⟨C_tail, hC_tail, hmain_all⟩ := abs_log_qPochhammerInf_EM_minus_main_le hβ hδ
  let a₀ : ℝ := β * δ / 2; let d₀ : ℝ := 1 - Real.exp (-a₀)
  have ha₀ : 0 < a₀ := by positivity
  have hd₀ : 0 < d₀ := one_sub_exp_neg_pos ha₀
  refine ⟨β / d₀ + C_tail + 1, by positivity, fun N hN hβN η hη ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set t : ℝ := β / (N : ℝ); set κ : ℝ := -Real.log (1 - t); set A : ℝ := (δ * N + η + 1) * κ
  have ht0 : 0 < t := div_pos hβ hNpos
  have ht1 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos two_pos]; linarith
  have h1t : 0 < 1 - t := by linarith
  have hκ_cor := neg_log_one_sub_corollaries ht0 ht1
  have hκ_pos : 0 < κ := lt_of_lt_of_le ht0 hκ_cor.1
  have hκ_le : κ ≤ 2 * β / (N : ℝ) := by
    dsimp only [t] at hκ_cor; linarith [hκ_cor.2.1, show 2 * (β / (N : ℝ)) = 2 * β / N by ring]
  have hδN_ge : (δ / 2) * N ≤ δ * N + η + 1 := by linarith [(abs_le.mp hη).1]
  have hA_ge : a₀ ≤ A := by
    have heq : β * δ / 2 = ((δ / 2) * N) * t := by dsimp only [t]; field_simp [hNpos.ne']
    dsimp only [A, a₀]; rw [heq]
    exact mul_le_mul hδN_ge hκ_cor.1 ht0.le ((by positivity : 0 ≤ (δ / 2) * N).trans hδN_ge)
  rw [show (1 - β / (N : ℝ)) ^ (δ * N + η + 1) = Real.exp (-A) by
      rw [Real.rpow_def_of_pos h1t]; congr 1; dsimp only [A, κ, t]; ring,
    show (1 - β / (N : ℝ)) = Real.exp (-κ) by dsimp only [κ, t]; rw [neg_neg, Real.exp_log h1t]]
  have hEM_bound :
      |Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))) -
        (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ +
          (1 / 2) * Real.log (1 - Real.exp (-A)))| ≤ β / d₀ * (N : ℝ)⁻¹ := by
    have hnum : κ * Real.exp (-A) ≤ 2 * β / (N : ℝ) :=
      (mul_le_mul hκ_le (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le
        (by positivity)).trans_eq (mul_one _)
    have hden : 2 * d₀ ≤ 2 * (1 - Real.exp (-A)) := by
      have : Real.exp (-A) ≤ Real.exp (-a₀) := Real.exp_le_exp.mpr (neg_le_neg hA_ge)
      dsimp only [d₀]; linarith
    exact (abs_log_qPochhammerInf_exp_neg_sub_le (lt_of_lt_of_le ha₀ hA_ge) hκ_pos).trans
      ((div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by field_simp))
  set Err : ℝ := (N : ℝ)⁻¹ + |η| / N + |η| ^ 3 / N ^ 2
  have hNinv_le : (N : ℝ)⁻¹ ≤ Err := by
    dsimp only [Err]
    linarith [div_nonneg (abs_nonneg η) hNpos.le,
      div_nonneg (pow_nonneg (abs_nonneg η) 3) (sq_nonneg (N : ℝ))]
  have hEM_Err : β / d₀ * (N : ℝ)⁻¹ ≤ β / d₀ * Err :=
    mul_le_mul_of_nonneg_left hNinv_le (by positivity)
  have hsum : β / d₀ * Err + C_tail * Err ≤ (β / d₀ + C_tail + 1) * Err := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [Err]; positivity)
  have htri := abs_sub_le (Real.log (TauCeti.qPochhammerInf (Real.exp (-A)) (Real.exp (-κ))))
    (-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ + (1 / 2) * Real.log (1 - Real.exp (-A)))
    (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N - η * Real.log (1 - Real.exp (-β * δ)) -
      η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
      (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
      (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))
  have hmain := hmain_all N hN hβN η hη
  have hmain' :
      |-(MultipleZeta.polylog 2 (Real.exp (-A))) / κ + (1 / 2) * Real.log (1 - Real.exp (-A)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          η * Real.log (1 - Real.exp (-β * δ)) -
          η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))| ≤ C_tail * Err := by
    simpa only [A, κ, t, Err] using hmain
  linarith only [htri, hEM_bound, hEM_Err, hmain', hsum]

/-- **Uniform non-asymptotic expansion bound** for
$\log (q^{\delta N + \eta + 1}; q)_\infty$ with $q = 1 - \beta / N$, valid uniformly for
$N \ge \max(1, 2\beta)$ and all $|\eta| \le (\delta / 2) N$, with error
$C \cdot (|\eta| / \sqrt{N} + 1)^3 / \sqrt{N}$. -/
theorem abs_log_qPochhammerInf_exp_sub_le {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 2 * β ≤ (N : ℝ) → ∀ η : ℝ, |η| ≤ (δ / 2) * N →
      |Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (δ * N + η + 1)) (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          η * Real.log (1 - Real.exp (-β * δ)) -
          η ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))| ≤
        C * ((|η| / Real.sqrt N + 1) ^ 3 / Real.sqrt N) := by
  obtain ⟨C, hC, hsharp⟩ := abs_log_qPochhammerInf_exp_sub_le_sharp hβ hδ
  refine ⟨C, hC, fun N hN hβN η hη ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  set u : ℝ := |η| / Real.sqrt N
  have h1 : (N : ℝ)⁻¹ ≤ 1 / Real.sqrt N := by
    rw [one_div]; exact inv_anti₀ hspos (Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith only [hNge1]⟩)
  have h2 : |η| / (N : ℝ) = u / Real.sqrt N := by dsimp only [u]; rw [div_div, ← sq, hsq]
  have h3 : |η| ^ 3 / (N : ℝ) ^ 2 = u ^ 3 / Real.sqrt N := by
    dsimp only [u]; rw [div_pow, div_div, ← pow_succ, show (N : ℝ) ^ 2 = (Real.sqrt N ^ 2) ^ 2 by
      rw [hsq]]; ring
  have hpoly : 1 + u + u ^ 3 ≤ (u + 1) ^ 3 := by
    linarith only [show (u + 1) ^ 3 - (1 + u + u ^ 3) = 2 * u + 3 * u ^ 2 by ring,
      (by positivity : 0 ≤ u), sq_nonneg u]
  have hsum : (N : ℝ)⁻¹ + |η| / N + |η| ^ 3 / N ^ 2 ≤ (u + 1) ^ 3 / Real.sqrt N := by
    rw [h2, h3]
    calc
      (N : ℝ)⁻¹ + u / Real.sqrt N + u ^ 3 / Real.sqrt N
          ≤ 1 / Real.sqrt N + u / Real.sqrt N + u ^ 3 / Real.sqrt N := by linarith only [h1]
      _ = (1 + u + u ^ 3) / Real.sqrt N := by ring
      _ ≤ (u + 1) ^ 3 / Real.sqrt N := div_le_div_of_nonneg_right hpoly hspos.le
  exact (hsharp N hN hβN η hη).trans (mul_le_mul_of_nonneg_left hsum hC.le)

/-- For fixed $\beta, \delta > 0$ and $q = 1 - \beta / N$,
$\log (q^{\delta N + 1}; q)_\infty = -\frac{\mathrm{Li}_2(e^{-\beta\delta})}{\beta} N +
\frac{1}{2}\mathrm{Li}_2(e^{-\beta\delta}) - \frac{1 + \beta\delta}{2}\log(1 - e^{-\beta\delta})
+ O(N^{-1})$ as $N \to \infty$. -/
theorem log_qPochhammerInf_realPow_asymptotics {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    (fun N : ℕ ↦ Real.log (TauCeti.qPochhammerInf (q N ^ (δ * N + 1)) (q N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + β * δ) / 2 * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  intro q
  obtain ⟨C, _, hsharp⟩ := abs_log_qPochhammerInf_exp_sub_le_sharp hβ hδ
  rw [isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  have h0 := hsharp N ((le_max_left _ _).trans hN) ((Nat.le_ceil (2 * β)).trans
    (by exact_mod_cast (le_max_right 1 _).trans hN)) 0 (by rw [abs_zero]; positivity)
  have hinv : |(N : ℝ)⁻¹| = (N : ℝ)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hinv]
  dsimp only [q]
  rw [show (1 - β / N) ^ (δ * N + 1) = (1 - β / N) ^ (δ * N + 0 + 1) by rw [add_zero],
    show -(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + β * δ) / 2 * Real.log (1 - Real.exp (-β * δ)) =
      -(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N - 0 * Real.log (1 - Real.exp (-β * δ)) -
        0 ^ 2 / N * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) by ring]
  simpa only [abs_zero, zero_div, zero_pow (by norm_num : 3 ≠ 0), add_zero] using h0

private lemma isLittleO_rpow_one_sixth_sqrt :
    (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6)) =o[atTop] (fun N : ℕ ↦ Real.sqrt N) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with N hN _
    linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)])]
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (Nat.cast_pos.mpr hN)]; congr 1; norm_num

/-- For $\beta, \delta > 0$, $q = 1 - \beta / N$, and $\alpha = o(\sqrt{N})$,
$\log (q^{\delta N + \alpha(N)\sqrt{N} + 1}; q)_\infty$ expands asymptotically up to an error of
order $O((|\alpha(N)| + 1)^3 / \sqrt{N})$. -/
theorem log_qPochhammerInf_real_sqrt_asymptotics_of_isLittleO_sqrt {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) {α : ℕ → ℝ} (hα : α =o[atTop] (fun N : ℕ ↦ Real.sqrt N)) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf (q N ^ (δ * N + α N * Real.sqrt N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ (|α N| + 1) ^ 3 / Real.sqrt N) := by
  intro q
  obtain ⟨C, _, hbound⟩ := abs_log_qPochhammerInf_exp_sub_le hβ hδ
  have hη_o : (fun N : ℕ ↦ α N * Real.sqrt N) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) :=
    (hα.mul_isBigO (isBigO_refl (fun N : ℕ ↦ Real.sqrt N) atTop)).congr_right fun N ↦
      Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hη_ev : ∀ᶠ N : ℕ in atTop, |α N * Real.sqrt N| ≤ (δ / 2) * (N : ℝ) := by
    filter_upwards [hη_o.bound (by positivity : (0 : ℝ) < δ / 2)] with N hN
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hN
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hη_ev] with N hN hη
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have h := hbound N hN1 ((Nat.le_ceil (2 * β)).trans
    (by exact_mod_cast (le_max_right 1 _).trans hN)) (α N * Real.sqrt N) hη
  rw [show (α N * Real.sqrt N) ^ 2 / N = α N ^ 2 by
      rw [mul_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne'],
    show |α N * Real.sqrt N| / Real.sqrt N = |α N| by
      rw [abs_mul, abs_of_pos hspos, mul_div_cancel_right₀ _ hspos.ne']] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (|α N| + 1) ^ 3 / Real.sqrt N)]
  dsimp only [q]; convert h using 2; ring

/-- For $\beta, \delta > 0$, $q = 1 - \beta / N$, and $\alpha = o(N^{1/6})$,
$\log (q^{\delta N + \alpha(N)\sqrt{N} + 1}; q)_\infty$ expands asymptotically up to an error of
order $O((|\alpha(N)| + 1)^3 / \sqrt{N})$. -/
theorem log_qPochhammerInf_real_sqrt_asymptotics {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6))) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf (q N ^ (δ * N + α N * Real.sqrt N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ (|α N| + 1) ^ 3 / Real.sqrt N) :=
  log_qPochhammerInf_real_sqrt_asymptotics_of_isLittleO_sqrt hβ hδ
    (hα.trans isLittleO_rpow_one_sixth_sqrt)

/-- For $\beta, \delta > 0$, $q = 1 - \beta / N$, $\alpha = o(\sqrt{N})$, and
$s_N = \lfloor \delta N + \alpha(N)\sqrt{N} \rfloor$, $\log (q^{s_N + 1}; q)_\infty$ expands
asymptotically with the fractional-part shift
$+\{\delta N + \alpha(N)\sqrt{N}\}\log(1 - e^{-\beta\delta})$ up to an error of order
$O((|\alpha(N)| + 1)^3 / \sqrt{N})$. -/
theorem log_qPochhammerInf_floor_sqrt_asymptotics_of_isLittleO_sqrt {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) {α : ℕ → ℝ} (hα : α =o[atTop] (fun N : ℕ ↦ Real.sqrt N)) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let s : ℕ → ℕ := fun N ↦ Nat.floor (δ * N + α N * Real.sqrt N)
    (fun N : ℕ ↦ Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
        α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
        α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) +
        Int.fract (δ * N + α N * Real.sqrt N) * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ (|α N| + 1) ^ 3 / Real.sqrt N) := by
  intro q s
  obtain ⟨C, hC, hbound⟩ := abs_log_qPochhammerInf_exp_sub_le hβ hδ
  let c₂ : ℝ := β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))
  have hη_o : (fun N : ℕ ↦ α N * Real.sqrt N) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) :=
    (hα.mul_isBigO (isBigO_refl (fun N : ℕ ↦ Real.sqrt N) atTop)).congr_right fun N ↦
      Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hη_ev : ∀ᶠ N : ℕ in atTop, |α N * Real.sqrt N| ≤ (δ / 4) * (N : ℝ) := by
    filter_upwards [hη_o.bound (by positivity : (0 : ℝ) < δ / 4)] with N hN
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hN
  rw [isBigO_iff]; refine ⟨8 * C + 2 * |c₂|, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max 1 (Nat.ceil (2 * β))) (Nat.ceil (4 / δ))),
    hη_ev] with N hN hα_le
  have hN1 : 1 ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hβN : 2 * β ≤ (N : ℝ) := (Nat.le_ceil (2 * β)).trans
    (by exact_mod_cast ((le_max_right 1 _).trans (le_max_left _ _)).trans hN)
  have hδN : 4 / δ ≤ (N : ℝ) :=
    (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have h1_le_N : 1 ≤ (δ / 4) * (N : ℝ) := by
    rw [← div_le_iff₀' (by positivity : (0 : ℝ) < δ / 4)]
    linarith [show 1 / (δ / 4) = 4 / δ by ring]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hs_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN1)
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  let x : ℝ := δ * N + α N * Real.sqrt N; let θ : ℝ := Int.fract x
  let η : ℝ := α N * Real.sqrt N - θ
  have hx_nn : 0 ≤ x := by dsimp only [x]; linarith [(abs_le.mp hα_le).1]
  have hs_floor_eq : (s N : ℝ) = x - θ := by
    have hfl_int : (s N : ℤ) = ⌊x⌋ := (Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le hx_nn, by exact_mod_cast Nat.lt_floor_add_one x⟩).symm
    dsimp only [θ]; rw [Int.fract, ← hfl_int]; push_cast; ring
  have hθ0 : 0 ≤ θ := Int.fract_nonneg x; have hθ1 : θ < 1 := Int.fract_lt_one x
  have hη_le : |η| ≤ (δ / 2) * N := (abs_sub _ _).trans (by rw [abs_of_nonneg hθ0]; linarith)
  have hpow_eq : q N ^ (s N + 1) = (1 - β / N) ^ (δ * N + η + 1) := by
    rw [← show ((s N + 1 : ℕ) : ℝ) = δ * N + η + 1 by
      push_cast; rw [hs_floor_eq]; dsimp only [x, η]; ring, Real.rpow_natCast]
  have hmain := hbound N hN1 hβN η hη_le; rw [← hpow_eq] at hmain
  have hdiff_split :
      Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N - α N ^ 2 * c₂ +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) +
          θ * Real.log (1 - Real.exp (-β * δ))) =
        (Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
          (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
            η * Real.log (1 - Real.exp (-β * δ)) - η ^ 2 / N * c₂ +
            (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
            (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))) +
        (2 * α N * θ / Real.sqrt N - θ ^ 2 / N) * c₂ := by
    have hη_sq : η ^ 2 / N = α N ^ 2 - 2 * α N * θ / Real.sqrt N + θ ^ 2 / N := by
      dsimp only [η]; rw [sub_sq, mul_pow, hsq]; field_simp [hNpos.ne', hspos.ne']
      linear_combination -2 * α N * θ * hsq
    dsimp only [η]; rw [hη_sq]; ring
  have hη_err : (|η| / Real.sqrt N + 1) ^ 3 / Real.sqrt N ≤
      8 * ((|α N| + 1) ^ 3 / Real.sqrt N) := by
    have hη_abs : |η| ≤ |α N| * Real.sqrt N + 1 := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hspos, abs_of_nonneg hθ0]; linarith only [hθ1])
    have h1 : |η| / Real.sqrt N + 1 ≤ 2 * (|α N| + 1) := by
      calc
        |η| / Real.sqrt N + 1 ≤ (|α N| * Real.sqrt N + 1) / Real.sqrt N + 1 := by gcongr
        _ = |α N| + 1 / Real.sqrt N + 1 := by field_simp [hspos.ne']
        _ ≤ 2 * (|α N| + 1) := by
            linarith only [div_le_one_of_le₀ hs_ge1 hspos.le, abs_nonneg (α N)]
    have hcube : (|η| / Real.sqrt N + 1) ^ 3 ≤ 8 * (|α N| + 1) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hcube hspos.le).trans_eq (by ring)
  have hpoly : 2 * |α N| + 1 ≤ 2 * (|α N| + 1) ^ 3 := by
    have ha_nn := abs_nonneg (α N)
    nlinarith only [ha_nn, (by nlinarith only [ha_nn] : 1 ≤ (|α N| + 1) ^ 2)]
  have hrem2 : |(2 * α N * θ / Real.sqrt N - θ ^ 2 / N) * c₂| ≤
      2 * |c₂| * ((|α N| + 1) ^ 3 / Real.sqrt N) := by
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have h1N : 1 / (N : ℝ) ≤ 1 / Real.sqrt N := one_div_le_one_div_of_le hspos
      (Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith only [hNge1]⟩)
    have h_a : |2 * α N * θ / Real.sqrt N| ≤ 2 * |α N| / Real.sqrt N := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hspos, abs_of_pos two_pos, abs_of_nonneg hθ0,
        mul_div_right_comm]
      exact mul_le_of_le_one_right (by positivity) hθ1.le
    have h_b : |θ ^ 2 / N| ≤ 1 / Real.sqrt N := by
      rw [abs_div, abs_pow, abs_of_nonneg hθ0, abs_of_pos hNpos]
      exact (div_le_div_of_nonneg_right (by nlinarith only [hθ0, hθ1] : θ ^ 2 ≤ 1)
        hNpos.le).trans h1N
    have hinner := (abs_sub _ _).trans ((add_le_add h_a h_b).trans ((by ring :
      2 * |α N| / Real.sqrt N + 1 / Real.sqrt N = (2 * |α N| + 1) / Real.sqrt N).trans_le
      (div_le_div_of_nonneg_right hpoly hspos.le)))
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hinner (abs_nonneg _)).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (|α N| + 1) ^ 3 / Real.sqrt N)]
  change |Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
        α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N - α N ^ 2 * c₂ +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) +
        θ * Real.log (1 - Real.exp (-β * δ)))| ≤ _
  rw [hdiff_split]
  have h1 : _ ≤ 8 * C * ((|α N| + 1) ^ 3 / Real.sqrt N) :=
    (hmain.trans (mul_le_mul_of_nonneg_left hη_err hC.le)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith only [add_le_add h1 hrem2])

/-- For $\beta, \delta > 0$, $q = 1 - \beta / N$, $\alpha = o(N^{1/6})$, and
$s_N = \lfloor \delta N + \alpha(N)\sqrt{N} \rfloor$, $\log (q^{s_N + 1}; q)_\infty$ expands
asymptotically with the fractional-part shift
$+\{\delta N + \alpha(N)\sqrt{N}\}\log(1 - e^{-\beta\delta})$ up to an error of order
$O((|\alpha(N)| + 1)^3 / \sqrt{N})$. -/
theorem log_qPochhammerInf_floor_sqrt_asymptotics {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6))) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let s : ℕ → ℕ := fun N ↦ Nat.floor (δ * N + α N * Real.sqrt N)
    (fun N : ℕ ↦ Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
        α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
        α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) +
        Int.fract (δ * N + α N * Real.sqrt N) * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ (|α N| + 1) ^ 3 / Real.sqrt N) :=
  log_qPochhammerInf_floor_sqrt_asymptotics_of_isLittleO_sqrt hβ hδ
    (hα.trans isLittleO_rpow_one_sixth_sqrt)

/-- At $\beta = \delta = 1$ and $\alpha(N) = 1 / 2$, along the odd-square subsequence
$N = (2m + 1)^2$ the fractional part $\{N + \frac{1}{2}\sqrt{N}\}$ equals $1 / 2$, so the
difference between $\log(q^{s+1}; q)_\infty$ ($s = \lfloor N + \frac{1}{2}\sqrt{N}\rfloor$) and
the expansion omitting the fractional-part shift converges to
$\frac{1}{2}\log(1 - e^{-1}) < 0$, refuting $O(\alpha^3/\sqrt{N} + \alpha^4/N)$. -/
theorem paper_eq_lnqsqrtNq_counterexample :
    let β : ℝ := 1
    let δ : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let s : ℕ → ℕ := fun N ↦ Nat.floor (δ * N + α N * Real.sqrt N)
    let err : ℕ → ℝ := fun N ↦
      Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))
    α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6)) ∧
      (1 / 2 : ℝ) * Real.log (1 - Real.exp (-1)) < 0 ∧
      Tendsto (fun m : ℕ ↦ err ((2 * m + 1) ^ 2)) atTop
        (𝓝 ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-1)))) ∧
      ¬ (err =O[atTop] (fun N : ℕ ↦ (α N) ^ 3 / Real.sqrt N + (α N) ^ 4 / N)) := by
  intro β δ α q s err
  have hα_o : α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6)) :=
    isLittleO_const_left.mpr (Or.inr (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).congr fun N ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]))
  have hlog_neg : (1 / 2 : ℝ) * Real.log (1 - Real.exp (-1)) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num)
      (Real.log_neg (one_sub_exp_neg_pos one_pos) (by linarith [Real.exp_pos (-1 : ℝ)]))
  have hsub_nat : Tendsto (fun m : ℕ ↦ (2 * m + 1) ^ 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by nlinarith⟩
  have hfract_half : ∀ m : ℕ, Int.fract (δ * (((2 * m + 1) ^ 2 : ℕ) : ℝ) +
      α ((2 * m + 1) ^ 2) * Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ)) = 1 / 2 := fun m ↦ by
    rw [show Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ) = (2 * m + 1 : ℝ) by
        push_cast; exact Real.sqrt_sq (by positivity),
      show δ * (((2 * m + 1) ^ 2 : ℕ) : ℝ) + α ((2 * m + 1) ^ 2) * (2 * m + 1 : ℝ) =
        (((2 * m + 1) ^ 2 + m : ℕ) : ℝ) + 1 / 2 by dsimp only [δ, α]; push_cast; ring,
      Int.fract_natCast_add]; norm_num [Int.fract_eq_iff]
  have hrep_sub : (fun m : ℕ ↦ err ((2 * m + 1) ^ 2) -
      (1 / 2 : ℝ) * Real.log (1 - Real.exp (-1))) =O[atTop]
      (fun m : ℕ ↦ (|α ((2 * m + 1) ^ 2)| + 1) ^ 3 /
        Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ)) := by
    refine ((log_qPochhammerInf_floor_sqrt_asymptotics (β := β) (δ := δ) one_pos one_pos
      hα_o).comp_tendsto hsub_nat).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with m
    dsimp only [Function.comp_apply, err, q, s]; rw [hfract_half m]
    dsimp only [β, δ]; norm_num; ring
  have hrem_zero : Tendsto (fun m : ℕ ↦ (|α ((2 * m + 1) ^ 2)| + 1) ^ 3 /
      Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ))
        atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun m hm ↦ by
      rw [show Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ) = (2 * m + 1 : ℝ) by
        push_cast; exact Real.sqrt_sq (by positivity)]
      have hm_le : (Nat.ceil b : ℝ) ≤ m := by exact_mod_cast hm
      linarith [Nat.le_ceil b]⟩
    have hdiv := (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (27 / 8 : ℝ)
    rw [mul_zero] at hdiv
    exact hdiv.congr fun m ↦ by
      dsimp only [α, Function.comp_apply]
      rw [show (|((1 / 2 : ℝ))| + 1) ^ 3 = (27 / 8 : ℝ) by norm_num]; ring
  have htend_sub : Tendsto (fun m : ℕ ↦ err ((2 * m + 1) ^ 2)) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-1)))) := by
    simpa only [zero_add, sub_add_cancel] using
      (hrep_sub.trans_tendsto hrem_zero).add_const ((1 / 2 : ℝ) * Real.log (1 - Real.exp (-1)))
  have hnot_O : ¬ (err =O[atTop] (fun N : ℕ ↦ (α N) ^ 3 / Real.sqrt N + (α N) ^ 4 / N)) := by
    intro hO
    have h1 := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)).const_mul ((1 / 2 : ℝ) ^ 3)
    have h2 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((1 / 2 : ℝ) ^ 4)
    rw [mul_zero] at h1 h2
    have hg_zero : Tendsto (fun N : ℕ ↦ (α N) ^ 3 / Real.sqrt N + (α N) ^ 4 / N) atTop (𝓝 0) :=
      by simpa only [add_zero] using
        (h1.congr fun N ↦ by dsimp only [α]; simp [Real.sqrt_eq_rpow, div_eq_mul_inv]).add
          (h2.congr fun N ↦ by dsimp only [α]; simp [div_eq_mul_inv])
    linarith [tendsto_nhds_unique htend_sub ((hO.trans_tendsto hg_zero).comp hsub_nat)]
  exact ⟨hα_o, hlog_neg, htend_sub, hnot_O⟩

/-- Floored Corollary 4.3: for $\beta, \delta > 0$, $q_N = 1 - \beta / N$, and
$s_N = \lfloor \delta N \rfloor$, $\log(q_N^{s_N + 1}; q_N)_\infty$ expands with the fractional-part
shift $+\{\delta N\}\log(1 - e^{-\beta\delta})$ up to $O(N^{-1})$. -/
theorem log_qPochhammerInf_floor_asymptotics {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let s : ℕ → ℕ := fun N ↦ Nat.floor (δ * N)
    (fun N : ℕ ↦ Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + β * δ) / 2 * Real.log (1 - Real.exp (-β * δ)) +
        Int.fract (δ * N) * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  intro q s
  obtain ⟨C, hC, hsharp⟩ := abs_log_qPochhammerInf_exp_sub_le_sharp hβ hδ
  let c₂ : ℝ := β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))
  rw [isBigO_iff]
  refine ⟨3 * C + |c₂|, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max 1 (Nat.ceil (2 * β))) (Nat.ceil (2 / δ)))]
    with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hβN : 2 * β ≤ (N : ℝ) := (Nat.le_ceil (2 * β)).trans
    (by exact_mod_cast ((le_max_right 1 _).trans (le_max_left _ _)).trans hN)
  have hδN : 2 / δ ≤ (N : ℝ) :=
    (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  let θ : ℝ := Int.fract (δ * N)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg (δ * N)
  have hθ1 : θ < 1 := Int.fract_lt_one (δ * N)
  have h1_le : 1 ≤ (δ / 2) * N := by
    rw [← div_le_iff₀' (by positivity : (0 : ℝ) < δ / 2)]
    linarith [show 1 / (δ / 2) = 2 / δ by ring]
  have hη_le : |-θ| ≤ (δ / 2) * N := by
    rw [abs_neg, abs_of_nonneg hθ0]
    linarith
  have hs_eq : (s N : ℝ) = δ * N - θ := by
    have hfl_int : (s N : ℤ) = ⌊δ * N⌋ := (Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le (by positivity),
       by exact_mod_cast Nat.lt_floor_add_one (δ * N)⟩).symm
    dsimp only [θ]
    rw [Int.fract, ← hfl_int]
    push_cast
    ring
  have hs1_cast : ((s N + 1 : ℕ) : ℝ) = δ * N + (-θ) + 1 := by
    push_cast
    rw [hs_eq]
    ring
  have hpow_eq : q N ^ (s N + 1) = (1 - β / N) ^ (δ * N + (-θ) + 1) := by
    rw [← hs1_cast, Real.rpow_natCast]
  have h0 := hsharp N hN1 hβN (-θ) hη_le
  rw [← hpow_eq] at h0
  have hrate : (N : ℝ)⁻¹ + |-θ| / N + |-θ| ^ 3 / N ^ 2 ≤ 3 * (N : ℝ)⁻¹ := by
    rw [abs_neg, abs_of_nonneg hθ0]
    have hθ_div : θ / N ≤ (N : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hNpos.le) hθ1.le
    have hθ_cube : θ ^ 3 / (N : ℝ) ^ 2 ≤ (N : ℝ)⁻¹ := by
      have hc1 : θ ^ 3 ≤ 1 := by
        calc
          θ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hθ0 hθ1.le 3
          _ = 1 := one_pow 3
      calc
        θ ^ 3 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hc1 (sq_nonneg _)
        _ ≤ 1 / N := div_le_div_of_nonneg_left zero_le_one hNpos (by nlinarith)
        _ = (N : ℝ)⁻¹ := one_div _
    linarith
  have hquad : |((-θ) ^ 2 / N) * c₂| ≤ |c₂| * (N : ℝ)⁻¹ := by
    rw [neg_sq, abs_mul, abs_div, abs_pow, abs_of_nonneg hθ0, abs_of_pos hNpos]
    have hsq1 : θ ^ 2 ≤ 1 := by nlinarith
    calc
      θ ^ 2 / N * |c₂| ≤ 1 / N * |c₂| :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq1 hNpos.le) (abs_nonneg _)
      _ = |c₂| * (N : ℝ)⁻¹ := by rw [one_div, mul_comm]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hsplit :
      Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + β * δ) / 2 * Real.log (1 - Real.exp (-β * δ)) +
          θ * Real.log (1 - Real.exp (-β * δ))) =
      (Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          (-θ) * Real.log (1 - Real.exp (-β * δ)) - (-θ) ^ 2 / N * c₂ +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))) -
        ((-θ) ^ 2 / N) * c₂ := by
    ring
  change |Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N +
        (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
        (1 + β * δ) / 2 * Real.log (1 - Real.exp (-β * δ)) +
        θ * Real.log (1 - Real.exp (-β * δ)))| ≤ _
  rw [hsplit]
  have hmain_le : _ ≤ 3 * C * (N : ℝ)⁻¹ :=
    (h0.trans (mul_le_mul_of_nonneg_left hrate hC.le)).trans_eq (by ring)
  exact (abs_sub _ _).trans (by linarith)

/-- Repaired Proposition 4.2 with the exact RHS error order
$O(|\alpha_N|^3 / \sqrt{N} + \alpha_N^4 / N)$ when $|\alpha_N|$ is bounded away from zero
($|\alpha_N| \ge c > 0$ eventually) and $\alpha = o(N^{1/6})$. -/
theorem log_qPochhammerInf_floor_sqrt_asymptotics_of_eventually_ge {β δ c : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (hc : 0 < c) {α : ℕ → ℝ} (hα_ge : ∀ᶠ N in atTop, c ≤ |α N|)
    (hα : α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6))) :
    (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf
          ((1 - β / N) ^ (Nat.floor (δ * N + α N * Real.sqrt N) + 1)) (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) +
          Int.fract (δ * N + α N * Real.sqrt N) * Real.log (1 - Real.exp (-β * δ)))) =O[atTop]
      (fun N : ℕ ↦ |α N| ^ 3 / Real.sqrt N + (α N) ^ 4 / N) := by
  refine (log_qPochhammerInf_floor_sqrt_asymptotics hβ hδ hα).trans ?_
  rw [isBigO_iff]
  refine ⟨(1 + c⁻¹) ^ 3, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hα_ge] with N hN1 hge
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  have h1_le : 1 ≤ c⁻¹ * |α N| := by
    calc
      (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ c⁻¹ * |α N| := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc.le)
  have hlin : |α N| + 1 ≤ (1 + c⁻¹) * |α N| := by linarith
  have hcube : (|α N| + 1) ^ 3 ≤ (1 + c⁻¹) ^ 3 * |α N| ^ 3 :=
    (pow_le_pow_left₀ (by positivity) hlin 3).trans_eq (mul_pow _ _ 3)
  have hdiv : (|α N| + 1) ^ 3 / Real.sqrt N ≤
      (1 + c⁻¹) ^ 3 * (|α N| ^ 3 / Real.sqrt N + (α N) ^ 4 / N) := by
    have hnn : 0 ≤ (α N) ^ 4 / (N : ℝ) := by positivity
    calc
      (|α N| + 1) ^ 3 / Real.sqrt N ≤ ((1 + c⁻¹) ^ 3 * |α N| ^ 3) / Real.sqrt N :=
        div_le_div_of_nonneg_right hcube hspos.le
      _ = (1 + c⁻¹) ^ 3 * (|α N| ^ 3 / Real.sqrt N) := mul_div_assoc _ _ _
      _ ≤ (1 + c⁻¹) ^ 3 * (|α N| ^ 3 / Real.sqrt N + (α N) ^ 4 / N) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (by positivity)
  have hlhs_nn : 0 ≤ (|α N| + 1) ^ 3 / Real.sqrt N := by positivity
  have hrhs_nn : 0 ≤ |α N| ^ 3 / Real.sqrt N + (α N) ^ 4 / N := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn]
  exact hdiv

/-- Small-$\alpha$ counterexample to Proposition 4.2's literal $O(|\alpha|^3/\sqrt{N} +
\alpha^4/N)$ remainder even when the fractional part $\{\delta N + \alpha\sqrt{N}\}$ vanishes: at
$\beta = \delta = 1$ and $\alpha(N) = N^{-1/4}$, along $N = (m + 1)^4$ the fractional part is
identically $0$, yet $(m + 1)^3 \cdot \mathrm{err}((m + 1)^4) \to -e^{-1} / (1 - e^{-1}) < 0$,
refuting $\mathrm{err} = O(|\alpha|^3/\sqrt{N} + \alpha^4/N)$. -/
theorem paper_eq_lnqsqrtNq_small_alpha_counterexample :
    let β : ℝ := 1
    let δ : ℝ := 1
    let α : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(1 / 4 : ℝ))
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let s : ℕ → ℕ := fun N ↦ Nat.floor (δ * N + α N * Real.sqrt N)
    let err : ℕ → ℝ := fun N ↦
      Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          α N * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          α N ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))
    α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6)) ∧
      (∀ m : ℕ, Int.fract (δ * (((m + 1) ^ 4 : ℕ) : ℝ) +
        α ((m + 1) ^ 4) * Real.sqrt (((m + 1) ^ 4 : ℕ) : ℝ)) = 0) ∧
      -Real.exp (-1) / (1 - Real.exp (-1)) < 0 ∧
      Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 3) * err ((m + 1) ^ 4)) atTop
        (𝓝 (-Real.exp (-1) / (1 - Real.exp (-1)))) ∧
      ¬ (err =O[atTop] (fun N : ℕ ↦ |α N| ^ 3 / Real.sqrt N + (α N) ^ 4 / N)) := by
  intro β δ α q s err
  have hα_o : α =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop 1] with N hN h0
      exact False.elim ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne' h0))]
    have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(5 / 12 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [α]
    rw [← Real.rpow_sub (Nat.cast_pos.mpr hN)]
    congr 1
    norm_num
  have hprod_m : ∀ m : ℕ,
      α ((m + 1) ^ 4) * Real.sqrt (((m + 1) ^ 4 : ℕ) : ℝ) = (m + 1 : ℝ) := fun m ↦ by
    have hMpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hcast : (((m + 1) ^ 4 : ℕ) : ℝ) = (m + 1 : ℝ) ^ (4 : ℝ) := by norm_cast
    dsimp only [α]
    rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos.le, ← Real.rpow_mul hMpos.le,
      ← Real.rpow_add hMpos]
    norm_num
  have hfract0 : ∀ m : ℕ, Int.fract (δ * (((m + 1) ^ 4 : ℕ) : ℝ) +
      α ((m + 1) ^ 4) * Real.sqrt (((m + 1) ^ 4 : ℕ) : ℝ)) = 0 := fun m ↦ by
    rw [hprod_m m]
    have hnat : δ * (((m + 1) ^ 4 : ℕ) : ℝ) + (m + 1 : ℝ) =
        (((m + 1) ^ 4 + (m + 1) : ℕ) : ℝ) := by
      dsimp only [δ]
      push_cast
      ring
    rw [hnat]
    exact Int.fract_natCast _
  have hlim_neg : -Real.exp (-1) / (1 - Real.exp (-1)) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (one_sub_exp_neg_pos one_pos)
  set d₀ : ℝ := 1 - Real.exp (-1)
  set g₁1 : ℝ := Real.exp (-1) / d₀
  obtain ⟨C₀, _, hsharp0⟩ := abs_log_qPochhammerInf_exp_sub_le_sharp one_pos one_pos
  have htend_sub : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 3) * err ((m + 1) ^ 4)) atTop
      (𝓝 (-Real.exp (-1) / (1 - Real.exp (-1)))) := by
    rw [← tendsto_sub_nhds_zero_iff]
    set K_err : ℝ := C₀ + 2 * |g₁1| + 16 * d₀⁻¹ ^ 2
    have hdom : Tendsto (fun m : ℕ ↦ K_err / (m + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).const_mul K_err
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with m hm
    set M : ℕ := m + 1
    set N : ℕ := M ^ 4
    have hM_cast : (M : ℝ) = (m : ℝ) + 1 := by
      dsimp only [M]
      push_cast
      rfl
    have hM2 : 2 ≤ M := by omega
    have hMpos : (0 : ℝ) < M := by positivity
    have hN1 : 1 ≤ N := by
      dsimp only [N]
      have : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
      omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hMN : (N : ℝ) = (M : ℝ) ^ 4 := by
      dsimp only [N]
      push_cast
      rfl
    have hq0 : 0 < q N := by
      dsimp only [q, β]
      have : (1 : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by
        dsimp only [N]
        have : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
        exact_mod_cast (show 1 < M ^ 4 by omega))
      linarith
    have hq1 : q N < 1 := by
      dsimp only [q, β]
      linarith [div_pos one_pos hNpos]
    have hprod_M : α N * Real.sqrt N = (M : ℝ) := by
      rw [hM_cast]
      exact hprod_m m
    have hs_eq : s N = N + M := by
      dsimp only [s]
      rw [hprod_M]
      have hnat : δ * (N : ℝ) + (M : ℝ) = ((N + M : ℕ) : ℝ) := by
        dsimp only [δ]
        push_cast
        ring
      rw [hnat, Nat.floor_natCast]
    have hlog_diff : Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        Real.log (TauCeti.qPochhammerInf (q N ^ (N + 1)) (q N)) =
        ∑ j ∈ Finset.range M, (-Real.log (1 - q N ^ (N + 1 + j))) := by
      rw [hs_eq]
      exact log_qPochhammerInf_pow_add_sub_eq_sum hq0.le hq1 N M
    have herr0_le : |Real.log (TauCeti.qPochhammerInf (q N ^ (N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-1))) * N +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-1)) -
          Real.log d₀)| ≤ C₀ * (N : ℝ)⁻¹ := by
      have h2N : (2 : ℝ) ≤ N := by
        dsimp only [N]
        have : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
        exact_mod_cast (show 2 ≤ M ^ 4 by omega)
      have h0_eta : |(0 : ℝ)| ≤ (1 / 2 : ℝ) * N := by
        rw [abs_zero]
        positivity
      have h0 := hsharp0 N hN1 (by linarith) 0 h0_eta
      have hpow0 : (1 - (1 : ℝ) / N) ^ ((1 : ℝ) * N + 0 + 1) = q N ^ (N + 1) := by
        dsimp only [q, β]
        rw [one_mul, add_zero, ← Nat.cast_add_one, Real.rpow_natCast]
      rw [hpow0] at h0
      refine le_trans ?_ (h0.trans_eq (by simp))
      refine le_of_eq (congrArg abs ?_)
      dsimp only [q, β, d₀]
      rw [mul_one (-1 : ℝ), div_one]
      ring
    have hsum_approx := sum_neg_log_q_pow_approx hM2
    have hα_sq : α N ^ 2 = (M : ℝ) ^ 2 / N := by
      have h1 : (α N * Real.sqrt N) ^ 2 = (M : ℝ) ^ 2 := by rw [hprod_M]
      rw [mul_pow, Real.sq_sqrt hNpos.le] at h1
      exact (eq_div_iff hNpos.ne').mpr h1
    have herr_split : err N - (-g₁1) * ((M : ℝ) / N) =
        (Real.log (TauCeti.qPochhammerInf (q N ^ (N + 1)) (q N)) -
          (-(MultipleZeta.polylog 2 (Real.exp (-1))) * N +
            (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-1)) - Real.log d₀)) +
        ((∑ j ∈ Finset.range M, (-Real.log (1 - q N ^ (N + 1 + j)))) -
          (-(M : ℝ) * Real.log d₀ + (-g₁1) * ((M : ℝ) ^ 2 / (2 * N) + (M : ℝ) / N))) := by
      have hmain_alg : α N * Real.log d₀ * Real.sqrt N = (M : ℝ) * Real.log d₀ := by
        linear_combination Real.log d₀ * hprod_M
      have hexp1 : -β * δ = (-1 : ℝ) := by
        dsimp only [β, δ]
        ring
      have hg_half : β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ))) = g₁1 / 2 := by
        rw [hexp1]
        dsimp only [β, g₁1, d₀]
        rw [one_mul, mul_comm 2, div_mul_eq_div_div]
      have hcoef1 : (1 + δ * β) / 2 = (1 : ℝ) := by
        dsimp only [β, δ]
        norm_num
      dsimp only [err]
      rw [hg_half, hcoef1, hexp1, hα_sq]
      dsimp only [β]
      change Real.log (TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-1)) / 1) * N - α N * Real.log d₀ * Real.sqrt N -
          (M : ℝ) ^ 2 / N * (g₁1 / 2) + 1 / 2 * MultipleZeta.polylog 2 (Real.exp (-1)) -
          1 * Real.log d₀) - (-g₁1) * ((M : ℝ) / N) = _
      rw [hmain_alg]
      linear_combination hlog_diff
    have herr_bound : |err N - (-g₁1) * ((M : ℝ) / N)| ≤ K_err / (M : ℝ) ^ 4 := by
      rw [herr_split]
      have hb1 : C₀ * (N : ℝ)⁻¹ = C₀ / (M : ℝ) ^ 4 := by
        rw [hMN, div_eq_mul_inv]
      have hb2 : (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤
          (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) / (M : ℝ) ^ 4 := by
        rw [hMN]
        have hM_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        have hpow_le : (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 5 := by
          calc
            (M : ℝ) ^ 4 = (M : ℝ) ^ 4 * 1 := (mul_one _).symm
            _ ≤ (M : ℝ) ^ 4 * M := mul_le_mul_of_nonneg_left hM_le (by positivity)
            _ = (M : ℝ) ^ 5 := (pow_succ _ 4).symm
        calc
          (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 3 / ((M : ℝ) ^ 4) ^ 2
              = (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) / (M : ℝ) ^ 5 := by
            field_simp [hMpos.ne']
          _ ≤ (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) / (M : ℝ) ^ 4 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have hsum_approx' : |(∑ j ∈ Finset.range M, (-Real.log (1 - q N ^ (N + 1 + j)))) -
          (-(M : ℝ) * Real.log d₀ + (-g₁1) * ((M : ℝ) ^ 2 / (2 * N) + (M : ℝ) / N))| ≤
          (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) * (M : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
        simpa only [N, q, β, d₀, g₁1] using hsum_approx
      exact (abs_add_le _ _).trans (by
        dsimp only [K_err]
        linarith [herr0_le, hb1, hsum_approx', hb2,
          show C₀ / (M : ℝ) ^ 4 + (2 * |g₁1| + 16 * d₀⁻¹ ^ 2) / (M : ℝ) ^ 4 =
            (C₀ + 2 * |g₁1| + 16 * d₀⁻¹ ^ 2) / (M : ℝ) ^ 4 by ring])
    rw [Real.norm_eq_abs, ← hM_cast]
    have hgoal_eq : (M : ℝ) ^ 3 * err N - (-Real.exp (-1) / (1 - Real.exp (-1))) =
        (M : ℝ) ^ 3 * (err N - (-g₁1) * ((M : ℝ) / N)) := by
      rw [hMN]
      dsimp only [g₁1, d₀]
      field_simp [hMpos.ne']
    rw [hgoal_eq, abs_mul, abs_of_pos (by positivity : 0 < (M : ℝ) ^ 3)]
    calc
      (M : ℝ) ^ 3 * |err N - (-g₁1) * ((M : ℝ) / N)| ≤ (M : ℝ) ^ 3 * (K_err / (M : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left herr_bound (by positivity)
      _ = K_err / (M : ℝ) := by
        field_simp [hMpos.ne']
  have hnot_O : ¬ (err =O[atTop] (fun N : ℕ ↦ |α N| ^ 3 / Real.sqrt N + (α N) ^ 4 / N)) := by
    intro hO
    have hsub_nat : Tendsto (fun m : ℕ ↦ (m + 1) ^ 4) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
        have h1 : m + 1 ≤ (m + 1) ^ 4 := Nat.le_self_pow (by norm_num) (m + 1)
        omega⟩
    have hcomp := hO.comp_tendsto hsub_nat
    have hmul_O := (isBigO_refl (fun m : ℕ ↦ (m + 1 : ℝ) ^ 3) atTop).mul hcomp
    have hrhs_zero : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ 3 *
        (|α ((m + 1) ^ 4)| ^ 3 / Real.sqrt (((m + 1) ^ 4 : ℕ) : ℝ) +
          (α ((m + 1) ^ 4)) ^ 4 / (((m + 1) ^ 4 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hinv_m : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hd1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hinv_m.pow 2
      have hd5 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 5) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 5 ≠ 0)] using hinv_m.pow 5
      have hd2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2 + ((m : ℝ) + 1)⁻¹ ^ 5) atTop (𝓝 0) := by
        simpa using hd1.add hd5
      refine hd2.congr fun m ↦ ?_
      have hMpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hs : Real.sqrt (((m + 1) ^ 4 : ℕ) : ℝ) = (m + 1 : ℝ) ^ 2 := by
        have hsq4 : (((m + 1) ^ 4 : ℕ) : ℝ) = ((m + 1 : ℝ) ^ 2) ^ 2 := by
          push_cast
          ring
        rw [hsq4, Real.sqrt_sq (by positivity)]
      have hα_m : α ((m + 1) ^ 4) = (m + 1 : ℝ)⁻¹ := by
        have hp := hprod_m m
        rw [hs] at hp
        field_simp [hMpos.ne'] at hp ⊢
        linarith
      rw [hα_m, hs, abs_of_pos (inv_pos.mpr hMpos)]
      push_cast
      field_simp [hMpos.ne']
    have hzero := hmul_O.trans_tendsto hrhs_zero
    exact hlim_neg.ne (tendsto_nhds_unique hzero htend_sub).symm
  exact ⟨hα_o, hfract0, hlim_neg, htend_sub, hnot_O⟩

end UniformTaylorAndSection4

/-! ### Perturbed Square-Root Bounds and Boundary-Scale Limit -/

section PerturbedAndBoundary

/-- Uniform non-asymptotic expansion bound for
$\log ((1 - \beta/N)^{\delta N + \xi \sqrt{N} + \theta + 1}; 1 - \beta/N)_\infty$ with
$|\theta| \le B$, valid whenever $|\xi|\sqrt{N} + B \le (\delta / 2) N$. -/
theorem abs_log_qPochhammerInf_perturbed_sqrt_bound {β δ B : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hB : 0 ≤ B) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 2 * β ≤ (N : ℝ) → ∀ ξ θ : ℝ,
      |θ| ≤ B → |ξ| * Real.sqrt N + B ≤ (δ / 2) * N →
      |Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (δ * N + ξ * Real.sqrt N + θ + 1))
          (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          ξ * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          ξ ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) -
          θ * Real.log (1 - Real.exp (-β * δ)))| ≤
        C * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
  obtain ⟨C₀, hC₀, hbound⟩ := abs_log_qPochhammerInf_exp_sub_le hβ hδ
  let c₂ : ℝ := β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))
  refine ⟨C₀ * (B + 1) ^ 3 + (2 * B + B ^ 2) * |c₂| + 1, by positivity, ?_⟩
  intro N hN hβN ξ θ hθ hξN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hs_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hNge1
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  let η : ℝ := ξ * Real.sqrt N + θ
  have hη_le : |η| ≤ (δ / 2) * N := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_pos hspos]; linarith)
  have hmain := hbound N hN hβN η hη_le
  have hsplit :
      Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (δ * N + ξ * Real.sqrt N + θ + 1))
          (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          ξ * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N - ξ ^ 2 * c₂ +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) -
          θ * Real.log (1 - Real.exp (-β * δ))) =
        (Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (δ * N + η + 1)) (1 - β / N)) -
          (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
            η * Real.log (1 - Real.exp (-β * δ)) - η ^ 2 / N * c₂ +
            (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
            (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)))) -
        (2 * ξ * θ / Real.sqrt N + θ ^ 2 / N) * c₂ := by
    have hη_sq : η ^ 2 / N = ξ ^ 2 + 2 * ξ * θ / Real.sqrt N + θ ^ 2 / N := by
      have hcubeN : Real.sqrt N ^ 3 = N * Real.sqrt N := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hsq]
      dsimp only [η]; rw [add_sq, mul_pow]; field_simp [hNpos.ne', hspos.ne']
      ring_nf; rw [hcubeN, hsq]; ring
    have hexp_eq : δ * N + ξ * Real.sqrt N + θ + 1 = δ * N + η + 1 := by dsimp only [η]; ring
    rw [hexp_eq, hη_sq]; dsimp only [η]; ring
  have hη_err : (|η| / Real.sqrt N + 1) ^ 3 / Real.sqrt N ≤
      (B + 1) ^ 3 * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
    have hη_abs : |η| ≤ |ξ| * Real.sqrt N + B := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos hspos]; linarith)
    have h1 : |η| / Real.sqrt N + 1 ≤ (B + 1) * (|ξ| + 1) := by
      calc
        |η| / Real.sqrt N + 1 ≤ (|ξ| * Real.sqrt N + B) / Real.sqrt N + 1 := by gcongr
        _ = |ξ| + B / Real.sqrt N + 1 := by field_simp [hspos.ne']
        _ ≤ |ξ| + B + 1 := by linarith [div_le_self hB hs_ge1]
        _ ≤ (B + 1) * (|ξ| + 1) := by nlinarith [abs_nonneg ξ]
    have hcube : (|η| / Real.sqrt N + 1) ^ 3 ≤ ((B + 1) * (|ξ| + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    calc
      (|η| / Real.sqrt N + 1) ^ 3 / Real.sqrt N ≤ ((B + 1) * (|ξ| + 1)) ^ 3 / Real.sqrt N :=
        div_le_div_of_nonneg_right hcube hspos.le
      _ = (B + 1) ^ 3 * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by ring
  have hpoly : 2 * B * |ξ| + B ^ 2 ≤ (2 * B + B ^ 2) * (|ξ| + 1) ^ 3 := by
    have hξ_nn := abs_nonneg ξ
    have h1 : 1 ≤ (|ξ| + 1) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : |ξ| ≤ (|ξ| + 1) ^ 3 := by
      calc
        |ξ| ≤ |ξ| + 1 := by linarith
        _ = (|ξ| + 1) ^ 1 := (pow_one _).symm
        _ ≤ (|ξ| + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [sq_nonneg B]
  have hrem2 : |(2 * ξ * θ / Real.sqrt N + θ ^ 2 / N) * c₂| ≤
      (2 * B + B ^ 2) * |c₂| * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
    have h1N : 1 / (N : ℝ) ≤ 1 / Real.sqrt N := one_div_le_one_div_of_le hspos
      (Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith only [hNge1]⟩)
    have h_a : |2 * ξ * θ / Real.sqrt N| ≤ 2 * B * |ξ| / Real.sqrt N := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hspos, abs_of_pos two_pos]
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg ξ]) hspos.le
    have h_b : |θ ^ 2 / N| ≤ B ^ 2 / Real.sqrt N := by
      rw [abs_div, abs_pow, abs_of_pos hNpos]
      have hθ2 : |θ| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ 2
      calc
        |θ| ^ 2 / N ≤ B ^ 2 * (1 / N) := by rw [div_eq_mul_one_div]; gcongr
        _ ≤ B ^ 2 * (1 / Real.sqrt N) := mul_le_mul_of_nonneg_left h1N (sq_nonneg B)
        _ = B ^ 2 / Real.sqrt N := by ring
    have hinner := (abs_add_le _ _).trans ((add_le_add h_a h_b).trans ((by ring :
      2 * B * |ξ| / Real.sqrt N + B ^ 2 / Real.sqrt N =
        (2 * B * |ξ| + B ^ 2) / Real.sqrt N).trans_le
      (div_le_div_of_nonneg_right hpoly hspos.le)))
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hinner (abs_nonneg _)).trans_eq (by ring)
  rw [hsplit]
  have h1 : _ ≤ C₀ * (B + 1) ^ 3 * ((|ξ| + 1) ^ 3 / Real.sqrt N) :=
    (hmain.trans (mul_le_mul_of_nonneg_left hη_err hC₀.le)).trans_eq (by ring)
  have hadd : C₀ * (B + 1) ^ 3 * ((|ξ| + 1) ^ 3 / Real.sqrt N) +
      (2 * B + B ^ 2) * |c₂| * ((|ξ| + 1) ^ 3 / Real.sqrt N) ≤
      (C₀ * (B + 1) ^ 3 + (2 * B + B ^ 2) * |c₂| + 1) * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
    have : 0 ≤ (|ξ| + 1) ^ 3 / Real.sqrt N := by positivity
    nlinarith
  exact le_trans (abs_sub _ _) ((add_le_add h1 hrem2).trans hadd)

/-- Natural-exponent form of `abs_log_qPochhammerInf_perturbed_sqrt_bound` for $m \in \mathbb{N}$
with $|m - (\delta N + \xi \sqrt{N})| \le B$. -/
theorem abs_log_qPochhammerInf_nat_perturbed_sqrt_bound {β δ B : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hB : 0 ≤ B) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 2 * β ≤ (N : ℝ) → ∀ (m : ℕ) (ξ : ℝ),
      |(m : ℝ) - (δ * N + ξ * Real.sqrt N)| ≤ B → |ξ| * Real.sqrt N + B ≤ (δ / 2) * N →
      |Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (m + 1)) (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β) * N -
          ξ * Real.log (1 - Real.exp (-β * δ)) * Real.sqrt N -
          ξ ^ 2 * (β * Real.exp (-β * δ) / (2 * (1 - Real.exp (-β * δ)))) +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * δ)) -
          (1 + δ * β) / 2 * Real.log (1 - Real.exp (-β * δ)) -
          ((m : ℝ) - (δ * N + ξ * Real.sqrt N)) * Real.log (1 - Real.exp (-β * δ)))| ≤
        C * ((|ξ| + 1) ^ 3 / Real.sqrt N) := by
  obtain ⟨C, hC, hbound⟩ := abs_log_qPochhammerInf_perturbed_sqrt_bound hβ hδ hB
  refine ⟨C, hC, fun N hN hβN m ξ hm hξN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1t : 0 < 1 - β / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNpos]; linarith
  have hpow : (1 - β / (N : ℝ)) ^ (m + 1) =
      (1 - β / (N : ℝ)) ^
        (δ * N + ξ * Real.sqrt N + ((m : ℝ) - (δ * N + ξ * Real.sqrt N)) + 1) := by
    rw [← show ((m + 1 : ℕ) : ℝ) =
      δ * N + ξ * Real.sqrt N + ((m : ℝ) - (δ * N + ξ * Real.sqrt N)) + 1 by push_cast; ring,
      Real.rpow_natCast]
  rw [hpow]
  exact hbound N hN hβN ξ ((m : ℝ) - (δ * N + ξ * Real.sqrt N)) hm hξN

private lemma tendsto_one_div_mul_log_qPochhammerInf_of_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    {m : ℕ → ℕ} (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) / N) atTop (𝓝 c)) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf (q N ^ (m N + 1)) (q N)))
      atTop (𝓝 (-MultipleZeta.polylog 2 (Real.exp (-β * c)) / β)) := by
  intro q
  obtain ⟨C, hC, hsharp⟩ := abs_log_qPochhammerInf_exp_sub_le_sharp hβ hc
  have hinv_nat : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let L₁ : ℝ := Real.log (1 - Real.exp (-β * c))
  let c₂ : ℝ := β * Real.exp (-β * c) / (2 * (1 - Real.exp (-β * c)))
  let c₀ : ℝ := |(1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁|
  let η : ℕ → ℝ := fun N ↦ (m N : ℝ) - c * N
  have hη_div : Tendsto (fun N : ℕ ↦ η N / N) atTop (𝓝 0) := by
    have hsub := hm.sub_const c
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [η]; field_simp [hNpos.ne']
  have hη_ev : ∀ᶠ N : ℕ in atTop, |η N| ≤ (c / 2) * N := by
    filter_upwards [eventually_ge_atTop 1,
      hη_div.abs.eventually (Iio_mem_nhds (by rw [abs_zero]; positivity : |0| < c / 2))]
      with N hN hlt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos] at hlt
    exact hlt.le
  rw [← tendsto_sub_nhds_zero_iff]
  have hdom : Tendsto (fun N : ℕ ↦
      C * ((N : ℝ)⁻¹ ^ 2 + |η N / N| * (N : ℝ)⁻¹ + |η N / N| ^ 3) +
        |η N / N| * |L₁| + (η N / N) ^ 2 * |c₂| + c₀ * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦
        C * ((N : ℝ)⁻¹ ^ 2 + |η N / N| * (N : ℝ)⁻¹ + |η N / N| ^ 3)) atTop (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by simpa using hinv_nat.pow 2
      have hb : Tendsto (fun N : ℕ ↦ |η N / N| * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hη_div.abs.mul hinv_nat
      have hc3 : Tendsto (fun N : ℕ ↦ |η N / N| ^ 3) atTop (𝓝 0) := by
        simpa using hη_div.abs.pow 3
      simpa using ((ha.add hb).add hc3).const_mul C
    have h2 : Tendsto (fun N : ℕ ↦ |η N / N| * |L₁|) atTop (𝓝 0) := by
      simpa using hη_div.abs.mul_const |L₁|
    have h3 : Tendsto (fun N : ℕ ↦ (η N / N) ^ 2 * |c₂|) atTop (𝓝 0) := by
      simpa using (hη_div.pow 2).mul_const |c₂|
    have h4 : Tendsto (fun N : ℕ ↦ c₀ * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_nat.const_mul c₀
    simpa using ((h1.add h2).add h3).add h4
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hη_ev] with N hN hη
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1t : 0 < 1 - β / (N : ℝ) := by rw [sub_pos, div_lt_one hNpos]; linarith
  have hb : |Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (c * N + η N + 1)) (1 - β / N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * c)) / β) * N - η N * L₁ -
        (η N) ^ 2 / N * c₂ +
        ((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁))| ≤
      C * ((N : ℝ)⁻¹ + |η N| / N + |η N| ^ 3 / N ^ 2) := by
    convert hsharp N hN1 hβN (η N) hη using 2
    dsimp only [L₁, c₂]; ring
  have hpow : q N ^ (m N + 1) = (1 - β / (N : ℝ)) ^ (c * N + η N + 1) := by
    dsimp only [q]
    rw [← show ((m N + 1 : ℕ) : ℝ) = c * N + η N + 1 by dsimp only [η]; push_cast; ring,
      Real.rpow_natCast]
  rw [hpow, Real.norm_eq_abs]
  rw [show (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (c * N + η N + 1))
        (1 - β / N)) - (-MultipleZeta.polylog 2 (Real.exp (-β * c)) / β) =
      (N : ℝ)⁻¹ * (Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (c * N + η N + 1))
          (1 - β / N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * c)) / β) * N - η N * L₁ -
          (η N) ^ 2 / N * c₂ +
          ((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁))) +
      (-((η N / N) * L₁) - (η N / N) ^ 2 * c₂ +
        ((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁) *
          (N : ℝ)⁻¹) by
      field_simp [hNpos.ne', hβ.ne']; ring]
  have h_err_eq : (N : ℝ)⁻¹ * (C * ((N : ℝ)⁻¹ + |η N| / N + |η N| ^ 3 / N ^ 2)) =
      C * ((N : ℝ)⁻¹ ^ 2 + |η N / N| * (N : ℝ)⁻¹ + |η N / N| ^ 3) := by
    rw [abs_div, abs_of_pos hNpos]; field_simp [hNpos.ne']
  have h1 : |(N : ℝ)⁻¹ * (Real.log (TauCeti.qPochhammerInf ((1 - β / N) ^ (c * N + η N + 1))
      (1 - β / N)) -
      (-(MultipleZeta.polylog 2 (Real.exp (-β * c)) / β) * N - η N * L₁ -
        (η N) ^ 2 / N * c₂ +
        ((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁)))| ≤
      C * ((N : ℝ)⁻¹ ^ 2 + |η N / N| * (N : ℝ)⁻¹ + |η N / N| ^ 3) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos), ← h_err_eq]
    exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNpos.le)
  have h2 : |-((η N / N) * L₁) - (η N / N) ^ 2 * c₂ +
      ((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁) *
        (N : ℝ)⁻¹| ≤ |η N / N| * |L₁| + (η N / N) ^ 2 * |c₂| + c₀ * (N : ℝ)⁻¹ := by
    have htri : |-((η N / N) * L₁) - (η N / N) ^ 2 * c₂ +
        ((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁) *
          (N : ℝ)⁻¹| ≤
        |-((η N / N) * L₁)| + |(η N / N) ^ 2 * c₂| +
        |((1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * c)) - (1 + c * β) / 2 * L₁) *
          (N : ℝ)⁻¹| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_neg, abs_mul, abs_mul, abs_pow, sq_abs, abs_mul, abs_of_pos (inv_pos.mpr hNpos)] at htri
    exact htri
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

/-- **First-order logarithmic limit for $q$-Pochhammer symbols** across all $c \in [0, 1]$:
for $\beta > 0$, $q_N = 1 - \beta / N$, and any sequence $m : \mathbb{N} \to \mathbb{N}$ with
$m_N / N \to c \in [0, 1]$,
$$\lim_{N \to \infty} \frac{1}{N} \log (q_N^{m_N + 1}; q_N)_\infty =
-\frac{\mathrm{Li}_2(e^{-\beta c})}{\beta}.$$ -/
theorem tendsto_one_div_mul_log_qPochhammerInf_of_tendsto {β c : ℝ} (hβ : 0 < β) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {m : ℕ → ℕ} (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) / N) atTop (𝓝 c)) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf (q N ^ (m N + 1)) (q N)))
      atTop (𝓝 (-MultipleZeta.polylog 2 (Real.exp (-β * c)) / β)) := by
  intro q
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · rw [mul_zero, Real.exp_zero, MultipleZeta.polylog_two_one, tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hself := tendsto_one_div_mul_log_qPochhammerInf_self hβ
      have hev_lt : ∀ᶠ N : ℕ in atTop,
          r < (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf (q N) (q N)) :=
        hself.eventually (Ioi_mem_nhds (by convert hr using 1; ring))
      filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hev_lt] with N hN hlt
      have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
      have hβN : 2 * β ≤ (N : ℝ) :=
        (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hq0 : 0 ≤ q N := by dsimp only [q]; rw [sub_nonneg, div_le_one hNpos]; linarith
      have hq1 : q N < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
      have hmono := monotone_qPochhammerInf_pow hq0 hq1 (Nat.zero_le (m N))
      dsimp only at hmono
      rw [zero_add, pow_one] at hmono
      have hpos1 : 0 < TauCeti.qPochhammerInf (q N) (q N) :=
        qPochhammerInf_pos_of_Ico ⟨hq0, hq1⟩ ⟨hq0, hq1⟩
      have hlog : Real.log (TauCeti.qPochhammerInf (q N) (q N)) ≤
          Real.log (TauCeti.qPochhammerInf (q N ^ (m N + 1)) (q N)) :=
        Real.log_le_log hpos1 hmono
      exact hlt.trans_le (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le))
    · let g : ℝ → ℝ := fun ε ↦ -MultipleZeta.polylog 2 (Real.exp (-β * ε)) / β
      have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
        have hexp : ContinuousWithinAt (fun ε : ℝ ↦ Real.exp (-β * ε)) (Ici 0) 0 :=
          ((continuous_const.mul continuous_id).rexp).continuousWithinAt
        have hmaps : MapsTo (fun ε : ℝ ↦ Real.exp (-β * ε)) (Ici 0) (Icc (-1) 1) := by
          intro ε hε
          exact ⟨by linarith [Real.exp_pos (-β * ε)],
            Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hε])⟩
        have hpoly : ContinuousWithinAt (MultipleZeta.polylog 2) (Icc (-1) 1)
            (Real.exp (-β * 0)) :=
          (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).continuousWithinAt
            (hmaps (mem_Ici.mpr le_rfl))
        have hcomp : ContinuousWithinAt (fun ε : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * ε)))
            (Ici 0) 0 :=
          ContinuousWithinAt.comp (g := MultipleZeta.polylog 2)
            (f := fun ε : ℝ ↦ Real.exp (-β * ε)) hpoly hexp hmaps
        simpa [g] using (hcomp.neg).div_const β
      have hg0 : g 0 < r := by
        simpa [g, MultipleZeta.polylog_two_one, neg_div] using hr
      obtain ⟨δ, hδ_mem, hδ_lt⟩ := Filter.eventually_iff_exists_mem.mp
        (hg_cont.eventually (Iio_mem_nhds hg0))
      rw [mem_nhdsWithin] at hδ_mem
      obtain ⟨U, hU_open, h0U, hU_sub⟩ := hδ_mem
      obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
      let ε : ℝ := min (1 / 2) (η / 2)
      have hε_pos : 0 < ε := by positivity
      have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hε_mem : ε ∈ U ∩ Ici 0 :=
        ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
                   exact (min_le_right _ _).trans_lt (by linarith)), hε_pos.le⟩
      have hgε : g ε < r := hδ_lt ε (hU_sub hε_mem)
      let m_ε : ℕ → ℕ := fun N ↦ Nat.floor (ε * N)
      have hm_ε_tend : Tendsto (fun N : ℕ ↦ (m_ε N : ℝ) / N) atTop (𝓝 ε) := by
        rw [← tendsto_sub_nhds_zero_iff]
        refine squeeze_zero_norm' ?_
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hfl_le : (m_ε N : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
        have hfl_gt : ε * N - 1 < (m_ε N : ℝ) := by linarith [Nat.lt_floor_add_one (ε * N)]
        have hnonpos : (m_ε N : ℝ) / N - ε ≤ 0 := by
          rw [div_sub' hNpos.ne']; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
        rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
        dsimp only [Function.comp_apply]
        have h1 : ε * N - (m_ε N : ℝ) ≤ 1 := by linarith
        have h2 : (ε * N - (m_ε N : ℝ)) / N ≤ 1 / N := div_le_div_of_nonneg_right h1 hNpos.le
        have h3 : -((m_ε N : ℝ) / N - ε) = (ε * N - (m_ε N : ℝ)) / N := by
          field_simp [hNpos.ne']; ring
        rw [h3]
        exact h2.trans_eq (one_div _)
      have hlim_ε := tendsto_one_div_mul_log_qPochhammerInf_of_pos hβ hε_pos hm_ε_tend
      have hev_ε : ∀ᶠ N : ℕ in atTop,
          (N : ℝ)⁻¹ * Real.log (TauCeti.qPochhammerInf (q N ^ (m_ε N + 1)) (q N)) < r :=
        hlim_ε.eventually (Iio_mem_nhds hgε)
      have hev_m : ∀ᶠ N : ℕ in atTop, (m N : ℝ) / N < ε / 2 :=
        hm.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
      filter_upwards [eventually_ge_atTop (max (max 1 (Nat.ceil (2 * β))) (Nat.ceil (2 / ε))),
        hev_ε, hev_m] with N hN hlt_ε hm_lt
      have hN1 : 1 ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
      have hβN : 2 * β ≤ (N : ℝ) := (Nat.le_ceil (2 * β)).trans
        (by exact_mod_cast ((le_max_right 1 _).trans (le_max_left _ _)).trans hN)
      have hεN : 2 / ε ≤ (N : ℝ) :=
        (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast (le_max_right _ _).trans hN)
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hq0 : 0 ≤ q N := by dsimp only [q]; rw [sub_nonneg, div_le_one hNpos]; linarith
      have hq1 : q N < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
      have hm_le_ε : m N ≤ m_ε N := by
        have hm_le1 : (m N : ℝ) < (ε / 2) * N := (div_lt_iff₀ hNpos).mp hm_lt
        have h1_le : 1 ≤ (ε / 2) * N := by
          rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ε / 2)]
          linarith [show 1 / (ε / 2) = 2 / ε by ring]
        have hlt_fl : (m N : ℝ) < (m_ε N : ℝ) + 1 := by
          linarith [Nat.lt_floor_add_one (ε * N)]
        have : m N < m_ε N + 1 := by exact_mod_cast hlt_fl
        omega
      have hmono := monotone_qPochhammerInf_pow hq0 hq1 hm_le_ε
      have hpos1 : 0 < TauCeti.qPochhammerInf (q N ^ (m N + 1)) (q N) :=
        qPochhammerInf_pos_of_Ico ⟨pow_nonneg hq0 _, pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero _)⟩
          ⟨hq0, hq1⟩
      have hlog : Real.log (TauCeti.qPochhammerInf (q N ^ (m N + 1)) (q N)) ≤
          Real.log (TauCeti.qPochhammerInf (q N ^ (m_ε N + 1)) (q N)) :=
        Real.log_le_log hpos1 hmono
      exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le)).trans_lt hlt_ε
  · exact tendsto_one_div_mul_log_qPochhammerInf_of_pos hβ hc_pos hm

end PerturbedAndBoundary

end Papers.arxiv_2409_10415

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SectorEulerMaclaurin
public import Papers.arxiv_2406_18480.GeneratingFunctions

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Generating-Function Asymptotics and Major-Arc Estimates

This module establishes the asymptotic expansions and major-arc estimates for the hook-length
generating functions $A_t^*(e^{-z})$, $B_t^*(e^{-z})$, their normalized ratios $K_t(e^{-z})$,
$L_t(e^{-z})$, and the auxiliary series $F_{a,b,c}(e^{-z})$ as $z \to 0$.

## Main declarations

- **Laurent expansions and asymptotics for $K_t(e^{-z})$ and $A_t^*(e^{-z})$**:
  `scHookRatio_laurent_even`, `scHookRatio_laurent_odd`, `scHookRatio_sub_half_inv_isBigO`,
  `scHookRatio_isEquivalent_rhp`, `scHookRatio_isEquivalent`, `scHookGenFun_isEquivalent`.
- **Shift-1 complex Euler–Maclaurin formula**: `sector_euler_maclaurin_cdh`.
- **Stolz-sector asymptotics for $F_{a,b,c}(e^{-z})$**:
  `z_mul_Fabc_sub_hookBetaIntegral_isBigO`, `Fabc_isEquivalent`.
- **Stolz-sector asymptotics for $L_t(e^{-z})$ and $B_t^*(e^{-z})$**:
  `z_mul_oddDistinctHookRatio_sub_betaStar_isBigO`, `oddDistinctHookRatio_isEquivalent`,
  `oddDistinctHookGenFun_isEquivalent`.

## Source correspondence

Source file: `main.tex`:
- `\label{laur}` (L515, repaired for odd $t$): `scHookRatio_laurent_even`,
  `scHookRatio_laurent_odd`.
- `\label{Atasymptotics}` (L503–505): `scHookRatio_sub_half_inv_isBigO`,
  `scHookGenFun_isEquivalent`.
- `\label{em}` (L532–536): `sector_euler_maclaurin_cdh`.
- Proposition on $F_{a,b,c}(e^{-z})$ (L540–542, repaired to Stolz sectors $R_\Delta$):
  `z_mul_Fabc_sub_hookBetaIntegral_isBigO`, `Fabc_isEquivalent`.
- `\label{Btasymptotics}` (L507–509, repaired to Stolz sectors $R_\Delta$):
  `z_mul_oddDistinctHookRatio_sub_betaStar_isBigO`, `oddDistinctHookGenFun_isEquivalent`.
- `\label{KH1}` (L605–607): `scHookRatio_isEquivalent` (and `scHookRatio_isEquivalent_rhp`).
- `\label{LH1}` (L627–629): `oddDistinctHookRatio_isEquivalent`.

## Formalization Notes

Two discrepancies in Section 3 of `main.tex` are repaired here
(companion disproofs live in `ErrataGenerating.lean` and `ErrataAnalytic.lean`):
1. In `\label{laur}` (L515), the odd-$t$ Laurent expansion omits the quadratic term
   $-t^2 z^2 / 16$ arising from $e^{-t z} / (1 + e^{-t z})^2 = 1/4 - t^2 z^2 / 16 + t^4 z^4 / 96 +
   O(z^6)$. `scHookRatio_laurent_odd` states and proves the exact expansion with $-t^2 z^2 / 16$.
2. In `\label{Btasymptotics}` (L507–509) and the Proposition for $F_{a,b,c}(e^{-z})$ (L540–542),
   the unrestricted right half-plane $\mathrm{Re}(z) > 0$ fails because of poles accumulating near
   the imaginary axis at $z_k = x_k + i \pi / (2k + b)$. Both asymptotics hold uniformly in every
   Stolz sector $R_\Delta = \{z : \mathrm{Re}(z) > 0 \wedge |\mathrm{Im}(z)| \le \Delta
   \mathrm{Re}(z)\}$ with the quantitative $O(\|z\|)$ remainder needed for Wright's circle method.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2406_18480

/-! ### Section 1: Laurent Expansions and Asymptotics for $K_t(e^{-z})$ and $A_t^*(e^{-z})$ -/

section KAsymptotics

private lemma norm_cexp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖Complex.exp (-z)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)

private lemma cexp_neg_sub_taylor_isBigO (N : ℕ) (hN : 0 < N) :
    (fun u : ℂ ↦ Complex.exp (-u) - ∑ m ∈ Finset.range N, (-u) ^ m / (m.factorial : ℂ))
      =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ N := by
  refine Asymptotics.IsBigO.of_bound ((N.succ : ℝ) * ((N.factorial : ℝ) * (N : ℝ))⁻¹) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with u hu
  have hb := Complex.exp_bound (x := -u)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hN
  rw [norm_neg, mul_comm] at hb
  simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) N)] using hb

private lemma one_sub_cexp_neg_div_lower :
    ∀ᶠ u : ℂ in 𝓝 (0 : ℂ), (1 / 2 : ℝ) * ‖u‖ ≤ ‖1 - Complex.exp (-u)‖ := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
  have hle : ‖u‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hb := Complex.exp_bound (x := -u) (by rw [norm_neg]; linarith) (by decide : 0 < 2)
  rw [show (∑ m ∈ Finset.range 2, (-u) ^ m / (m.factorial : ℂ)) = 1 - u by
      simp [Finset.sum_range_succ]; ring, norm_neg,
    show ((Nat.succ 2 : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⁻¹) = 3 / 4 by
      norm_num [Nat.factorial]] at hb
  have hrem : ‖Complex.exp (-u) - (1 - u)‖ ≤ (1 / 2 : ℝ) * ‖u‖ :=
    hb.trans ((by ring : ‖u‖ ^ 2 * (3 / 4) = (3 / 4 * ‖u‖) * ‖u‖).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)))
  have h := norm_sub_norm_le u (Complex.exp (-u) - (1 - u))
  rw [show u - (Complex.exp (-u) - (1 - u)) = 1 - Complex.exp (-u) by ring] at h; linarith

private lemma one_add_cexp_neg_sq_lower :
    ∀ᶠ u : ℂ in 𝓝 (0 : ℂ), (1 : ℝ) ≤ ‖(1 + Complex.exp (-u)) ^ 2‖ :=
  ((Continuous.continuousAt (f := fun u : ℂ ↦ ‖(1 + Complex.exp (-u)) ^ 2‖)
    (by fun_prop)).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) <
      ‖(1 + Complex.exp (-(0 : ℂ))) ^ 2‖))).mono fun _ h ↦ h.le

private lemma cexp_neg_div_one_sub_laurent :
    (fun u : ℂ ↦ Complex.exp (-u) / (1 - Complex.exp (-u)) -
        (1 / u - 1 / 2 + u / 12 - u ^ 3 / 720 + u ^ 5 / 30240))
      =O[𝓝[{u : ℂ | 0 < u.re}] 0] fun u : ℂ ↦ ‖u‖ ^ 6 := by
  set P : ℂ → ℂ := fun u ↦ 1 - u / 2 + u ^ 2 / 12 - u ^ 4 / 720 + u ^ 6 / 30240
  set T : ℂ → ℂ := fun u ↦ ∑ m ∈ Finset.range 8, (-u) ^ m / (m.factorial : ℂ)
  have hT_exp : ∀ u : ℂ, T u = 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 -
      u ^ 5 / 120 + u ^ 6 / 720 - u ^ 7 / 5040 := fun u ↦ by
    dsimp [T]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; ring
  have hu_sub_P : (fun u : ℂ ↦ (u + P u) * (Complex.exp (-u) - T u))
      =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 8 := by
    simpa using ((Continuous.continuousAt (by dsimp [P]; fun_prop)).isBigO_one ℝ).mul
      (cexp_neg_sub_taylor_isBigO 8 (by decide))
  have hpoly : (fun u : ℂ ↦ u * T u - (1 - T u) * P u) =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 8 := by
    have hid : ∀ u : ℂ, u * T u - (1 - T u) * P u =
        u ^ 8 * (-(1 / 40320 : ℂ) - u * (19 / 1814400) - u ^ 2 * (1 / 1814400) +
          u ^ 4 * (1 / 21772800) - u ^ 5 * (1 / 152409600)) := fun u ↦ by
      rw [hT_exp]; dsimp [P]; ring
    have hpow8 : (fun u : ℂ ↦ u ^ 8) =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 8 :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun u ↦ by simp)
    simpa [hid] using hpow8.mul ((Continuous.continuousAt (by fun_prop)).isBigO_one ℝ)
  obtain ⟨C, hC⟩ := ((hu_sub_P.add hpoly).congr_left fun u ↦ by ring :
    (fun u : ℂ ↦ u * Complex.exp (-u) - (1 - Complex.exp (-u)) * P u)
      =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 8).bound
  refine Asymptotics.IsBigO.of_bound (2 * max C 0) ?_
  filter_upwards [(hC.and one_sub_cexp_neg_div_lower).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u ⟨hCu, hlow⟩ hure
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hure
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hden_ne : 1 - Complex.exp (-u) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlow)
  rw [show Complex.exp (-u) / (1 - Complex.exp (-u)) -
      (1 / u - 1 / 2 + u / 12 - u ^ 3 / 720 + u ^ 5 / 30240) =
      (u * Complex.exp (-u) - (1 - Complex.exp (-u)) * P u) / (u * (1 - Complex.exp (-u))) by
      dsimp [P]; field_simp [hu_ne, hden_ne],
    norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 6)]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 8)] at hCu
  exact (div_le_div₀ (by positivity)
    (hCu.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg u) 8)))
    (by positivity) ((by ring : (1 / 2 : ℝ) * ‖u‖ ^ 2 = ‖u‖ * ((1 / 2 : ℝ) * ‖u‖)).le.trans
      (mul_le_mul_of_nonneg_left hlow hu_pos.le))).trans_eq (by field_simp [hu_pos.ne'])

private lemma cexp_neg_div_one_add_sq_laurent :
    (fun u : ℂ ↦ Complex.exp (-u) / (1 + Complex.exp (-u)) ^ 2 - (1 / 4 - u ^ 2 / 16 + u ^ 4 / 96))
      =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 6 := by
  set Q : ℂ → ℂ := fun u ↦ 1 / 4 - u ^ 2 / 16 + u ^ 4 / 96
  set T : ℂ → ℂ := fun u ↦ ∑ m ∈ Finset.range 6, (-u) ^ m / (m.factorial : ℂ)
  have hT_exp : ∀ u : ℂ, T u = 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 :=
    fun u ↦ by dsimp [T]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]; norm_num [Nat.factorial]; ring
  have hfac : (fun u : ℂ ↦ (1 - (2 + Complex.exp (-u) + T u) * Q u) * (Complex.exp (-u) - T u))
      =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 6 := by
    simpa using ((Continuous.continuousAt (by dsimp [Q, T]; fun_prop)).isBigO_one ℝ).mul
      (cexp_neg_sub_taylor_isBigO 6 (by decide))
  have hpoly : (fun u : ℂ ↦ T u - (1 + T u) ^ 2 * Q u) =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 6 := by
    have hid : ∀ u : ℂ, T u - (1 + T u) ^ 2 * Q u =
        u ^ 6 * (-(17 / 2880 : ℂ) + u * (1 / 192) - u ^ 2 * (41 / 11520) + u ^ 3 * (1 / 576) -
          u ^ 4 * (437 / 691200) + u ^ 5 * (13 / 69120) - u ^ 6 * (59 / 1382400) +
          u ^ 7 * (1 / 138240) - u ^ 8 * (1 / 1382400)) := fun u ↦ by rw [hT_exp]; dsimp [Q]; ring
    have hpow6 : (fun u : ℂ ↦ u ^ 6) =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 6 :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun u ↦ by simp)
    simpa [hid] using hpow6.mul ((Continuous.continuousAt (by fun_prop)).isBigO_one ℝ)
  obtain ⟨C, hC⟩ := ((hfac.add hpoly).congr_left fun u ↦ by ring :
    (fun u : ℂ ↦ Complex.exp (-u) - (1 + Complex.exp (-u)) ^ 2 * Q u)
      =O[𝓝 (0 : ℂ)] fun u : ℂ ↦ ‖u‖ ^ 6).bound
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [hC, one_add_cexp_neg_sq_lower] with u hCu hlow
  have hden_ne : (1 + Complex.exp (-u)) ^ 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show Complex.exp (-u) / (1 + Complex.exp (-u)) ^ 2 - Q u =
      (Complex.exp (-u) - (1 + Complex.exp (-u)) ^ 2 * Q u) / (1 + Complex.exp (-u)) ^ 2 by
      rw [sub_div, mul_div_cancel_left₀ _ hden_ne],
    norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 6)]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 6)] at hCu
  exact (_root_.div_le_self (norm_nonneg _) hlow).trans
    (hCu.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg u) 6)))

private lemma tendsto_const_mul_rhp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℂ ↦ (c : ℂ) * z) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝[{u : ℂ | 0 < u.re}] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc0 : Continuous (fun z : ℂ ↦ (c : ℂ) * z) := continuous_const.mul continuous_id
    simpa using (hc0.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz; simp [hz, hc]

private lemma cexp_neg_nat_mul (n : ℕ) (z : ℂ) :
    Complex.exp (-z) ^ n = Complex.exp (-((n : ℂ) * z)) := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma norm_const_mul_pow_isBigO {s : Set ℂ} {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    (fun z : ℂ ↦ ‖(c : ℂ) * z‖ ^ k) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ ^ k :=
  Asymptotics.IsBigO.of_bound (c ^ k) (Filter.Eventually.of_forall fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)])

/-- Exact Laurent expansion of $K_t(e^{-z}) = A_t^*(e^{-z}) / \xi(e^{-z})$ to $O(\|z\|^6)$ for
even $t \ge 1$ as $z \to 0$ with $\mathrm{Re}(z) > 0$. -/
theorem scHookRatio_laurent_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    (fun z : ℂ ↦ scHookRatio t (Complex.exp (-z)) - (1 / (2 * z) - (t : ℂ) / 2 +
        (t : ℂ) ^ 2 * z / 6 - (t : ℂ) ^ 4 * z ^ 3 / 90 + (t : ℂ) ^ 6 * z ^ 5 / 945))
      =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ 6 := by
  have ht_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  refine (((cexp_neg_div_one_sub_laurent.comp_tendsto (tendsto_const_mul_rhp ht_pos)).const_mul_left
    (t : ℂ)).trans (norm_const_mul_pow_isBigO ht_pos.le 6)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [scHookRatio_eq_even ht heven (norm_cexp_neg_lt_one hz), cexp_neg_nat_mul,
    show ((2 * t : ℕ) : ℂ) = ((2 * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  have ht_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  dsimp only [Function.comp_def]; push_cast; field_simp [ht_ne, hz_ne]; ring

/-- Exact repaired Laurent expansion of $K_t(e^{-z}) = A_t^*(e^{-z}) / \xi(e^{-z})$ to $O(\|z\|^6)$
for odd $t$ as $z \to 0$ with $\mathrm{Re}(z) > 0$, including the $-t^2 z^2 / 16$ term omitted in
the source. -/
theorem scHookRatio_laurent_odd {t : ℕ} (hodd : Odd t) :
    (fun z : ℂ ↦ scHookRatio t (Complex.exp (-z)) - (1 / (2 * z) + (1 / 4 - (t : ℂ) / 2) +
        (t : ℂ) ^ 2 * z / 6 - (t : ℂ) ^ 2 * z ^ 2 / 16 - (t : ℂ) ^ 4 * z ^ 3 / 90 +
        (t : ℂ) ^ 4 * z ^ 4 / 96 + (t : ℂ) ^ 6 * z ^ 5 / 945))
      =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ 6 := by
  have ht : 1 ≤ t := hodd.pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have h2t_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  have h1 := ((cexp_neg_div_one_sub_laurent.comp_tendsto
    (tendsto_const_mul_rhp h2t_pos)).const_mul_left (t : ℂ)).trans
    (norm_const_mul_pow_isBigO h2t_pos.le 6)
  have h2 := (cexp_neg_div_one_add_sq_laurent.comp_tendsto
    ((tendsto_const_mul_rhp ht_pos).mono_right nhdsWithin_le_nhds)).trans
    (norm_const_mul_pow_isBigO ht_pos.le 6)
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hq : ‖Complex.exp (-z)‖ < 1 := norm_cexp_neg_lt_one hz
  set q : ℂ := Complex.exp (-z)
  have hq1_ne : 1 - q ^ (2 * t) ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) (by
    have hlt : ‖q ^ (2 * t)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rwa [← sub_eq_zero.mp h0, norm_one] at hlt)
  have hq2_ne : 1 + q ^ t ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) (by
    have hlt : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rwa [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt)
  have hsplit : scHookRatio t q =
      (t : ℂ) * q ^ (2 * t) / (1 - q ^ (2 * t)) + q ^ t / (1 + q ^ t) ^ 2 := by
    rw [scHookRatio_eq_odd hodd hq, show ((t - 1 : ℕ) : ℂ) = (t : ℂ) - 1 by
      rw [Nat.cast_sub ht, Nat.cast_one]]
    have hsq : q ^ (2 * t) = (q ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
    have hq1'_ne : 1 - (q ^ t) ^ 2 ≠ 0 := hsq ▸ hq1_ne
    rw [hsq]; field_simp [hq1'_ne, hq2_ne]; ring
  rw [hsplit, show q ^ (2 * t) = Complex.exp (-(((2 * (t : ℝ) : ℝ) : ℂ) * z)) by
      dsimp [q]; rw [cexp_neg_nat_mul]; push_cast; rfl,
    show q ^ t = Complex.exp (-(((t : ℝ) : ℂ) * z)) by dsimp [q]; rw [cexp_neg_nat_mul]]
  have ht_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  dsimp only [Function.comp_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hmul_sub :
      (t : ℂ) * (Complex.exp (-(2 * (t : ℂ) * z)) / (1 - Complex.exp (-(2 * (t : ℂ) * z))) -
        (1 / (2 * (t : ℂ) * z) - 1 / 2 + 2 * (t : ℂ) * z / 12 - (2 * (t : ℂ) * z) ^ 3 / 720 +
          (2 * (t : ℂ) * z) ^ 5 / 30240)) =
      (t : ℂ) * Complex.exp (-(2 * (t : ℂ) * z)) / (1 - Complex.exp (-(2 * (t : ℂ) * z))) -
        (1 / (2 * z) - (t : ℂ) / 2 + (t : ℂ) ^ 2 * z / 6 - (t : ℂ) ^ 4 * z ^ 3 / 90 +
          (t : ℂ) ^ 6 * z ^ 5 / 945) := by
    rw [mul_sub, ← mul_div_assoc]; congr 1
    rw [mul_add, mul_sub, mul_add, mul_sub, show (t : ℂ) * (1 / (2 * (t : ℂ) * z)) = 1 / (2 * z)
      by field_simp [ht_ne, hz_ne]]; ring
  rw [hmul_sub]; ring

/-- Quantitative leading-order bound $z K_t(e^{-z}) - 1/2 = O(\|z\|)$ as $z \to 0$ with
$\mathrm{Re}(z) > 0$, for every $t \ge 1$. -/
theorem scHookRatio_sub_half_inv_isBigO {t : ℕ} (ht : 1 ≤ t) :
    (fun z : ℂ ↦ z * scHookRatio t (Complex.exp (-z)) - (1 / 2 : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
  have hpow6 : (fun z : ℂ ↦ ‖z‖ ^ 6) =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun _ : ℂ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 6)] using pow_le_one₀ (norm_nonneg z)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) (n := 6)
  have hbdd : (fun z : ℂ ↦ scHookRatio t (Complex.exp (-z)) - 1 / (2 * z))
      =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun _ : ℂ ↦ (1 : ℝ) := by
    rcases Nat.even_or_odd t with heven | hodd
    · exact (((scHookRatio_laurent_even ht heven).trans hpow6).add
        (((Continuous.continuousAt (f := fun z : ℂ ↦ -(t : ℂ) / 2 + (t : ℂ) ^ 2 * z / 6 -
          (t : ℂ) ^ 4 * z ^ 3 / 90 + (t : ℂ) ^ 6 * z ^ 5 / 945) (by fun_prop)).isBigO_one ℝ).mono
          nhdsWithin_le_nhds)).congr_left fun _ ↦ by ring
    · exact (((scHookRatio_laurent_odd hodd).trans hpow6).add
        (((Continuous.continuousAt (f := fun z : ℂ ↦ (1 / 4 - (t : ℂ) / 2) + (t : ℂ) ^ 2 * z / 6 -
          (t : ℂ) ^ 2 * z ^ 2 / 16 - (t : ℂ) ^ 4 * z ^ 3 / 90 + (t : ℂ) ^ 4 * z ^ 4 / 96 +
          (t : ℂ) ^ 6 * z ^ 5 / 945) (by fun_prop)).isBigO_one ℝ).mono
          nhdsWithin_le_nhds)).congr_left fun _ ↦ by ring
  have hz_id : (fun z : ℂ ↦ z) =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun z : ℂ ↦ ‖z‖ :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ by simp)
  refine (hz_id.mul hbdd).congr' ?_ (Filter.Eventually.of_forall fun z ↦ by simp)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  field_simp [hz_ne]

private lemma isEquivalent_div_of_z_mul_sub_isBigO {s : Set ℂ} (hs : ∀ z ∈ s, z ≠ 0)
    {F : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hO : (fun z : ℂ ↦ z * F z - c) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖) :
    Asymptotics.IsEquivalent (𝓝[s] 0) F (fun z : ℂ ↦ c / z) := by
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun z ↦ z * F z / c, ?_, ?_⟩
  · have hzero : Tendsto (fun z : ℂ ↦ (z * F z - c) / c) (𝓝[s] 0) (𝓝 0) :=
      ((hO.const_mul_left c⁻¹).congr_left fun z ↦ by ring).trans_tendsto
        ((continuous_norm.tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans (by simp))
    exact (by simpa using hzero.add_const (1 : ℂ) :
      Tendsto (fun z : ℂ ↦ (z * F z - c) / c + 1) (𝓝[s] 0) (𝓝 1)).congr
      fun z ↦ by field_simp [hc]; ring
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ne := hs z hz
    change F z = (z * F z / c) * (c / z); field_simp [hz_ne, hc]

/-- Full right-half-plane asymptotic $K_t(e^{-z}) \sim 1 / (2 z)$ as $z \to 0$ with
$\mathrm{Re}(z) > 0$, for every $t \ge 1$. -/
theorem scHookRatio_isEquivalent_rhp {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re}] 0)
      (fun z : ℂ ↦ scHookRatio t (Complex.exp (-z))) (fun z : ℂ ↦ 1 / (2 * z)) :=
  (isEquivalent_div_of_z_mul_sub_isBigO (fun _ hz h0 ↦ by simp [h0] at hz)
    (by norm_num : (1 / 2 : ℂ) ≠ 0) (scHookRatio_sub_half_inv_isBigO ht)).congr_right
    (Filter.Eventually.of_forall fun z ↦ by ring)

/-- Major-arc asymptotic $K_t(e^{-z}) \sim 1 / (2 z)$ as $z \to 0$ in any Stolz sector
$R_\Delta = \{z : \mathrm{Re}(z) > 0 \wedge |\mathrm{Im}(z)| \le \Delta \mathrm{Re}(z)\}$
($\Delta > 0$), for every $t \ge 1$. -/
theorem scHookRatio_isEquivalent {t : ℕ} (ht : 1 ≤ t) {Δ : ℝ} (_hΔ : 0 < Δ) :
    Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z : ℂ ↦ scHookRatio t (Complex.exp (-z))) (fun z : ℂ ↦ 1 / (2 * z)) :=
  (scHookRatio_isEquivalent_rhp ht).mono (nhdsWithin_mono (0 : ℂ) fun _ hz ↦ hz.1)

/-- Generating-function asymptotic $A_t^*(e^{-z}) \sim \frac{1}{2} \frac{\xi(e^{-z})}{z}$ as
$z \to 0$ with $\mathrm{Re}(z) > 0$, for every $t \ge 1$. -/
theorem scHookGenFun_isEquivalent {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re}] 0)
      (fun z : ℂ ↦ scHookGenFun t (Complex.exp (-z)))
      (fun z : ℂ ↦ (1 / 2 : ℂ) * (xi (Complex.exp (-z)) / z)) := by
  refine (((scHookRatio_isEquivalent_rhp ht).mul (Asymptotics.IsEquivalent.refl
    (u := fun z : ℂ ↦ xi (Complex.exp (-z))))).congr_left ?_).congr_right
    (Filter.Eventually.of_forall fun z ↦ by
      change (1 / (2 * z)) * xi (Complex.exp (-z)) = (1 / 2 : ℂ) * (xi (Complex.exp (-z)) / z)
      ring)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change scHookRatio t (Complex.exp (-z)) * xi (Complex.exp (-z)) =
    scHookGenFun t (Complex.exp (-z))
  rw [scHookRatio_def, div_mul_cancel₀ _ (xi_ne_zero (norm_cexp_neg_lt_one hz))]

end KAsymptotics

/-! ### Section 2: Shift-1 Complex Euler–Maclaurin Formula (CDH Form) -/

section ShiftOneEulerMaclaurin

private lemma openSector_add_mem {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    {a b : ℂ} (ha : a ∈ Complex.openSector θ) (hb : b ∈ Complex.openSector θ) :
    a + b ∈ Complex.openSector θ := by
  rcases eq_or_lt_of_le hθ with rfl | hθlt
  · rw [Complex.mem_openSector_pi_div_two_iff] at ha hb ⊢; exact add_pos ha hb
  · set δ : ℝ := Real.pi / 2 - θ
    have hδ0 : 0 < δ := sub_pos.mpr hθlt
    have hδ : δ < Real.pi / 2 := by dsimp [δ]; linarith
    rw [show θ = Real.pi / 2 - δ by dsimp [δ]; ring,
      Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ] at ha hb ⊢
    refine ⟨add_pos ha.1 hb.1, ?_⟩
    calc |(a + b).im| ≤ |a.im| + |b.im| := abs_add_le _ _
      _ < Real.cot δ * a.re + Real.cot δ * b.re := by linarith [ha.2, hb.2]
      _ = Real.cot δ * (a + b).re := by simp [mul_add]

private lemma setIntegral_Ioi_add_left_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {c : ℝ} (hc : 0 ≤ c) (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    (∫ x in Set.Ioi (0 : ℝ), g (x + c)) =
      (∫ x in Set.Ioi (0 : ℝ), g x) - ∫ x in (0 : ℝ)..c, g x := by
  have hint_c : IntegrableOn g (Set.Ioi c) := hg.mono_set (Set.Ioi_subset_Ioi hc)
  have hint_sub : IntegrableOn (fun x : ℝ ↦ g (x + c)) (Set.Ioi (0 : ℝ)) := by
    have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Set.Ioi c = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro hx <;> linarith
    change Integrable (fun x : ℝ ↦ g (x + c)) (volume.restrict (Set.Ioi (0 : ℝ)))
    rw [← hpre]
    exact ((MeasureTheory.measurePreserving_add_right volume c).integrableOn_comp_preimage
      (MeasurableEquiv.addRight c).measurableEmbedding).mpr hint_c
  have hIoi_c : (∫ x in Set.Ioi (0 : ℝ), g (x + c)) = ∫ x in Set.Ioi c, g x :=
    tendsto_nhds_unique
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hint_sub tendsto_id).congr
        fun M ↦ by simp [intervalIntegral.integral_comp_add_right])
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := c) hint_c
        (tendsto_atTop_add_const_right _ c tendsto_id))
  have h0c : IntervalIntegrable g volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mpr (hg.mono_set Set.Ioc_subset_Ioi_self)
  have hlim_tail : Tendsto (fun M : ℝ ↦ (∫ x in (0 : ℝ)..c, g x) + ∫ x in c..M, g x) atTop
      (𝓝 ((∫ x in (0 : ℝ)..c, g x) + ∫ x in Set.Ioi c, g x)) := tendsto_const_nhds.add
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := c) hint_c tendsto_id)
  rw [hIoi_c]
  exact eq_sub_of_add_eq' (tendsto_nhds_unique (hlim_tail.congr' ((eventually_ge_atTop c).mono
    fun M hM ↦ intervalIntegral.integral_add_adjacent_intervals h0c
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).mpr
        (hint_c.mono_set Set.Ioc_subset_Ioi_self))))
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hg tendsto_id))

/-- Craig--Dawsey--Han shift-1 complex Euler--Maclaurin formula on an open sector
`Complex.openSector θ` ($0 < \theta \le \pi / 2$): for $f$ holomorphic on an open neighborhood
$U$ of $B(0, R) \cup \Sigma_\theta$ with quadratic decay of derivatives up to order $N$ on
$\Sigma_\theta$, and for any $z \in \Sigma_\theta$ with $\|z\| < R$,
$\sum_{m = 0}^\infty f((m + 1) z) = z^{-1} \int_0^\infty f(x)\,dx - \sum_{k = 0}^\infty
\frac{f^{(k)}(0) z^k}{(k + 1)!} - \sum_{n = 0}^{N - 1} \frac{B_{n+1}(0) f^{(n)}(z)}{(n + 1)!} z^n
- \frac{(-1)^N z^{N}}{N!} \int_0^\infty f^{(N)}((u + 1) z)\,\tilde{B}_N(u)\,du$. -/
theorem sector_euler_maclaurin_cdh {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    {R : ℝ} {U : Set ℂ} (hU : IsOpen U) (hBR : Metric.ball (0 : ℂ) R ⊆ U)
    (hSU : Complex.openSector θ ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ} (hN : 1 ≤ N)
    (hbound : ∀ k ≤ N, ∃ C : ℝ, ∀ w ∈ Complex.openSector θ,
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) (hzR : ‖z‖ < R) :
    (∑' m : ℕ, f (((m + 1 : ℕ) : ℂ) * z)) =
      (∫ x in Set.Ioi (0 : ℝ), f (x : ℂ)) / z -
        (∑' k : ℕ, iteratedDeriv k f 0 * z ^ k / (((k + 1).factorial : ℕ) : ℂ)) -
        ∑ n ∈ Finset.range N, ((bernoulliFun (n + 1) 0 : ℂ) * iteratedDeriv n f z /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n -
        ((-1 : ℂ) ^ N * z ^ N / ((N.factorial : ℕ) : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ), (Asymptotics.periodicBernoulli N u : ℂ) *
            iteratedDeriv N f (((u + 1 : ℝ) : ℂ) * z) := by
  set M : ℕ := N - 1
  have hN_eq : N = M + 1 := (Nat.sub_add_cancel hN).symm
  have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
  set g : ℂ → ℂ := fun w ↦ f (w + z)
  set V : Set ℂ := (· + z) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have h0V : (0 : ℂ) ∈ V := hSU (by simpa [V] using hz)
  have hSV : Complex.openSector θ ⊆ V := fun w hw ↦ hSU (openSector_add_mem hθ0 hθ hw hz)
  have hg : DifferentiableOn ℂ g V :=
    hf.comp (differentiable_id.add_const z).differentiableOn fun _ hw ↦ hw
  have hiter_g : ∀ (k : ℕ) {w : ℂ}, iteratedDeriv k g w = iteratedDeriv k f (w + z) := fun k w ↦
    congrFun (iteratedDeriv_comp_add_const k f z) w
  have hg_bound : ∀ k ≤ M + 1, ∃ C : ℝ, ∀ w ∈ Complex.openSector θ,
      ‖iteratedDeriv k g w‖ ≤ C / (1 + ‖w‖) ^ 2 := fun k hk ↦ by
    obtain ⟨C, hC⟩ := hbound k (by omega)
    refine ⟨max C 0 * (1 + ‖z‖) ^ 2, fun w hw ↦ ?_⟩
    rw [hiter_g k]
    have htri : 1 + ‖w‖ ≤ (1 + ‖w + z‖) * (1 + ‖z‖) := by
      have := norm_sub_le (w + z) z; rw [add_sub_cancel_right] at this
      nlinarith [norm_nonneg (w + z), norm_nonneg z]
    have hden : (1 + ‖w‖) ^ 2 ≤ (1 + ‖w + z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 2
    have hpos : (1 + ‖z‖) ^ 2 ≠ 0 := by positivity
    calc ‖iteratedDeriv k f (w + z)‖
        ≤ max C 0 / (1 + ‖w + z‖) ^ 2 := (hC _ (openSector_add_mem hθ0 hθ hw hz)).trans
          (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
      _ = (max C 0 * (1 + ‖z‖) ^ 2) / ((1 + ‖w + z‖) ^ 2 * (1 + ‖z‖) ^ 2) := by field_simp [hpos]
      _ ≤ (max C 0 * (1 + ‖z‖) ^ 2) / (1 + ‖w‖) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hem := Asymptotics.tsum_shifted_eq_sector_euler_maclaurin
    hθ0 hV h0V hSV hg hg_bound ⟨zero_lt_one, le_rfl⟩ hz
  have hb0 : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
    simpa using hbound 0 (Nat.zero_le _)
  have hsum_lhs : (∑' m : ℕ, f (((m + 1 : ℕ) : ℂ) * z)) =
      f z + ∑' m : ℕ, g (z * ((m : ℂ) + (1 : ℝ))) := by
    rw [((Asymptotics.summable_shifted_of_openSector_bound hb0 hz 1).congr fun m ↦ by
      congr 1; push_cast; ring).tsum_eq_zero_add]
    exact congrArg₂ (· + ·) (by simp) (tsum_congr fun m ↦ by dsimp [g]; congr 1; push_cast; ring)
  have hrot_f := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 (hf.mono hSU) hb0 hz
  have hint_g_eq : (∫ x in Set.Ioi (0 : ℝ), g (x : ℂ)) / z =
      (∫ x in Set.Ioi (0 : ℝ), f (x : ℂ)) / z - (∫ x in (0 : ℝ)..1, f (z * (x : ℂ))) := by
    have hg0 : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖g w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
      simpa using hg_bound 0 (Nat.zero_le _)
    have hgx_eq : (∫ x in Set.Ioi (0 : ℝ), g (x : ℂ)) =
        z * ∫ u in Set.Ioi (0 : ℝ), f (z * ((u + 1 : ℝ) : ℂ)) := by
      rw [show ∫ x in Set.Ioi (0 : ℝ), g (x : ℂ) = z * ∫ x in Set.Ioi (0 : ℝ), g (z * (x : ℂ)) by
        rw [Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 (hg.mono hSV) hg0 hz,
          ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]]
      exact congrArg (z * ·) (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        dsimp [g]; congr 1; push_cast; ring)
    have hshift' : (∫ u in Set.Ioi (0 : ℝ), f (z * ((u + 1 : ℝ) : ℂ))) =
        (∫ x in Set.Ioi (0 : ℝ), f (z * (x : ℂ))) - ∫ x in (0 : ℝ)..1, f (z * (x : ℂ)) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using setIntegral_Ioi_add_left_eq
        zero_le_one (Complex.integrableOn_Ioi_mul_of_openSector_bound (hf.mono hSU) hb0 hz)
    rw [hgx_eq, hshift', mul_sub, hrot_f, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, sub_div,
      mul_div_cancel_left₀ _ hz0]
  have hseg_eq : (∫ x in (0 : ℝ)..1, f (z * (x : ℂ))) =
      ∑' k : ℕ, iteratedDeriv k f 0 * z ^ k / (((k + 1).factorial : ℕ) : ℂ) := by
    have hdiff_ball : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := hf.mono hBR
    set r : ℝ := (‖z‖ + R) / 2
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
    have hcb : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball (by dsimp [r]; linarith)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (hdiff_ball.continuousOn.mono hcb).norm).bddAbove
    have hpow_summable : Summable fun k : ℕ ↦
        ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 * z ^ k‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr_pos.le)
          ((div_lt_one hr_pos).mpr hzr)).mul_left (max B 0))
      have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr_pos
        ((hdiff_ball.mono (closure_ball_subset_closedBall.trans hcb)).diffContOnCl)
        fun w hw ↦ (hB ⟨w, sphere_subset_closedBall hw, rfl⟩).trans (le_max_left B 0)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_pow]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by positivity))
        (by positivity)).trans_eq (by field_simp [hfac])
    have hhasSum_int : HasSum
        (fun k : ℕ ↦ ∫ x in (0 : ℝ)..1,
          ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 * z ^ k) * ((x : ℝ) : ℂ) ^ k)
        (∫ x in (0 : ℝ)..1, f (z * (x : ℂ))) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ ↦ ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 * z ^ k‖)
        (fun k ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict)
        (fun k ↦ Filter.Eventually.of_forall fun x hx ↦ ?_)
        (Filter.Eventually.of_forall fun _ _ ↦ hpow_summable) intervalIntegrable_const
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      · rw [Set.uIoc_of_le zero_le_one] at hx
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2)
      · rw [Set.uIoc_of_le zero_le_one] at hx
        have hmem : z * (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hx.1.le]
          exact (mul_le_of_le_one_right (norm_nonneg z) hx.2).trans_lt hzR
        exact (Complex.hasSum_taylorSeries_on_ball hdiff_ball hmem).congr_fun fun k ↦ by
          simp only [sub_zero, smul_eq_mul, mul_pow]; ring
    refine (hhasSum_int.congr_fun fun k ↦ ?_).tsum_eq.symm
    rw [intervalIntegral.integral_const_mul, show (fun x : ℝ ↦ ((x : ℝ) : ℂ) ^ k) =
      fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ) by ext x; push_cast; rfl,
      intervalIntegral.integral_ofReal, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_pos k).ne'
    field_simp [hfac, hk1]
  have hfinite_sum :
      ∑ n ∈ Finset.range (M + 1),
          ((bernoulliFun (n + 1) 1 : ℂ) * iteratedDeriv n g 0 /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n =
        ∑ n ∈ Finset.range N, ((bernoulliFun (n + 1) 0 : ℂ) * iteratedDeriv n f z /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n + f z := by
    rw [← hN_eq]
    have hsplit : ∀ n ∈ Finset.range N,
        ((bernoulliFun (n + 1) 1 : ℂ) * iteratedDeriv n g 0 /
          (((n + 1).factorial : ℕ) : ℂ)) * z ^ n =
        ((bernoulliFun (n + 1) 0 : ℂ) * iteratedDeriv n f z /
          (((n + 1).factorial : ℕ) : ℂ)) * z ^ n + if n = 0 then f z else 0 := fun n _ ↦ by
      rw [hiter_g n, zero_add]
      rcases n with _ | n'
      · have h1 : (bernoulliFun 1 1 : ℂ) = 1 / 2 := by rw [bernoulliFun_one]; push_cast; norm_num
        have h0 : (bernoulliFun 1 0 : ℂ) = -(1 / 2) := by rw [bernoulliFun_one]; push_cast; norm_num
        simp only [↓reduceIte, zero_add, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one,
          div_one, iteratedDeriv_zero, h1, h0]; ring
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
        rw [bernoulliFun_endpoints_eq_of_ne_one (by omega)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single 0 (fun _ _ hn0 ↦ by simp [hn0])
      (fun h0 ↦ (h0 (Finset.mem_range.mpr hN)).elim)]; simp
  have hrem_eq :
      ((-1 : ℂ) ^ M * z ^ (M + 1) / (((M + 1).factorial : ℕ) : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ), (Asymptotics.periodicBernoulli (M + 1) (u - 1) : ℂ) *
            iteratedDeriv (M + 1) g (z * (u : ℂ)) =
        -((-1 : ℂ) ^ N * z ^ N / ((N.factorial : ℕ) : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ), (Asymptotics.periodicBernoulli N u : ℂ) *
            iteratedDeriv N f (((u + 1 : ℝ) : ℂ) * z) := by
    have hrem_pull : (∫ u in Set.Ioi (0 : ℝ), (Asymptotics.periodicBernoulli (M + 1) (u - 1) : ℂ) *
          iteratedDeriv (M + 1) g (z * (u : ℂ))) =
        ∫ u in Set.Ioi (0 : ℝ), (Asymptotics.periodicBernoulli (M + 1) u : ℂ) *
          iteratedDeriv (M + 1) f (((u + 1 : ℝ) : ℂ) * z) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [show Asymptotics.periodicBernoulli (M + 1) (u - 1) =
          Asymptotics.periodicBernoulli (M + 1) u by
          simpa using (Asymptotics.periodic_periodicBernoulli (M + 1) (u - 1)).symm,
          hiter_g (M + 1)]
        congr 2; push_cast; ring
    rw [hrem_pull, ← hN_eq, show (-1 : ℂ) ^ M = -(-1 : ℂ) ^ N by rw [hN_eq, pow_succ]; ring]; ring
  rw [hsum_lhs, hem, hint_g_eq, hseg_eq, hfinite_sum, hrem_eq]; ring

end ShiftOneEulerMaclaurin

/-! ### Section 3: Stolz-Sector Asymptotics for $F_{a,b,c}(e^{-z})$ -/

section FabcAsymptotics

private lemma norm_one_sub_cexp_neg_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖1 - Complex.exp (-w)‖ ≤ ‖w‖ := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (-((r : ℂ) * w)))
        (-w * Complex.exp (-((s : ℂ) * w))) s := fun s _ ↦ by
    have h0 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) w s := by
      simpa using Complex.ofRealCLM.hasDerivAt (x := s) |>.mul_const w
    have h1 := h0.neg.cexp
    exact h1.congr_deriv (by change Complex.exp (-((s : ℂ) * w)) * -w = _; ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ -w * Complex.exp (-((s : ℂ) * w))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hdiff : Complex.exp (-(((1 : ℝ) : ℂ) * w)) - Complex.exp (-(((0 : ℝ) : ℂ) * w)) =
      -(1 - Complex.exp (-w)) := by simp
  rw [← norm_neg, ← hdiff, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖) fun s hs ↦ ?_).trans_eq
    (by norm_num)
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [norm_mul, norm_neg, Complex.norm_exp]
  have hre : (-((s : ℂ) * w)).re = -(s * w.re) := by simp
  rw [hre]
  exact mul_le_of_le_one_right (norm_nonneg w)
    (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hw]))

private lemma norm_one_add_cexp_neg_ge_of_stolz {Δ : ℝ} (hΔ : 0 < Δ) {w : ℂ}
    (hw : 0 < w.re ∧ |w.im| ≤ Δ * w.re) :
    1 - Real.exp (-(Real.pi / (2 * Δ))) ≤ ‖1 + Complex.exp (-w)‖ := by
  set c₀ : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ)))
  by_cases him : |w.im| ≤ Real.pi / 2
  · have hcos : 0 ≤ Real.cos (-w.im) := by
      rw [Real.cos_neg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp him], (abs_le.mp him).2⟩
    have hre_exp : 0 ≤ (Complex.exp (-w)).re := by
      rw [Complex.exp_re, Complex.neg_re, Complex.neg_im]
      exact mul_nonneg (Real.exp_pos _).le hcos
    have h1 : (1 : ℝ) ≤ ‖1 + Complex.exp (-w)‖ := by
      calc (1 : ℝ) ≤ 1 + (Complex.exp (-w)).re := by linarith
        _ = (1 + Complex.exp (-w)).re := by simp
        _ ≤ |(1 + Complex.exp (-w)).re| := le_abs_self _
        _ ≤ ‖1 + Complex.exp (-w)‖ := Complex.abs_re_le_norm _
    exact (show c₀ ≤ 1 by dsimp [c₀]; linarith [Real.exp_pos (-(Real.pi / (2 * Δ)))]).trans h1
  · push Not at him
    have hre_ge : Real.pi / (2 * Δ) ≤ w.re := by
      rw [div_le_iff₀ (by positivity)]; linarith [hw.2]
    have hexp_le : ‖Complex.exp (-w)‖ ≤ Real.exp (-(Real.pi / (2 * Δ))) := by
      rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
    have htri := norm_sub_norm_le (1 : ℂ) (-Complex.exp (-w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    dsimp [c₀]; linarith

private lemma one_add_cexp_neg_ne_zero_of_stolz {Δ : ℝ} (hΔ : 0 < Δ) {w : ℂ}
    (hw : 0 < w.re ∧ |w.im| ≤ Δ * w.re) : 1 + Complex.exp (-w) ≠ 0 := by
  have hc₀ : 0 < 1 - Real.exp (-(Real.pi / (2 * Δ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  exact norm_pos_iff.mp (lt_of_lt_of_le hc₀ (norm_one_add_cexp_neg_ge_of_stolz hΔ hw))

private lemma stolz_mul_pos_real {Δ r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 0 < z.re ∧ |z.im| ≤ Δ * z.re) :
    0 < ((r : ℂ) * z).re ∧ |((r : ℂ) * z).im| ≤ Δ * ((r : ℂ) * z).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero]
  refine ⟨mul_pos hr hz.1, ?_⟩
  rw [abs_mul, abs_of_pos hr]; nlinarith [hz.2]

private lemma stolz_add {Δ : ℝ} {u v : ℂ} (hu : 0 < u.re ∧ |u.im| ≤ Δ * u.re)
    (hv : 0 < v.re ∧ |v.im| ≤ Δ * v.re) :
    0 < (u + v).re ∧ |(u + v).im| ≤ Δ * (u + v).re := by
  refine ⟨add_pos hu.1 hv.1, ?_⟩
  have hsum_le : |u.im| + |v.im| ≤ Δ * u.re + Δ * v.re := by linarith [hu.2, hv.2]
  calc |(u + v).im| = |u.im + v.im| := rfl
    _ ≤ |u.im| + |v.im| := abs_add_le _ _
    _ ≤ Δ * u.re + Δ * v.re := hsum_le
    _ = Δ * (u + v).re := by simp [mul_add]

private lemma stolz_two_mul_pos_add_nat_mul {Δ : ℝ} {x : ℝ} (hx : 0 ≤ x)
    {j b : ℕ} (hb : 1 ≤ b) {z : ℂ} (hz : 0 < z.re ∧ |z.im| ≤ Δ * z.re) (hΔ : 0 ≤ Δ) :
    0 < (2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z).re ∧
      |(2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z).im| ≤
        Δ * (2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z).re := by
  have hjt := stolz_mul_pos_real (by positivity : (0 : ℝ) < ((2 * j + b : ℕ) : ℝ)) hz
  have hjt' : 0 < (((2 * j + b : ℕ) : ℂ) * z).re ∧
      |(((2 * j + b : ℕ) : ℂ) * z).im| ≤ Δ * (((2 * j + b : ℕ) : ℂ) * z).re := by
    simpa only [Complex.ofReal_natCast] using hjt
  have hre : (2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z).re =
      2 * x + (((2 * j + b : ℕ) : ℂ) * z).re := by simp
  have him : (2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z).im =
      (((2 * j + b : ℕ) : ℂ) * z).im := by simp
  refine ⟨by rw [hre]; linarith [hx, hjt'.1], ?_⟩
  rw [him, hre]; nlinarith [hjt'.2, hx, hΔ]

private noncomputable def fabcKernel (a b c : ℕ) (t w : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * w) /
    ∏ j ∈ Finset.range c, (1 + Complex.exp (-2 * w - ((2 * j + b : ℕ) : ℂ) * t))

private lemma fabcKernel_zero_left (a b c : ℕ) (x : ℝ) :
    fabcKernel a b c 0 (x : ℂ) =
      ((Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c : ℝ) : ℂ) := by
  dsimp [fabcKernel]; simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_range]
  push_cast; simp

private lemma fabcKernel_at_m (a b c m : ℕ) (z : ℂ) :
    fabcKernel a b c z ((m : ℂ) * z) =
      (Complex.exp (-z)) ^ (a * m) /
        TauCeti.qPochhammer (-((Complex.exp (-z)) ^ (2 * m + b))) ((Complex.exp (-z)) ^ 2) c := by
  dsimp [fabcKernel]
  rw [TauCeti.qPochhammer_def, ← Complex.exp_nat_mul]
  congr 1
  · congr 1; push_cast; ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [neg_mul, sub_neg_eq_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring_nf

private lemma norm_inv_one_add_cexp_neg_le {Δ : ℝ} (hΔ : 0 < Δ) {w : ℂ}
    (hw : 0 < w.re ∧ |w.im| ≤ Δ * w.re) :
    ‖(1 + Complex.exp (-w))⁻¹‖ ≤ (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ := by
  have hc₀ : 0 < 1 - Real.exp (-(Real.pi / (2 * Δ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  rw [norm_inv]
  exact inv_anti₀ hc₀ (norm_one_add_cexp_neg_ge_of_stolz hΔ hw)

private lemma norm_fabcKernel_le {Δ : ℝ} (hΔ : 0 < Δ) (a b c : ℕ) (hb : 1 ≤ b) {t w : ℂ}
    (ht : 0 < t.re ∧ |t.im| ≤ Δ * t.re) (hw : 0 < w.re ∧ |w.im| ≤ Δ * w.re) :
    ‖fabcKernel a b c t w‖ ≤
      (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ ^ c * Real.exp (-(a : ℝ) * w.re) := by
  dsimp [fabcKernel]
  rw [norm_div, norm_prod, div_eq_mul_inv, Complex.norm_exp,
    show (-(a : ℂ) * w).re = -(a : ℝ) * w.re by simp, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← Finset.prod_inv_distrib]
  calc ∏ j ∈ Finset.range c, ‖1 + Complex.exp (-2 * w - ((2 * j + b : ℕ) : ℂ) * t)‖⁻¹
      ≤ ∏ _j ∈ Finset.range c, (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
        have h2w : 0 < (2 * w).re ∧ |(2 * w).im| ≤ Δ * (2 * w).re := by
          simpa [Complex.ofReal_ofNat] using stolz_mul_pos_real two_pos hw
        have hjt : 0 < (((2 * j + b : ℕ) : ℂ) * t).re ∧
            |(((2 * j + b : ℕ) : ℂ) * t).im| ≤ Δ * (((2 * j + b : ℕ) : ℂ) * t).re := by
          simpa only [Complex.ofReal_natCast] using
            stolz_mul_pos_real (by positivity : (0 : ℝ) < ((2 * j + b : ℕ) : ℝ)) ht
        rw [show -2 * w - ((2 * j + b : ℕ) : ℂ) * t = -(2 * w + ((2 * j + b : ℕ) : ℂ) * t)
          by ring, ← norm_inv]
        exact norm_inv_one_add_cexp_neg_le hΔ (stolz_add h2w hjt)
    _ = (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ ^ c := by simp

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M)
    {ε : ℝ} (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * M ^ (s.card - 1) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) by ring]
    have hfa_ge : ‖f a - g a‖ ≤ ε := hfg a (Finset.mem_insert_self a s)
    have hprod_f : ‖∏ i ∈ s, f i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).trans_eq (by simp)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    rcases Nat.eq_zero_or_pos s.card with hs0 | hs_pos
    · have hs_empty := Finset.card_eq_zero.mp hs0; subst hs_empty; simpa using hfa_ge
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
      have hexp : M ^ s.card = M * M ^ (s.card - 1) := by rw [hm, pow_succ]; simp; ring
      have h1 : ‖(f a - g a) * ∏ i ∈ s, f i‖ ≤ ε * M ^ s.card := by
        rw [norm_mul]
        exact mul_le_mul hfa_ge hprod_f (norm_nonneg _) ((norm_nonneg _).trans hfa_ge)
      have h2 : ‖g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ ≤
          M * ((s.card : ℝ) * M ^ (s.card - 1) * ε) := by
        rw [norm_mul]; exact mul_le_mul (hg a (Finset.mem_insert_self a s)) ih' (norm_nonneg _) hM
      calc ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖
          ≤ ε * M ^ s.card + M * ((s.card : ℝ) * M ^ (s.card - 1) * ε) :=
            (norm_add_le _ _).trans (by linarith)
        _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1 - 1) * ε := by
            rw [show s.card + 1 - 1 = s.card by omega, hexp]; push_cast; ring

private lemma norm_inv_one_add_cexp_neg_sub_le {Δ : ℝ} (hΔ : 0 < Δ) {u v : ℂ}
    (hu : 0 < u.re ∧ |u.im| ≤ Δ * u.re) (hv : 0 < v.re ∧ |v.im| ≤ Δ * v.re)
    (hre : u.re ≤ v.re) :
    ‖(1 + Complex.exp (-v))⁻¹ - (1 + Complex.exp (-u))⁻¹‖ ≤
      (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ ^ 2 * ‖v - u‖ := by
  set c₀ : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ)))
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hne_u := one_add_cexp_neg_ne_zero_of_stolz hΔ hu
  have hne_v := one_add_cexp_neg_ne_zero_of_stolz hΔ hv
  rw [show (1 + Complex.exp (-v))⁻¹ - (1 + Complex.exp (-u))⁻¹ =
      (1 + Complex.exp (-v))⁻¹ * (1 + Complex.exp (-u))⁻¹ *
        (Complex.exp (-u) * (1 - Complex.exp (-(v - u)))) by
      field_simp [hne_u, hne_v]; rw [show -v = -u + -(v - u) by ring, Complex.exp_add]; ring,
    norm_mul, norm_mul, norm_mul]
  have h12 : ‖(1 + Complex.exp (-v))⁻¹‖ * ‖(1 + Complex.exp (-u))⁻¹‖ ≤ c₀⁻¹ ^ 2 := by
    rw [pow_two]; exact mul_le_mul (norm_inv_one_add_cexp_neg_le hΔ hv)
      (norm_inv_one_add_cexp_neg_le hΔ hu) (norm_nonneg _) (by positivity)
  have hexp_u : ‖Complex.exp (-u)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_one_iff.mpr (by linarith [hu.1])
  have h34 := mul_le_mul hexp_u (norm_one_sub_cexp_neg_le (w := v - u) (by simp; linarith))
    (norm_nonneg _) zero_le_one
  simpa only [one_mul] using mul_le_mul h12 h34 (by positivity) (by positivity)

private lemma norm_fabcKernel_sub_zero_le {Δ : ℝ} (hΔ : 0 < Δ) (a b c : ℕ) (hb : 1 ≤ b)
    {z : ℂ} (hz : 0 < z.re ∧ |z.im| ≤ Δ * z.re) {x : ℝ} (hx : 0 < x) :
    ‖fabcKernel a b c z (x : ℂ) - fabcKernel a b c 0 (x : ℂ)‖ ≤
      ((c : ℝ) * (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ ^ (c + 1) * ((2 * c + b : ℕ) : ℝ)) *
        ‖z‖ * Real.exp (-(a : ℝ) * x) := by
  cases c with
  | zero => simp [fabcKernel]
  | succ c' =>
    set c₀ : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ)))
    have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    set f : ℕ → ℂ := fun j ↦ (1 + Complex.exp (-2 * (x : ℂ) - ((2 * j + b : ℕ) : ℂ) * z))⁻¹
    set g : ℕ → ℂ := fun _ ↦ (1 + Complex.exp (-2 * (x : ℂ)))⁻¹
    rw [show fabcKernel a b (c' + 1) z (x : ℂ) - fabcKernel a b (c' + 1) 0 (x : ℂ) =
        Complex.exp (-(a : ℂ) * (x : ℂ)) *
          (∏ j ∈ Finset.range (c' + 1), f j - ∏ j ∈ Finset.range (c' + 1), g j) by
      dsimp [fabcKernel, f, g]
      simp only [mul_zero, sub_zero, div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_sub],
      norm_mul, Complex.norm_exp, show (-(a : ℂ) * (x : ℂ)).re = -(a : ℝ) * x by simp]
    have h2x : 0 < (2 * (x : ℂ)).re ∧ |(2 * (x : ℂ)).im| ≤ Δ * (2 * (x : ℂ)).re := by
      simp [hx, hΔ.le]
    have hf_le : ∀ j ∈ Finset.range (c' + 1), ‖f j‖ ≤ c₀⁻¹ := fun j _ ↦ by
      dsimp [f]; rw [show -2 * (x : ℂ) - ((2 * j + b : ℕ) : ℂ) * z =
        -(2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z) by ring]
      exact norm_inv_one_add_cexp_neg_le hΔ (stolz_two_mul_pos_add_nat_mul hx.le hb hz hΔ.le)
    have hg_le : ∀ j ∈ Finset.range (c' + 1), ‖g j‖ ≤ c₀⁻¹ := fun _ _ ↦ by
      dsimp [g]; rw [show -2 * (x : ℂ) = -(2 * (x : ℂ)) by ring]
      exact norm_inv_one_add_cexp_neg_le hΔ h2x
    have hfg_le : ∀ j ∈ Finset.range (c' + 1),
        ‖f j - g j‖ ≤ c₀⁻¹ ^ 2 * ((2 * (c' + 1) + b : ℕ) : ℝ) * ‖z‖ := fun j hj ↦ by
      have hjc := Finset.mem_range.mp hj
      dsimp [f, g]
      rw [show -2 * (x : ℂ) - ((2 * j + b : ℕ) : ℂ) * z =
          -(2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z) by ring,
        show -2 * (x : ℂ) = -(2 * (x : ℂ)) by ring]
      have hsub := norm_inv_one_add_cexp_neg_sub_le hΔ h2x
        (stolz_two_mul_pos_add_nat_mul hx.le (j := j) hb hz hΔ.le) (by simp; nlinarith [hz.1])
      rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at hsub
      have hj_le : ((2 * j + b : ℕ) : ℝ) ≤ ((2 * (c' + 1) + b : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      exact (hsub.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hj_le (norm_nonneg z)) (by positivity))).trans_eq (by ring)
    have hbd := norm_prod_sub_prod_le (Finset.range (c' + 1)) f g (by positivity) hf_le hg_le hfg_le
    rw [Finset.card_range, Nat.add_sub_cancel] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq
      (by rw [show c' + 1 + 1 = c' + 2 by omega, pow_add]; ring)

private lemma one_sub_cexp_neg_real_ge_half {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos hx0]; linarith) (by decide : 0 < 2)
  have hsum2 : (∑ m ∈ Finset.range 2, (-x) ^ m / (m.factorial : ℝ)) = 1 - x := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum2, abs_neg, abs_of_pos hx0] at h
  have hcoeff : ((Nat.succ 2 : ℝ) / (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hcoeff] at h
  have hle : Real.exp (-x) - (1 - x) ≤ x ^ 2 * (3 / 4) := (le_abs_self _).trans h
  nlinarith

private lemma stolz_ray_factor {Δ u : ℝ} (hu : 0 ≤ u) (j b : ℕ) (hb : 1 ≤ b)
    {z : ℂ} (hz : 0 < z.re ∧ |z.im| ≤ Δ * z.re) :
    0 < (2 * ((u : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).re ∧
      |(2 * ((u : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).im| ≤
        Δ * (2 * ((u : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).re := by
  simpa only [show (((2 * u + ((2 * j + b : ℕ) : ℝ) : ℝ) : ℂ) * z) =
    2 * ((u : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z by push_cast; ring] using
    stolz_mul_pos_real (by positivity : 0 < 2 * u + ((2 * j + b : ℕ) : ℝ)) hz

private lemma continuousOn_fabcKernel_ray {Δ : ℝ} (hΔ : 0 < Δ) (a b c : ℕ) (hb : 1 ≤ b)
    {z : ℂ} (hz : 0 < z.re ∧ |z.im| ≤ Δ * z.re) :
    ContinuousOn (fun u : ℝ ↦ fabcKernel a b c z ((u : ℂ) * z)) (Set.Ici (0 : ℝ)) :=
  ContinuousOn.div
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).continuousOn)
    (continuousOn_finsetProd _ fun j _ ↦
      (continuous_const.add (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const))).continuousOn) fun u hu ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [show -2 * ((u : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z =
        -(2 * ((u : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) by ring]
      exact one_add_cexp_neg_ne_zero_of_stolz hΔ (stolz_ray_factor (Set.mem_Ici.mp hu) j b hb hz)

private lemma norm_fabcKernel_step_le {Δ : ℝ} (hΔ : 0 < Δ) (a b c : ℕ) (hb : 1 ≤ b)
    {z : ℂ} (hz : 0 < z.re ∧ |z.im| ≤ Δ * z.re) {m : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    ‖fabcKernel a b c z ((m : ℂ) * z) - fabcKernel a b c z ((s : ℂ) * z)‖ ≤
      ((a : ℝ) * (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ ^ c +
        2 * (c : ℝ) * (1 - Real.exp (-(Real.pi / (2 * Δ))))⁻¹ ^ (c + 1)) *
        ‖z‖ * Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) := by
  set c₀ : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ)))
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hs_nn : 0 ≤ s := le_trans (Nat.cast_nonneg m) hs.1
  set f : ℕ → ℂ := fun j ↦ (1 + Complex.exp (-2 * ((m : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z))⁻¹
  set g : ℕ → ℂ := fun j ↦ (1 + Complex.exp (-2 * ((s : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z))⁻¹
  have hid : fabcKernel a b c z ((m : ℂ) * z) - fabcKernel a b c z ((s : ℂ) * z) =
      (Complex.exp (-(a : ℂ) * ((m : ℂ) * z)) - Complex.exp (-(a : ℂ) * ((s : ℂ) * z))) *
        ∏ j ∈ Finset.range c, f j +
      Complex.exp (-(a : ℂ) * ((s : ℂ) * z)) *
        (∏ j ∈ Finset.range c, f j - ∏ j ∈ Finset.range c, g j) := by
    dsimp [fabcKernel, f, g]; simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib]; ring
  have hm_re : (-(a : ℂ) * ((m : ℂ) * z)).re = -((a : ℝ) * z.re) * (m : ℝ) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.natCast_im,
      Complex.neg_im, sub_zero, zero_mul, neg_zero]; ring
  have hs_re : (-(a : ℂ) * ((s : ℂ) * z)).re = -((a : ℝ) * z.re) * s := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, Complex.neg_im, sub_zero, zero_mul, neg_zero]; ring
  have hexp_s_le : Real.exp (-((a : ℝ) * z.re) * s) ≤ Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) :=
    Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hz.1.le (Nat.cast_nonneg a)); linarith)
  have hexp_diff : ‖Complex.exp (-(a : ℂ) * ((m : ℂ) * z)) -
      Complex.exp (-(a : ℂ) * ((s : ℂ) * z))‖ ≤
      (a : ℝ) * ‖z‖ * Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) := by
    have hfac : Complex.exp (-(a : ℂ) * ((m : ℂ) * z)) -
        Complex.exp (-(a : ℂ) * ((s : ℂ) * z)) = Complex.exp (-(a : ℂ) * ((m : ℂ) * z)) *
          (1 - Complex.exp (-((((a : ℕ) : ℝ) * (s - (m : ℝ)) : ℝ) : ℂ) * z)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp, hm_re]
    have hre_w : 0 ≤ (((((a : ℕ) : ℝ) * (s - (m : ℝ)) : ℝ) : ℂ) * z).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hs.1)) hz.1.le
    have hw_le : ‖((((a : ℕ) : ℝ) * (s - (m : ℝ)) : ℝ) : ℂ) * z‖ ≤ (a : ℝ) * ‖z‖ := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hs.1))]
      have hsm : (a : ℝ) * (s - (m : ℝ)) ≤ (a : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (Nat.cast_nonneg a)
      exact (mul_le_mul_of_nonneg_right hsm (norm_nonneg z)).trans_eq (by ring)
    have hdiff' : ‖1 - Complex.exp (-((((a : ℕ) : ℝ) * (s - (m : ℝ)) : ℝ) : ℂ) * z)‖ ≤
        (a : ℝ) * ‖z‖ := by simpa only [neg_mul] using (norm_one_sub_cexp_neg_le hre_w).trans hw_le
    exact (mul_le_mul_of_nonneg_left hdiff' (Real.exp_pos _).le).trans_eq (by ring)
  have hf_le : ∀ j ∈ Finset.range c, ‖f j‖ ≤ c₀⁻¹ := fun j _ ↦ by
    dsimp [f]; rw [show -2 * ((m : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z =
      -(2 * (((m : ℝ) : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) by push_cast; ring]
    exact norm_inv_one_add_cexp_neg_le hΔ (stolz_ray_factor (Nat.cast_nonneg m) j b hb hz)
  have hg_le : ∀ j ∈ Finset.range c, ‖g j‖ ≤ c₀⁻¹ := fun j _ ↦ by
    dsimp [g]; rw [show -2 * ((s : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z =
      -(2 * ((s : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) by ring]
    exact norm_inv_one_add_cexp_neg_le hΔ (stolz_ray_factor hs_nn j b hb hz)
  have hprod_f : ‖∏ j ∈ Finset.range c, f j‖ ≤ c₀⁻¹ ^ c := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hf_le).trans_eq (by simp)
  have hprod_diff : ‖∏ j ∈ Finset.range c, f j - ∏ j ∈ Finset.range c, g j‖ ≤
      2 * (c : ℝ) * c₀⁻¹ ^ (c + 1) * ‖z‖ := by
    cases c with
    | zero => simp
    | succ c' =>
      have hfg_le : ∀ j ∈ Finset.range (c' + 1), ‖f j - g j‖ ≤ 2 * c₀⁻¹ ^ 2 * ‖z‖ := fun j _ ↦ by
        dsimp [f, g]
        have hu_arg : 0 < (2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).re ∧
            |(2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).im| ≤
              Δ * (2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).re := by
          simpa using stolz_ray_factor (Nat.cast_nonneg m) j b hb hz
        have hv_arg := stolz_ray_factor hs_nn j b hb hz
        have hre_uv : (2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).re ≤
            (2 * ((s : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z).re := by simp; nlinarith [hs.1, hz.1]
        rw [show -2 * ((m : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z =
            -(2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) by ring,
          show -2 * ((s : ℂ) * z) - ((2 * j + b : ℕ) : ℂ) * z =
            -(2 * ((s : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) by ring, norm_sub_rev]
        have hsub := norm_inv_one_add_cexp_neg_sub_le hΔ hu_arg hv_arg hre_uv
        have hdif_norm : ‖(2 * ((s : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) -
            (2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z)‖ ≤ 2 * ‖z‖ := by
          rw [show (2 * ((s : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) -
              (2 * ((m : ℂ) * z) + ((2 * j + b : ℕ) : ℂ) * z) =
              ((2 * (s - (m : ℝ)) : ℝ) : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
          exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (norm_nonneg z)
        exact (hsub.trans (mul_le_mul_of_nonneg_left hdif_norm (by positivity))).trans_eq (by ring)
      have hb1 := norm_prod_sub_prod_le (Finset.range (c' + 1)) f g (by positivity) hf_le hg_le
        hfg_le
      rw [Finset.card_range, Nat.add_sub_cancel] at hb1
      exact hb1.trans_eq (by rw [show c' + 1 + 1 = c' + 2 by omega, pow_add]; ring)
  have h1 : ‖(Complex.exp (-(a : ℂ) * ((m : ℂ) * z)) - Complex.exp (-(a : ℂ) * ((s : ℂ) * z))) *
      ∏ j ∈ Finset.range c, f j‖ ≤
      (a : ℝ) * ‖z‖ * Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) * c₀⁻¹ ^ c := by
    rw [norm_mul]; exact mul_le_mul hexp_diff hprod_f (norm_nonneg _) (by positivity)
  have h2 : ‖Complex.exp (-(a : ℂ) * ((s : ℂ) * z)) *
      (∏ j ∈ Finset.range c, f j - ∏ j ∈ Finset.range c, g j)‖ ≤
      Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) * (2 * (c : ℝ) * c₀⁻¹ ^ (c + 1) * ‖z‖) := by
    rw [norm_mul, Complex.norm_exp, hs_re]
    exact mul_le_mul hexp_s_le hprod_diff (norm_nonneg _) (Real.exp_pos _).le
  rw [hid]
  calc ‖_ + _‖
      ≤ (a : ℝ) * ‖z‖ * Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) * c₀⁻¹ ^ c +
          Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) * (2 * (c : ℝ) * c₀⁻¹ ^ (c + 1) * ‖z‖) :=
        (norm_add_le _ _).trans (by linarith)
    _ = ((a : ℝ) * c₀⁻¹ ^ c + 2 * (c : ℝ) * c₀⁻¹ ^ (c + 1)) * ‖z‖ *
          Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) := by ring

private lemma fabc_riemann_sum_sub_integral_isBigO {Δ : ℝ} (hΔ : 0 < Δ)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (fun z : ℂ ↦
      z * Fabc a b c (Complex.exp (-z)) -
        z * ∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
  set c₀ : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ)))
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  set K : ℝ := (a : ℝ) * c₀⁻¹ ^ c + 2 * (c : ℝ) * c₀⁻¹ ^ (c + 1)
  set C : ℝ := (1 + Δ ^ 2) * K * (2 / (a : ℝ)) + 2 * c₀⁻¹ ^ c
  refine Asymptotics.IsBigO.of_bound C ?_
  have hax_small : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0,
      (a : ℝ) * z.re ≤ 1 / 2 :=
    ((((continuous_const.mul Complex.continuous_re).tendsto (0 : ℂ)).eventually
      (gt_mem_nhds (by simp : (a : ℝ) * (0 : ℂ).re < 1 / 2))).mono fun _ hz ↦ hz.le).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hax_small] with z hz hax
  have hz_pos : 0 < z.re := hz.1
  have hz_norm_le : ‖z‖ ^ 2 ≤ (1 + Δ ^ 2) * z.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have him2 : z.im ^ 2 ≤ (Δ * z.re) ^ 2 := sq_le_sq.mpr
      (hz.2.trans_eq (abs_of_nonneg (mul_nonneg hΔ.le hz_pos.le)).symm)
    nlinarith
  have hsum_F := summable_Fabc_term ha hb c (norm_cexp_neg_lt_one hz_pos)
  have heq_F : Fabc a b c (Complex.exp (-z)) =
      ∑' m : ℕ, fabcKernel a b c z ((m : ℂ) * z) := by
    rw [Fabc_def]; exact tsum_congr fun m ↦ (fabcKernel_at_m a b c m z).symm
  have hsum_K : Summable fun m : ℕ ↦ fabcKernel a b c z ((m : ℂ) * z) :=
    hsum_F.congr fun m ↦ (fabcKernel_at_m a b c m z).symm
  have hcont_k := continuousOn_fabcKernel_ray hΔ a b c hb hz
  have hbd_u : ∀ {u : ℝ}, 0 < u →
      ‖fabcKernel a b c z ((u : ℂ) * z)‖ ≤ c₀⁻¹ ^ c * Real.exp (-((a : ℝ) * z.re) * u) :=
    fun {u} hu ↦ by
      have hre : ((u : ℂ) * z).re = z.re * u := by simp [mul_comm]
      have hb_le := norm_fabcKernel_le hΔ a b c hb hz (stolz_mul_pos_real hu hz)
      rw [hre] at hb_le; exact hb_le.trans_eq (by dsimp [c₀]; ring_nf)
  have hint_Ioi : IntegrableOn (fun u : ℝ ↦ fabcKernel a b c z ((u : ℂ) * z))
      (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < (a : ℝ) * z.re))
      0).const_mul (c₀⁻¹ ^ c)).mono'
      ((hcont_k.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu; exact hbd_u hu
  have hunit_diff : ∀ m : ℕ,
      ‖fabcKernel a b c z ((m : ℂ) * z) -
          ∫ u in (m : ℝ)..((m : ℝ) + 1), fabcKernel a b c z ((u : ℂ) * z)‖ ≤
        K * ‖z‖ * Real.exp (-((a : ℝ) * z.re) * (m : ℝ)) := fun m ↦ by
    have hint_m : IntervalIntegrable (fun u : ℝ ↦ fabcKernel a b c z ((u : ℂ) * z)) volume
        (m : ℝ) ((m : ℝ) + 1) :=
      (hcont_k.mono (fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu
        exact Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg m) hu.1))).intervalIntegrable
    rw [show fabcKernel a b c z ((m : ℂ) * z) =
        ∫ _u in (m : ℝ)..((m : ℝ) + 1), fabcKernel a b c z ((m : ℂ) * z) by
        simp [intervalIntegral.integral_const],
      ← intervalIntegral.integral_sub intervalIntegrable_const hint_m]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        K * ‖z‖ * Real.exp (-((a : ℝ) * z.re) * (m : ℝ))) fun u hu ↦ ?_).trans_eq (by norm_num)
    rw [Set.uIoc_of_le (by linarith)] at hu
    exact norm_fabcKernel_step_le hΔ a b c hb hz ⟨hu.1.le, hu.2⟩
  have hsum_int : HasSum (fun m : ℕ ↦ ∫ u in (m : ℝ)..((m : ℝ) + 1),
      fabcKernel a b c z ((u : ℂ) * z))
      (∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z)) := by
    have htend_N : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        ∫ u in (m : ℝ)..((m : ℝ) + 1), fabcKernel a b c z ((u : ℂ) * z))
        atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z))) := by
      refine (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hint_Ioi
        tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
      simpa using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun m : ℕ ↦ (m : ℝ)) (n := N)
        (f := fun u ↦ fabcKernel a b c z ((u : ℂ) * z)) (μ := volume) fun m _ ↦
          (hcont_k.mono fun u hu ↦ by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
              at hu
            exact Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg m) hu.1)).intervalIntegrable).symm
    have hnorm_sum : Summable fun m : ℕ ↦
        ‖∫ u in (m : ℝ)..((m : ℝ) + 1), fabcKernel a b c z ((u : ℂ) * z)‖ := by
      have hexp_lt : Real.exp (-((a : ℝ) * z.re)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left (c₀⁻¹ ^ c))
      rw [← Real.exp_nat_mul, mul_comm (m : ℝ)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        c₀⁻¹ ^ c * Real.exp (-((a : ℝ) * z.re) * (m : ℝ))) fun u hu ↦ ?_).trans_eq (by norm_num)
      rw [Set.uIoc_of_le (by linarith)] at hu
      exact (hbd_u (lt_of_le_of_lt (Nat.cast_nonneg m) hu.1)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hu.1.le (neg_nonpos.mpr (by positivity)))) (by positivity))
    exact hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum |>.mpr htend_N
  have hdiff_sum := hsum_K.hasSum.sub hsum_int
  have hdiff_bound : ‖Fabc a b c (Complex.exp (-z)) -
      ∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z)‖ ≤
      K * ‖z‖ * (1 - Real.exp (-((a : ℝ) * z.re)))⁻¹ := by
    rw [heq_F, ← hdiff_sum.tsum_eq]
    have hnorm_le := hdiff_sum.summable.norm
    have hexp_lt : Real.exp (-((a : ℝ) * z.re)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hg0 : Summable fun m : ℕ ↦ K * ‖z‖ * Real.exp (-((a : ℝ) * z.re)) ^ m :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left _
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hnorm_le).trans (Summable.tsum_le_tsum (fun m ↦ by
      rw [← Real.exp_nat_mul, mul_comm (m : ℝ)]; exact hunit_diff m) hnorm_le hg0)
  have hinv_le : (1 - Real.exp (-((a : ℝ) * z.re)))⁻¹ ≤ (((a : ℝ) * z.re) / 2)⁻¹ :=
    inv_anti₀ (by positivity) (one_sub_cexp_neg_real_ge_half (by positivity) hax)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (norm_nonneg z)]
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hdiv : ‖z‖ ^ 2 / z.re ≤ (1 + Δ ^ 2) * z.re := by rw [div_le_iff₀ hz_pos]; linarith
  have hre_le : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  calc ‖z‖ * ‖Fabc a b c (Complex.exp (-z)) -
          ∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z)‖
      ≤ ‖z‖ * (K * ‖z‖ * (((a : ℝ) * z.re) / 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hdiff_bound.trans (by gcongr)) (norm_nonneg z)
    _ = K * (2 / (a : ℝ)) * (‖z‖ ^ 2 / z.re) := by field_simp [ha_ne, hz_pos.ne']
    _ ≤ K * (2 / (a : ℝ)) * ((1 + Δ ^ 2) * ‖z‖) := by
        gcongr; exact hdiv.trans (mul_le_mul_of_nonneg_left hre_le (by positivity))
    _ ≤ C * ‖z‖ := by
        have hpos : 0 ≤ 2 * c₀⁻¹ ^ c * ‖z‖ := by positivity
        dsimp [C]; linarith

/-- Quantitative leading-order Stolz-sector asymptotic for $F_{a,b,c}(e^{-z})$: for $1 \le a$,
$1 \le b$, and $\Delta > 0$, $z F_{a,b,c}(e^{-z}) - I(a, c) = O(\|z\|)$ as $z \to 0$ in
$R_\Delta = \{z : \mathrm{Re}(z) > 0 \wedge |\mathrm{Im}(z)| \le \Delta \mathrm{Re}(z)\}$. -/
theorem z_mul_Fabc_sub_hookBetaIntegral_isBigO {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦ z * Fabc a b c (Complex.exp (-z)) - (hookBetaIntegral a c : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
  set c₀ : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ)))
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  set K_diff : ℝ := (c : ℝ) * c₀⁻¹ ^ (c + 1) * ((2 * c + b : ℕ) : ℝ)
  have hdiff_int : (fun z : ℂ ↦
        (∫ x in Set.Ioi (0 : ℝ), fabcKernel a b c z (x : ℂ)) - (hookBetaIntegral a c : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
    refine Asymptotics.IsBigO.of_bound (K_diff / (a : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hint_z : IntegrableOn (fun x : ℝ ↦ fabcKernel a b c z (x : ℂ)) (Set.Ioi (0 : ℝ)) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ fabcKernel a b c z (x : ℂ)) (Set.Ioi (0 : ℝ)) :=
        ContinuousOn.div
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
          (continuousOn_finsetProd _ fun j _ ↦ (continuous_const.add (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).sub
              continuous_const))).continuousOn) fun x hx ↦
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
            change 1 + Complex.exp (-2 * (x : ℂ) - ((2 * j + b : ℕ) : ℂ) * z) ≠ 0
            rw [show -2 * (x : ℂ) - ((2 * j + b : ℕ) : ℂ) * z =
              -(2 * (x : ℂ) + ((2 * j + b : ℕ) : ℂ) * z) by ring]
            exact one_add_cexp_neg_ne_zero_of_stolz hΔ
              (stolz_two_mul_pos_add_nat_mul (Set.mem_Ioi.mp hx).le hb hz hΔ.le)
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : (0 : ℝ) < a))
        0).const_mul (c₀⁻¹ ^ c)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hx_stolz : 0 < (x : ℂ).re ∧ |(x : ℂ).im| ≤ Δ * (x : ℂ).re := by
        simp [Set.mem_Ioi.mp hx, hΔ.le]
      have hb_le := norm_fabcKernel_le hΔ a b c hb hz hx_stolz
      rw [Complex.ofReal_re] at hb_le; exact hb_le
    have hint_0 : IntegrableOn (fun x : ℝ ↦ fabcKernel a b c 0 (x : ℂ)) (Set.Ioi (0 : ℝ)) := by
      rw [show (fun x : ℝ ↦ fabcKernel a b c 0 (x : ℂ)) =
          fun x : ℝ ↦ ((Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c : ℝ) : ℂ)
          from funext (fabcKernel_zero_left a b c)]
      exact (integrableOn_hookBetaIntegral ha c).ofReal
    have h0_eq : (∫ x in Set.Ioi (0 : ℝ), fabcKernel a b c 0 (x : ℂ)) =
        (hookBetaIntegral a c : ℂ) := by
      rw [show (fun x : ℝ ↦ fabcKernel a b c 0 (x : ℂ)) =
          fun x : ℝ ↦ ((Real.exp (-(a : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ c : ℝ) : ℂ)
          from funext (fabcKernel_zero_left a b c), integral_complex_ofReal, hookBetaIntegral_def]
    have hexp_int : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a : ℝ) * x)) = (a : ℝ)⁻¹ := by
      have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
          (fun t : ℝ ↦ -(a : ℝ)⁻¹ * Real.exp (-(a : ℝ) * t)) (Real.exp (-(a : ℝ) * x)) x :=
        fun x _ ↦ by
          have ha_ne : (a : ℝ) ≠ 0 := by positivity
          refine (((Real.hasDerivAt_exp (-(a : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (-(a : ℝ)))).const_mul (-(a : ℝ)⁻¹)).congr_deriv ?_
          change -(a : ℝ)⁻¹ * (Real.exp (-(a : ℝ) * x) * (-(a : ℝ) * 1)) = _
          field_simp [ha_ne]
      have ht : Tendsto (fun t : ℝ ↦ -(a : ℝ)⁻¹ * Real.exp (-(a : ℝ) * t)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(a : ℝ) * t)) atTop (𝓝 0) :=
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
            (by positivity : 0 < (a : ℝ)))).congr fun t ↦ by dsimp [Function.comp_def]; ring_nf
        simpa using h0.const_mul (-(a : ℝ)⁻¹)
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0) ht]; simp
    rw [← h0_eq, ← integral_sub hint_z hint_0, Real.norm_of_nonneg (norm_nonneg z)]
    calc ‖∫ x in Set.Ioi (0 : ℝ), (fabcKernel a b c z (x : ℂ) - fabcKernel a b c 0 (x : ℂ))‖
        ≤ ∫ x in Set.Ioi (0 : ℝ), (K_diff * ‖z‖) * Real.exp (-(a : ℝ) * x) := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans
            (MeasureTheory.setIntegral_mono_ae_restrict (hint_z.sub hint_0).norm
              ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0).const_mul _) ?_)
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          exact (norm_fabcKernel_sub_zero_le hΔ a b c hb hz hx).trans_eq (by ring)
      _ = (K_diff / (a : ℝ)) * ‖z‖ := by rw [MeasureTheory.integral_const_mul, hexp_int]; ring
  have hrot : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0,
      z * (∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z)) =
        ∫ x in Set.Ioi (0 : ℝ), fabcKernel a b c z (x : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    set θ : ℝ := (Real.pi / 2 + Real.arctan Δ) / 2
    have harctan_lt : Real.arctan Δ < Real.pi / 2 := Real.arctan_lt_pi_div_two Δ
    have hθ0 : 0 < θ := by dsimp [θ]; linarith [Real.arctan_pos.mpr hΔ]
    have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith
    set Δ' : ℝ := Real.tan θ
    have hΔ'0 : 0 < Δ' := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ_lt
    have hsect_stolz : ∀ {w : ℂ}, w ∈ Complex.openSector θ → 0 < w.re ∧ |w.im| ≤ Δ' * w.re :=
      fun {w} hw ↦ by
        have hw' := Complex.mem_openSector_iff.mp hw
        have hre : 0 < w.re :=
          Complex.mem_openSector_pi_div_two_iff.mp (Complex.openSector_mono hθ_lt.le hw)
        have htan_lt : Real.tan |w.arg| < Δ' := Real.strictMonoOn_tan
          ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], lt_trans hw'.2 hθ_lt⟩
          ⟨by linarith [Real.pi_pos], hθ_lt⟩ hw'.2
        have htan_eq : Real.tan |w.arg| = |w.im| / w.re := by
          rw [Real.tan_eq_sin_div_cos,
            ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi w), Real.cos_abs,
            ← Complex.norm_mul_sin_arg w, ← Complex.norm_mul_cos_arg w, abs_mul,
            abs_of_nonneg (norm_nonneg w), mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hw'.1)]
        rw [htan_eq, div_lt_iff₀ hre] at htan_lt; exact ⟨hre, htan_lt.le⟩
    have hz_sect : z ∈ Complex.openSector θ := by
      set δ : ℝ := Real.pi / 2 - θ
      have hδ : δ < Real.pi / 2 := by dsimp [δ]; linarith
      have hcot_gt : Δ < Real.cot δ := by
        rw [Real.cot_eq_cos_div_sin, show δ = Real.pi / 2 - θ by rfl,
          Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos,
          ← Real.tan_arctan Δ]
        exact Real.strictMonoOn_tan ⟨by linarith [Real.neg_pi_div_two_lt_arctan Δ], harctan_lt⟩
          ⟨by linarith [Real.pi_pos], hθ_lt⟩ (by dsimp [θ]; linarith)
      rw [show θ = Real.pi / 2 - δ by dsimp [δ]; ring,
        Complex.mem_openSector_pi_div_two_sub_iff (sub_pos.mpr hθ_lt) hδ]
      exact ⟨hz.1, lt_of_le_of_lt hz.2 (mul_lt_mul_of_pos_right hcot_gt hz.1)⟩
    have hz_stolz' := hsect_stolz hz_sect
    have hdiff_sect : DifferentiableOn ℂ (fabcKernel a b c z) (Complex.openSector θ) :=
      fun w hw ↦ by
        have hden_ne : ∏ j ∈ Finset.range c,
            (1 + Complex.exp (-2 * w - ((2 * j + b : ℕ) : ℂ) * z)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
            have h2w : 0 < (2 * w).re ∧ |(2 * w).im| ≤ Δ' * (2 * w).re := by
              simpa [Complex.ofReal_ofNat] using stolz_mul_pos_real two_pos (hsect_stolz hw)
            have hjz : 0 < (((2 * j + b : ℕ) : ℂ) * z).re ∧
                |(((2 * j + b : ℕ) : ℂ) * z).im| ≤ Δ' * (((2 * j + b : ℕ) : ℂ) * z).re := by
              simpa only [Complex.ofReal_natCast] using
                stolz_mul_pos_real (by positivity : (0 : ℝ) < ((2 * j + b : ℕ) : ℝ)) hz_stolz'
            rw [show -2 * w - ((2 * j + b : ℕ) : ℂ) * z = -(2 * w + ((2 * j + b : ℕ) : ℂ) * z)
              by ring]
            exact one_add_cexp_neg_ne_zero_of_stolz hΔ'0 (stolz_add h2w hjz)
        have hden_d : DifferentiableAt ℂ (fun u : ℂ ↦ ∏ j ∈ Finset.range c,
            (1 + Complex.exp (-2 * u - ((2 * j + b : ℕ) : ℂ) * z))) w := by
          have hfin : DifferentiableAt ℂ (∏ j ∈ Finset.range c, fun u : ℂ ↦
              1 + Complex.exp (-2 * u - ((2 * j + b : ℕ) : ℂ) * z)) w :=
            DifferentiableAt.finsetProd fun j _ ↦ (differentiableAt_const (1 : ℂ)).add
              (Complex.differentiableAt_exp.comp w
                ((differentiableAt_id.const_mul (-2 : ℂ)).sub_const (((2 * j + b : ℕ) : ℂ) * z)))
          exact hfin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
            simp only [Finset.prod_apply])
        exact ((Complex.differentiableAt_exp.comp w
          (differentiableAt_id.const_mul (-(a : ℂ)))).div hden_d hden_ne).differentiableWithinAt
    have hbd_sect : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ,
        ‖fabcKernel a b c z w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
      set c₀' : ℝ := 1 - Real.exp (-(Real.pi / (2 * Δ')))
      set δ : ℝ := Real.pi / 2 - θ
      have hδ0 : 0 < δ := sub_pos.mpr hθ_lt
      have hδ : δ < Real.pi / 2 := by dsimp [δ]; linarith
      have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
      set c_exp : ℝ := (a : ℝ) * Real.sin δ
      have hc_exp : 0 < c_exp := by positivity
      refine ⟨c₀'⁻¹ ^ c * (2 * (1 + 2 / c_exp ^ 2)), fun w hw ↦ ?_⟩
      have hre_lb : Real.sin δ * ‖w‖ ≤ w.re :=
        Complex.sin_mul_norm_le_re_of_mem_openSector hδ0.le hδ (by simpa [δ] using hw)
      have hdecay : (1 + ‖w‖) ^ 2 * Real.exp (-(c_exp * ‖w‖)) ≤ 2 * (1 + 2 / c_exp ^ 2) := by
        have h1 : Real.exp (-(c_exp * ‖w‖)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg w])
        have h2 : (c_exp * ‖w‖) ^ 2 / 2 ≤ Real.exp (c_exp * ‖w‖) := by
          simpa [Nat.factorial] using
            Real.pow_div_factorial_le_exp (c_exp * ‖w‖) (mul_nonneg hc_exp.le (norm_nonneg w)) 2
        have ht2 : ‖w‖ ^ 2 * Real.exp (-(c_exp * ‖w‖)) ≤ 2 / c_exp ^ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hc_exp)]; nlinarith [h2]
        calc (1 + ‖w‖) ^ 2 * Real.exp (-(c_exp * ‖w‖))
            ≤ 2 * (1 + ‖w‖ ^ 2) * Real.exp (-(c_exp * ‖w‖)) :=
              mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖w‖ - 1)]) (Real.exp_pos _).le
          _ = 2 * (Real.exp (-(c_exp * ‖w‖)) + ‖w‖ ^ 2 * Real.exp (-(c_exp * ‖w‖))) := by ring
          _ ≤ 2 * (1 + 2 / c_exp ^ 2) := by linarith
      have hc₀' : 0 < c₀' :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
      rw [le_div_iff₀ (sq_pos_of_pos (by positivity))]
      calc ‖fabcKernel a b c z w‖ * (1 + ‖w‖) ^ 2
          ≤ c₀'⁻¹ ^ c * Real.exp (-(c_exp * ‖w‖)) * (1 + ‖w‖) ^ 2 :=
            mul_le_mul_of_nonneg_right ((norm_fabcKernel_le hΔ'0 a b c hb hz_stolz'
              (hsect_stolz hw)).trans (by gcongr; dsimp [c_exp]; nlinarith)) (by positivity)
        _ = c₀'⁻¹ ^ c * ((1 + ‖w‖) ^ 2 * Real.exp (-(c_exp * ‖w‖))) := by ring
        _ ≤ c₀'⁻¹ ^ c * (2 * (1 + 2 / c_exp ^ 2)) :=
            mul_le_mul_of_nonneg_left hdecay (by positivity)
    have hcauchy := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hdiff_sect hbd_sect hz_sect
    have heq_comm : (∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z ((u : ℂ) * z)) =
        ∫ u in Set.Ioi (0 : ℝ), fabcKernel a b c z (z * (u : ℂ)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm]
    rw [heq_comm, hcauchy, ← mul_assoc,
      mul_inv_cancel₀ (Complex.mem_openSector_iff.mp hz_sect).1, one_mul]
  have hriem_rot : (fun z : ℂ ↦
        z * Fabc a b c (Complex.exp (-z)) - ∫ x in Set.Ioi (0 : ℝ), fabcKernel a b c z (x : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ :=
    (fabc_riemann_sum_sub_integral_isBigO hΔ ha hb).congr'
      (hrot.mono fun z hz_eq ↦ by dsimp only; rw [hz_eq]) EventuallyEq.rfl
  exact (hriem_rot.add hdiff_int).congr_left fun z ↦ by ring

/-- Stolz-sector asymptotic $F_{a,b,c}(e^{-z}) \sim I(a, c) / z$ as $z \to 0$ in $R_\Delta$
for $1 \le a$, $1 \le b$, and $\Delta > 0$. -/
theorem Fabc_isEquivalent {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {Δ : ℝ} (hΔ : 0 < Δ) :
    Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z : ℂ ↦ Fabc a b c (Complex.exp (-z))) (fun z : ℂ ↦ (hookBetaIntegral a c : ℂ) / z) :=
  isEquivalent_div_of_z_mul_sub_isBigO (fun _ hz h0 ↦ by simp [h0] at hz)
    (Complex.ofReal_ne_zero.mpr (hookBetaIntegral_pos ha c).ne')
    (z_mul_Fabc_sub_hookBetaIntegral_isBigO ha hb hΔ)

end FabcAsymptotics

/-! ### Section 4: Stolz-Sector Asymptotics for $L_t(e^{-z})$ and $B_t^*(e^{-z})$ -/

section LAndBAsymptotics

private lemma cexp_neg_nat_sub_one_isBigO (E : ℕ) (s : Set ℂ) :
    (fun z : ℂ ↦ Complex.exp (-z) ^ E - 1) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-((E : ℂ) * z))) (-(E : ℂ)) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ -((E : ℂ) * z)) (-(E : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(E : ℂ)))
    simpa using hlin.cexp
  have hO : (fun z : ℂ ↦ Complex.exp (-((E : ℂ) * z)) - 1) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ ‖z‖ :=
    (hd.isBigO_sub.trans (Asymptotics.IsBigO.of_bound 1
      (Filter.Eventually.of_forall fun _ ↦ by simp))).congr_left fun _ ↦ by simp
  exact (hO.mono nhdsWithin_le_nhds).congr_left fun z ↦ by rw [cexp_neg_nat_mul]

private lemma qBinom_cexp_neg_two_sub_choose_isBigO (n k : ℕ) (s : Set ℂ) :
    (fun z : ℂ ↦ QAnalogue.qBinom (Complex.exp (-z) ^ 2) n k - (n.choose k : ℂ))
      =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ := by
  have hd : Differentiable ℂ (fun q : ℂ ↦ QAnalogue.qBinom q n k) := by
    induction n generalizing k with
    | zero =>
      cases k with
      | zero => simp only [QAnalogue.qBinom_zero_right]; exact differentiable_const _
      | succ k => simp only [QAnalogue.qBinom_zero_left_succ]; exact differentiable_const _
    | succ n ih =>
      cases k with
      | zero => simp only [QAnalogue.qBinom_zero_right]; exact differentiable_const _
      | succ k =>
        simp_rw [QAnalogue.qBinom_succ_succ]
        exact ((differentiable_pow (k + 1)).mul (ih (k + 1))).add (ih k)
  have hO : (fun z : ℂ ↦ QAnalogue.qBinom (Complex.exp (-z) ^ 2) n k -
      QAnalogue.qBinom (Complex.exp (-(0 : ℂ)) ^ 2) n k) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ ‖z‖ :=
    ((hd.comp ((Complex.differentiable_exp.comp differentiable_neg).pow 2)) 0).isBigO_sub.trans
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by
        simp only [sub_zero, norm_norm, one_mul, le_refl]))
  exact (hO.mono nhdsWithin_le_nhds).congr_left fun _ ↦ by
    simp only [neg_zero, Complex.exp_zero, one_pow, QAnalogue.qBinom_one_left]

private lemma prod_term_fabc_sub_isBigO {E n k a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦ z * (Complex.exp (-z) ^ E * QAnalogue.qBinom (Complex.exp (-z) ^ 2) n k *
        Fabc a b c (Complex.exp (-z))) - ((n.choose k : ℂ) * (hookBetaIntegral a c : ℂ)))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
  set l := 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] (0 : ℂ)
  have hq : (fun z : ℂ ↦ Complex.exp (-z) ^ E - 1) =O[l] fun z : ℂ ↦ ‖z‖ :=
    cexp_neg_nat_sub_one_isBigO E _
  have hqb : (fun z : ℂ ↦ QAnalogue.qBinom (Complex.exp (-z) ^ 2) n k - (n.choose k : ℂ))
      =O[l] fun z : ℂ ↦ ‖z‖ := qBinom_cexp_neg_two_sub_choose_isBigO n k _
  have hF := z_mul_Fabc_sub_hookBetaIntegral_isBigO (a := a) (b := b) (c := c) ha hb hΔ
  have hnorm1 : (fun z : ℂ ↦ ‖z‖) =O[l] fun _ : ℂ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with _ hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hqb_bdd : (fun z : ℂ ↦ QAnalogue.qBinom (Complex.exp (-z) ^ 2) n k)
      =O[l] fun _ : ℂ ↦ (1 : ℝ) := by
    have hc : (fun _ : ℂ ↦ (n.choose k : ℂ)) =O[l] fun _ : ℂ ↦ (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound ‖(n.choose k : ℂ)‖ (Filter.Eventually.of_forall fun _ ↦ by simp)
    exact ((hqb.trans hnorm1).add hc).congr_left fun _ ↦ by ring
  have hF_bdd : (fun z : ℂ ↦ z * Fabc a b c (Complex.exp (-z))) =O[l] fun _ : ℂ ↦ (1 : ℝ) := by
    have hc : (fun _ : ℂ ↦ (hookBetaIntegral a c : ℂ)) =O[l] fun _ : ℂ ↦ (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound ‖(hookBetaIntegral a c : ℂ)‖
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    exact ((hF.trans hnorm1).add hc).congr_left fun _ ↦ by ring
  have h1 := ((hq.mul hqb_bdd).mul hF_bdd).congr_right fun z ↦ by change ‖z‖ * 1 * 1 = ‖z‖; ring
  have h2 := ((hqb.const_mul_left (1 : ℂ)).mul hF_bdd).congr_right fun z ↦ by
    change ‖z‖ * 1 = ‖z‖; ring
  exact ((h1.add h2).add (hF.const_mul_left ((n.choose k : ℂ)))).congr_left fun _ ↦ by ring

private lemma isBigO_finset_sum_hook {ι : Type*} (s : Finset ι) {l : Filter ℂ}
    {f : ι → ℂ → ℂ} {g : ℂ → ℝ} (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun z ↦ ∑ i ∈ s, f i z) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma betaStarSum_isBigO {Δ : ℝ} (hΔ : 0 < Δ) {r : ℕ} {s : ℤ} {t m b : ℕ}
    (hb : 1 ≤ b) (E n_f c_f : ℕ → ℕ)
    (hm : (((t : ℤ) - 2 * (r : ℤ) + s) / 6 + 1).toNat = m) (h1r : 1 ≤ r)
    (hn : ∀ k < m, n_f k = (((t : ℤ) - 2 * (k : ℤ) - 2 + s) / 2).toNat)
    (hc : ∀ k < m, c_f k = (((t : ℤ) - 2 * (k : ℤ) + s) / 2).toNat) :
    (fun z : ℂ ↦ z * (∑ k ∈ Finset.range m, Complex.exp (-z) ^ (E k) *
        QAnalogue.qBinom (Complex.exp (-z) ^ 2) (n_f k) (2 * k + r - 1) *
        Fabc (2 * (2 * k + r)) b (c_f k) (Complex.exp (-z))) - (betaStarSum r s t : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
  rw [betaStarSum_def, hm]; push_cast
  refine (isBigO_finset_sum_hook (Finset.range m) fun k hk ↦ ?_).congr_left fun _ ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hkm := Finset.mem_range.mp hk
  rw [← hn k hkm, ← hc k hkm]
  exact prod_term_fabc_sub_isBigO (by omega) hb hΔ

/-- Quantitative leading-order Stolz-sector asymptotic for
$L_t(e^{-z}) = B_t^*(e^{-z}) / \xi(e^{-z})$: for every $t \ge 1$ and $\Delta > 0$,
$$
z L_t(e^{-z}) - \beta_t^* = O(\|z\|)
$$
as $z \to 0$ in the Stolz sector $R_\Delta = \{z : \mathrm{Re}(z) > 0 \wedge |\mathrm{Im}(z)| \le
\Delta \mathrm{Re}(z)\}$. -/
theorem z_mul_oddDistinctHookRatio_sub_betaStar_isBigO {t : ℕ} (ht : 1 ≤ t)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦ z * oddDistinctHookRatio t (Complex.exp (-z)) - (betaStar t : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0] fun z : ℂ ↦ ‖z‖ := by
  rcases Nat.even_or_odd t with heven | hodd
  · have ht2 : 2 ≤ t := by rcases heven with ⟨r, rfl⟩; omega
    have hsum1 := betaStarSum_isBigO hΔ (r := 2) (s := 0) (t := t) (m := (t + 2) / 6) (b := 1)
      le_rfl (fun k ↦ t + 4 * k ^ 2 + 2 * k) (fun k ↦ (t - 2 * k - 2) / 2)
      (fun k ↦ (t - 2 * k) / 2) (by omega) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    have hsum2 := betaStarSum_isBigO hΔ (r := 1) (s := 0) (t := t) (m := (t + 4) / 6) (b := 3)
      (by omega) (fun k ↦ t + 4 * k ^ 2 + 2 * k + 1) (fun k ↦ (t - 2 * k - 2) / 2)
      (fun k ↦ (t - 2 * k) / 2) (by omega) le_rfl (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    refine (hsum1.add hsum2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [oddDistinctHookRatio_eq_even ht2 heven (norm_cexp_neg_lt_one hz.1), betaStar_even heven]
    simp only [show ∀ k : ℕ, 2 * k + 2 - 1 = 2 * k + 1 from fun _ ↦ by omega,
      show ∀ k : ℕ, 2 * k + 1 - 1 = 2 * k from fun _ ↦ by omega]
    push_cast; ring
  · have hsum1 := betaStarSum_isBigO hΔ (r := 1) (s := 1) (t := t) (m := (t + 5) / 6) (b := 1)
      le_rfl (fun k ↦ t + 4 * k ^ 2 - 2 * k) (fun k ↦ (t - 2 * k - 1) / 2)
      (fun k ↦ (t - 2 * k + 1) / 2) (by omega) le_rfl (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    have hsum2 := betaStarSum_isBigO hΔ (r := 2) (s := -1) (t := t) (m := (t + 1) / 6) (b := 3)
      (by omega) (fun k ↦ t + 4 * k ^ 2 + 6 * k + 3) (fun k ↦ (t - 2 * k - 3) / 2)
      (fun k ↦ (t - 2 * k - 1) / 2) (by omega) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    refine (hsum1.add hsum2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [oddDistinctHookRatio_eq_odd hodd (norm_cexp_neg_lt_one hz.1), betaStar_odd hodd]
    simp only [show ∀ k : ℕ, 2 * k + 1 - 1 = 2 * k from fun _ ↦ by omega,
      show ∀ k : ℕ, 2 * k + 2 - 1 = 2 * k + 1 from fun _ ↦ by omega]
    push_cast; ring

/-- Major-arc asymptotic $L_t(e^{-z}) \sim \beta_t^* / z$ as $z \to 0$ in any Stolz sector
$R_\Delta = \{z : \mathrm{Re}(z) > 0 \wedge |\mathrm{Im}(z)| \le \Delta \mathrm{Re}(z)\}$
($\Delta > 0$), for every $t \ge 1$. -/
theorem oddDistinctHookRatio_isEquivalent {t : ℕ} (ht : 1 ≤ t) {Δ : ℝ} (hΔ : 0 < Δ) :
    Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z : ℂ ↦ oddDistinctHookRatio t (Complex.exp (-z)))
      (fun z : ℂ ↦ (betaStar t : ℂ) / z) :=
  isEquivalent_div_of_z_mul_sub_isBigO (fun _ hz h0 ↦ by simp [h0] at hz)
    (Complex.ofReal_ne_zero.mpr (betaStar_pos ht).ne')
    (z_mul_oddDistinctHookRatio_sub_betaStar_isBigO ht hΔ)

/-- Repaired Stolz-sector generating-function asymptotic
$B_t^*(e^{-z}) \sim \beta_t^* \frac{\xi(e^{-z})}{z}$ as $z \to 0$ in $R_\Delta$ ($\Delta > 0$),
for every $t \ge 1$. -/
theorem oddDistinctHookGenFun_isEquivalent {t : ℕ} (ht : 1 ≤ t) {Δ : ℝ} (hΔ : 0 < Δ) :
    Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0)
      (fun z : ℂ ↦ oddDistinctHookGenFun t (Complex.exp (-z)))
      (fun z : ℂ ↦ (betaStar t : ℂ) * (xi (Complex.exp (-z)) / z)) := by
  refine (((oddDistinctHookRatio_isEquivalent ht hΔ).mul (Asymptotics.IsEquivalent.refl
    (u := fun z : ℂ ↦ xi (Complex.exp (-z))))).congr_left ?_).congr_right
    (Filter.Eventually.of_forall fun z ↦ by
      change ((betaStar t : ℂ) / z) * xi (Complex.exp (-z)) =
        (betaStar t : ℂ) * (xi (Complex.exp (-z)) / z)
      ring)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change oddDistinctHookRatio t (Complex.exp (-z)) * xi (Complex.exp (-z)) =
    oddDistinctHookGenFun t (Complex.exp (-z))
  rw [oddDistinctHookRatio_def, div_mul_cancel₀ _ (xi_ne_zero (norm_cexp_neg_lt_one hz.1))]

end LAndBAsymptotics

end Papers.arxiv_2406_18480

end

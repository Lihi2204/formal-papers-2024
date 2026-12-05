module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2412_11505.EnergyBounds

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.PSeries

/-!
# Weak Convergence and Nonergodic $o(1/k)$ Convergence Rates of Fast RFB

Weak convergence of the Fast Reflected Forward–Backward iterates $(z_k)$ to a zero of $M + F$
and nonergodic $o(1/k)$ convergence rates for the step difference, inclusion residual,
solution pairing, tangent residual, and fixed-point residual.

## Main declarations

- `Papers.arxiv_2412_11505.fastRFB_tendsto_toWeakSpace`: weak convergence of $(z_k)$ to a
  solution in $\mathrm{zer}(M + F)$ (Theorem 2.8).
- `Papers.arxiv_2412_11505.fastRFB_littleO_rates`: nonergodic $o(1/k)$ convergence rates for
  $\|z_k - z_{k-1}\|$, $\|\xi_k + F(z_k)\|$, $\langle \xi_k + F(z_k), z_k - z_* \rangle$,
  $r_{\mathrm{tan}}(z_k)$, and $r_{\mathrm{fix}}(z_k)$ (Theorem 2.9).
- `Papers.arxiv_2412_11505.fastRFB_convergence_witness_real`: non-vacuity benchmark on `ℝ`.

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- `\label{thm:conv}` (Theorem 2.8): `fastRFB_tendsto_toWeakSpace`.
- `\label{thm:o-rates}` (Theorem 2.9): `fastRFB_littleO_rates`.

## Formalization Notes

The fixed-point residual $o(1/k)$ rate uses the sharp comparison $r_{\mathrm{fix}}(z_k) \le
\gamma \, r_{\mathrm{tan}}(z_k)$ (`fixedPointResidual_le_mul_tangentResidual`), which holds for
all $\gamma > 0$ even when $\gamma > 1$.
-/

@[expose] public section

open Filter Finset Real Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_11505

section WeakAndRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma fastRFB_tendsto_mul_zero_of_summable_sq {α : ℕ → ℝ}
    (h_nn : ∀ k, 0 ≤ α k) (h_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (α k) ^ 2)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * α k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (α k) ^ 2) atTop (𝓝 0) :=
    h_sum.tendsto_atTop_zero
  have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) ^ 2 * (α k) ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h1
    exact h1
  refine hsq.congr (fun k ↦ ?_)
  have hprod_nn : 0 ≤ (k : ℝ) * α k := mul_nonneg (Nat.cast_nonneg k) (h_nn k)
  rw [show (k : ℝ) ^ 2 * (α k) ^ 2 = ((k : ℝ) * α k) ^ 2 by ring, Real.sqrt_sq hprod_nn]

private noncomputable def fastRFB_p (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (p.alpha - 1) * ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 +
    (k : ℝ) * ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar,
      (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        p.gamma • fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ

private noncomputable def fastRFB_q (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 +
    p.gamma * ∑ i ∈ Finset.range k,
      ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ

omit [CompleteSpace H] in
private lemma fastRFB_E_eq_expanded (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) (lam s : ℝ) (k : ℕ) :
    fastRFB_E M F p z₀ y₀ w₀ zStar lam s k =
      4 * lam * (fastRFB_p M F p z₀ y₀ w₀ zStar k +
          p.gamma * (p.alpha - p.c) *
            ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ) +
        ((k : ℝ) ^ 2 / 2) *
          ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
            (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
          (s * (k : ℝ) + 2 * p.c) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := by
  let x := fastRFB_z M F p z₀ y₀ w₀ k - zStar
  let dz := fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)
  let v := fastRFB_v M F p z₀ y₀ w₀ k
  let w : H := (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v
  have hw_eq : w = (k : ℝ) • ((2 : ℝ) • dz + (s * p.gamma) • v) := by
    dsimp only [w]; rw [smul_add, smul_smul, smul_smul]; ring_nf
  have hnorm_w : ‖w‖ ^ 2 = (k : ℝ) ^ 2 * ‖(2 : ℝ) • dz + (s * p.gamma) • v‖ ^ 2 := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_pow]
  have hnorm_u : ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 =
      (2 * lam) ^ 2 * ‖x‖ ^ 2 + 2 * (2 * lam) *
          ((2 * (k : ℝ)) * ⟪x, dz⟫_ℝ + (s * p.gamma * (k : ℝ)) * ⟪x, v⟫_ℝ) +
        ‖w‖ ^ 2 := by
    have hu_eq : fastRFB_u M F p z₀ y₀ w₀ zStar lam s k = (2 * lam) • x + w := by
      rw [fastRFB_u_def]; dsimp only [w, x, dz, v]; abel
    rw [hu_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    have hin_w : ⟪x, w⟫_ℝ = (2 * (k : ℝ)) * ⟪x, dz⟫_ℝ + (s * p.gamma * (k : ℝ)) * ⟪x, v⟫_ℝ := by
      dsimp only [w]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hin_w]
    ring
  have hin_p : ⟪x, dz + p.gamma • v⟫_ℝ = ⟪x, dz⟫_ℝ + p.gamma * ⟪x, v⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
  rw [fastRFB_E_def]
  change (1 / 2 : ℝ) * ‖fastRFB_u M F p z₀ y₀ w₀ zStar lam s k‖ ^ 2 +
      2 * lam * (p.alpha - 1 - lam) * ‖x‖ ^ 2 +
      2 * lam * p.gamma * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) * ⟪x, v⟫_ℝ +
      (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
        (s * (k : ℝ) + 2 * p.c) * ‖v‖ ^ 2 =
    4 * lam * ((1 / 2 : ℝ) * (p.alpha - 1) * ‖x‖ ^ 2 +
        (k : ℝ) * ⟪x, dz + p.gamma • v⟫_ℝ + p.gamma * (p.alpha - p.c) * ⟪x, v⟫_ℝ) +
      ((k : ℝ) ^ 2 / 2) * ‖(2 : ℝ) • dz + (s * p.gamma) • v‖ ^ 2 +
      (1 / 2 : ℝ) * p.gamma ^ 2 * ((2 - s) * (k : ℝ) + 2 * (p.alpha - p.c)) *
        (s * (k : ℝ) + 2 * p.c) * ‖v‖ ^ 2
  rw [hnorm_u, hnorm_w, hin_p]
  ring

private lemma fastRFB_p_tendsto (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)))
    {s : ℝ} {lamLo lamHi : ℝ} (hlam_lt : lamLo < lamHi)
    (hE_conv : ∀ lam : ℝ, lamLo < lam → lam < lamHi →
      ∃ l : ℝ, Tendsto (fastRFB_E M F p z₀ y₀ w₀ zStar lam s) atTop (𝓝 l)) :
    ∃ l_p : ℝ, Tendsto (fastRFB_p M F p z₀ y₀ w₀ zStar) atTop (𝓝 l_p) := by
  let lam₁ : ℝ := (2 * lamLo + lamHi) / 3
  let lam₂ : ℝ := (lamLo + 2 * lamHi) / 3
  have h1_lo : lamLo < lam₁ := by dsimp only [lam₁]; linarith
  have h1_hi : lam₁ < lamHi := by dsimp only [lam₁]; linarith
  have h2_lo : lamLo < lam₂ := by dsimp only [lam₂]; linarith
  have h2_hi : lam₂ < lamHi := by dsimp only [lam₂]; linarith
  obtain ⟨l₁, hl₁⟩ := hE_conv lam₁ h1_lo h1_hi
  obtain ⟨l₂, hl₂⟩ := hE_conv lam₂ h2_lo h2_hi
  obtain ⟨K₀, _, _, C₃, C₄, _, _, _, _, _, _, hC₃, hC₄, _⟩ :=
    fastRFB_explicit_bounds_at M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
  have hxv_zero : Tendsto (fun k : ℕ ↦
      ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ) atTop (𝓝 0) := by
    have hmul_zero : Tendsto (fun k : ℕ ↦ (C₃ * C₄) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (C₃ * C₄)
    refine squeeze_zero_norm' ?_ hmul_zero
    filter_upwards [eventually_ge_atTop (max K₀ 1)] with k hk
    have hk₀ : K₀ ≤ k := (le_max_left K₀ 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [Real.norm_eq_abs]
    have hcs : |⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ| ≤
        ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ :=
      abs_real_inner_le_norm _ _
    have hv_le : ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₄ / (k : ℝ) :=
      (le_div_iff₀' hk_pos).mpr (hC₄ k hk₀)
    calc |⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ|
        ≤ C₃ * (C₄ / (k : ℝ)) :=
          hcs.trans (mul_le_mul (hC₃ k hk₀) hv_le (norm_nonneg _) (by positivity))
      _ = (C₃ * C₄) * (1 / (k : ℝ)) := by ring
  have h21 : lam₂ - lam₁ ≠ 0 := by dsimp only [lam₁, lam₂]; linarith
  have hdiff_lim : Tendsto (fun k : ℕ ↦
      (fastRFB_E M F p z₀ y₀ w₀ zStar lam₂ s k - fastRFB_E M F p z₀ y₀ w₀ zStar lam₁ s k) /
        (4 * (lam₂ - lam₁))) atTop (𝓝 ((l₂ - l₁) / (4 * (lam₂ - lam₁)))) :=
    (hl₂.sub hl₁).div_const _
  have hp_eq : ∀ k : ℕ, fastRFB_p M F p z₀ y₀ w₀ zStar k =
      (fastRFB_E M F p z₀ y₀ w₀ zStar lam₂ s k - fastRFB_E M F p z₀ y₀ w₀ zStar lam₁ s k) /
          (4 * (lam₂ - lam₁)) -
        p.gamma * (p.alpha - p.c) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ := fun k ↦ by
    rw [fastRFB_E_eq_expanded, fastRFB_E_eq_expanded]
    field_simp
    ring
  refine ⟨(l₂ - l₁) / (4 * (lam₂ - lam₁)), ?_⟩
  simpa only [mul_zero, sub_zero] using
    (hdiff_lim.sub (hxv_zero.const_mul (p.gamma * (p.alpha - p.c)))).congr fun k ↦ (hp_eq k).symm

private lemma fastRFB_tendsto_sum_xv (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))) :
    ∃ S_sum : ℝ, Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
      ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ)
        atTop (𝓝 S_sum) := by
  obtain ⟨hinn, hdv, -, -⟩ :=
    fastRFB_summable_inner_and_steps M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
  obtain ⟨K₀, hK₀, _, C₃, _, _, _, hC₃_nn, _, _, _, hC₃, _, _⟩ :=
    fastRFB_explicit_bounds_at M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
  have hsum_F_abs : Summable (fun i : ℕ ↦
      |⟪fastRFB_z M F p z₀ y₀ w₀ i - zStar,
        F (fastRFB_w M F p z₀ y₀ w₀ (i - 1)) - F (fastRFB_z M F p z₀ y₀ w₀ i)⟫_ℝ|) := by
    have hinv2 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) * C₃ ^ 2 * (1 / (i : ℝ) ^ 2)) := by
      simpa only [mul_one_div] using
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left ((1 / 2 : ℝ) * C₃ ^ 2)
    have hdv_shift : Summable (fun i : ℕ ↦
        (1 / 2 : ℝ) * ((i : ℝ) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ i - fastRFB_v M F p z₀ y₀ w₀ (i - 1)‖ ^ 2)) := by
      have hdv_0 : Summable (fun m : ℕ ↦
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖ ^ 2) := by
        rw [← summable_nat_add_iff 1]
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
          ((summable_nat_add_iff 1).mpr hdv)
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hm1)
      have hdv_m : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖ ^ 2) := by
        have h1 : Summable (fun m : ℕ ↦ 2 * ((m : ℝ) ^ 2 *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖ ^ 2) +
            2 * ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖ ^ 2) :=
          (hdv.mul_left 2).add (hdv_0.mul_left 2)
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun m ↦ ?_) h1
        have hsq : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
        have hmul := mul_le_mul_of_nonneg_right hsq
          (sq_nonneg ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1) - fastRFB_v M F p z₀ y₀ w₀ m‖)
        linarith
      rw [← summable_nat_add_iff 1]
      exact (hdv_m.mul_left (1 / 2 : ℝ)).congr fun m ↦ by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hcomb := hinv2.add hdv_shift
    rw [← summable_nat_add_iff K₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      ((summable_nat_add_iff K₀).mpr hcomb)
    have hmk : K₀ ≤ m + K₀ := Nat.le_add_left K₀ m
    have h2 : 2 ≤ m + K₀ := hK₀.trans hmk
    have hm_pos : (0 : ℝ) < ((m + K₀ : ℕ) : ℝ) := by positivity
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m + K₀ - 1 ≠ 0)
    have hlip : ‖F (fastRFB_w M F p z₀ y₀ w₀ (m + K₀ - 1)) -
        F (fastRFB_z M F p z₀ y₀ w₀ (m + K₀))‖ ≤
        ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖ := by
      have hmK : m + K₀ = k' + 2 := by omega
      rw [hmK, show k' + 2 - 1 = k' + 1 from rfl, norm_sub_rev]
      simpa only [fastRFB_xi_add_F_sub_v] using
        fastRFB_lip_bound M p hF_lip z₀ y₀ w₀ (Nat.le_add_left 1 k')
    have hcs := abs_real_inner_le_norm (fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar)
      (F (fastRFB_w M F p z₀ y₀ w₀ (m + K₀ - 1)) - F (fastRFB_z M F p z₀ y₀ w₀ (m + K₀)))
    have hy : (1 / ((m + K₀ : ℕ) : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖) *
          (((m + K₀ : ℕ) : ℝ) *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖) ≤
        (1 / 2 : ℝ) * (1 / ((m + K₀ : ℕ) : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖) ^ 2 +
          (1 / 2 : ℝ) * (((m + K₀ : ℕ) : ℝ) *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖) ^ 2 := by
      nlinarith [sq_nonneg (1 / ((m + K₀ : ℕ) : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖ -
        ((m + K₀ : ℕ) : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖)]
    have hprod_eq : (1 / ((m + K₀ : ℕ) : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖) *
          (((m + K₀ : ℕ) : ℝ) *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖) =
        ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖ *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖ := by
      field_simp
    have hz_sq : ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖ ^ 2 ≤ C₃ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC₃ (m + K₀) hmk) 2
    have h1 : (1 / 2 : ℝ) * (1 / ((m + K₀ : ℕ) : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖) ^ 2 ≤
        (1 / 2 : ℝ) * C₃ ^ 2 * (1 / ((m + K₀ : ℕ) : ℝ) ^ 2) := by
      have hid : (1 / 2 : ℝ) * (1 / ((m + K₀ : ℕ) : ℝ) *
            ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖) ^ 2 =
          ((1 / 2 : ℝ) * (1 / ((m + K₀ : ℕ) : ℝ) ^ 2)) *
            ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖ ^ 2 := by ring
      have h2' := mul_le_mul_of_nonneg_left hz_sq
        (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / ((m + K₀ : ℕ) : ℝ) ^ 2))
      linarith
    have h2_eq : (1 / 2 : ℝ) * (((m + K₀ : ℕ) : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖) ^ 2 =
        (1 / 2 : ℝ) * (((m + K₀ : ℕ) : ℝ) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖ ^ 2) := by
      ring
    calc |⟪fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar,
          F (fastRFB_w M F p z₀ y₀ w₀ (m + K₀ - 1)) - F (fastRFB_z M F p z₀ y₀ w₀ (m + K₀))⟫_ℝ|
        ≤ ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖ *
            ‖F (fastRFB_w M F p z₀ y₀ w₀ (m + K₀ - 1)) -
              F (fastRFB_z M F p z₀ y₀ w₀ (m + K₀))‖ := hcs
      _ ≤ ‖fastRFB_z M F p z₀ y₀ w₀ (m + K₀) - zStar‖ *
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖ :=
          mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * C₃ ^ 2 * (1 / ((m + K₀ : ℕ) : ℝ) ^ 2) +
            (1 / 2 : ℝ) * (((m + K₀ : ℕ) : ℝ) ^ 2 *
              ‖fastRFB_v M F p z₀ y₀ w₀ (m + K₀) - fastRFB_v M F p z₀ y₀ w₀ (m + K₀ - 1)‖ ^ 2) := by
          linarith
  have hsum_F : Summable (fun i : ℕ ↦
      ⟪fastRFB_z M F p z₀ y₀ w₀ i - zStar,
        F (fastRFB_w M F p z₀ y₀ w₀ (i - 1)) - F (fastRFB_z M F p z₀ y₀ w₀ i)⟫_ℝ) :=
    Summable.of_norm hsum_F_abs
  have hsum_xv : Summable (fun i : ℕ ↦
      ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ) := by
    refine ((summable_nat_add_iff 1).mpr (hinn.add hsum_F)).congr fun m ↦ ?_
    have hid : fastRFB_v M F p z₀ y₀ w₀ (m + 1) =
        (F (fastRFB_z M F p z₀ y₀ w₀ (m + 1)) + fastRFB_xi M F p z₀ y₀ w₀ (m + 1)) +
          (F (fastRFB_w M F p z₀ y₀ w₀ m) - F (fastRFB_z M F p z₀ y₀ w₀ (m + 1))) := by
      rw [fastRFB_v_succ]; abel
    rw [Nat.add_sub_cancel, hid]
    simp only [inner_add_right]
  exact ⟨∑' i : ℕ, ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ,
    hsum_xv.hasSum.tendsto_sum_nat⟩

/-- Weak convergence of the Fast RFB iterates $(z_k)_{k \ge 0}$ to a zero of $M + F$ whenever
$\mathrm{zer}(M + F) \neq \emptyset$. -/
theorem fastRFB_tendsto_toWeakSpace (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))).Nonempty) :
    ∃ zStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)),
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (fastRFB_z M F p z₀ y₀ w₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  let S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))
  have hdist : ∀ zStar ∈ S, ∃ l : ℝ,
      Tendsto (fun k : ℕ ↦ ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖) atTop (𝓝 l) := by
    intro zStar hzStar
    let s : ℝ := (1 + p.alpha / (4 * p.c - p.alpha) + 2) / 2
    have hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s := by
      dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
    have hs2 : s < 2 := by dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
    obtain ⟨lamLo, lamHi, -, hlam_lt, -, -, hE⟩ :=
      fastRFB_tendsto_E_and_G M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar hs1 hs2
    obtain ⟨l_p, hl_p⟩ := fastRFB_p_tendsto M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
      hlam_lt (fun lam h1 h2 ↦ let ⟨l, hlE, _⟩ := hE lam h1 h2; ⟨l, hlE⟩)
    obtain ⟨S_sum, hS_sum⟩ := fastRFB_tendsto_sum_xv M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
    obtain ⟨-, -, -, hsum_dz⟩ :=
      fastRFB_summable_inner_and_steps M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
    have hdz_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / 2 *
        ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) atTop (𝓝 0) :=
        hsum_dz.tendsto_atTop_zero
      have hratio : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / 2) / (k : ℝ)) atTop (𝓝 (1 / 2)) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + (1 / 2) * (1 / (k : ℝ))) atTop
            (𝓝 (1 / 2 + 1 / 2 * 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
        rw [mul_zero, add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hmul := hratio.mul h0
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hq_rel : ∀ k : ℕ,
        fastRFB_q M F p z₀ y₀ w₀ zStar (k + 1) +
            (((k + 1 : ℕ) : ℝ) / (p.alpha - 1)) •
              (fastRFB_q M F p z₀ y₀ w₀ zStar (k + 1) - fastRFB_q M F p z₀ y₀ w₀ zStar k) =
          (fastRFB_p M F p z₀ y₀ w₀ zStar (k + 1) +
              (p.alpha - 1) * p.gamma * ∑ i ∈ Finset.range (k + 1),
                ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ -
              ((k : ℝ) + 1) / 2 *
                ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2) /
            (p.alpha - 1) := by
      intro k
      let x1 := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - zStar
      let x0 := fastRFB_z M F p z₀ y₀ w₀ k - zStar
      let dz := fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k
      have hdx : x0 = x1 - dz := by dsimp only [x0, x1, dz]; abel
      have hnorm_diff : (1 / 2 : ℝ) * ‖x1‖ ^ 2 - (1 / 2 : ℝ) * ‖x0‖ ^ 2 =
          ⟪x1, dz⟫_ℝ - (1 / 2 : ℝ) * ‖dz‖ ^ 2 := by
        rw [hdx, norm_sub_sq_real x1 dz]; ring
      have hsum_step : ∑ i ∈ Finset.range (k + 1),
            ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ -
          ∑ i ∈ Finset.range k,
            ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ =
          ⟪x1, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ := by
        rw [Finset.sum_range_succ]; ring
      have hq_diff : fastRFB_q M F p z₀ y₀ w₀ zStar (k + 1) - fastRFB_q M F p z₀ y₀ w₀ zStar k =
          ⟪x1, dz⟫_ℝ - (1 / 2 : ℝ) * ‖dz‖ ^ 2 +
            p.gamma * ⟪x1, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ := by
        dsimp only [fastRFB_q]
        have heq1 : (1 / 2 : ℝ) * ‖x1‖ ^ 2 + p.gamma * ∑ i ∈ Finset.range (k + 1),
              ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ -
            ((1 / 2 : ℝ) * ‖x0‖ ^ 2 + p.gamma * ∑ i ∈ Finset.range k,
              ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ) =
            ((1 / 2 : ℝ) * ‖x1‖ ^ 2 - (1 / 2 : ℝ) * ‖x0‖ ^ 2) +
              p.gamma * (∑ i ∈ Finset.range (k + 1),
                ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ -
              ∑ i ∈ Finset.range k,
                ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar,
                  fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ) := by ring
        rw [heq1, hnorm_diff, hsum_step]
      have ha_ne : p.alpha - 1 ≠ 0 := p.alpha_sub_one_pos.ne'
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hid_in : ⟪x1, dz + p.gamma • fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ =
          ⟪x1, dz⟫_ℝ + p.gamma * ⟪x1, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right]
      rw [smul_eq_mul, hq_diff]
      dsimp only [fastRFB_q, fastRFB_p]
      rw [Nat.add_sub_cancel]
      change (1 / 2 : ℝ) * ‖x1‖ ^ 2 + p.gamma * ∑ i ∈ Finset.range (k + 1),
            ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ +
          ((k + 1 : ℕ) : ℝ) / (p.alpha - 1) *
            (⟪x1, dz⟫_ℝ - (1 / 2 : ℝ) * ‖dz‖ ^ 2 +
              p.gamma * ⟪x1, fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ) =
        ((1 / 2 : ℝ) * (p.alpha - 1) * ‖x1‖ ^ 2 +
            ((k + 1 : ℕ) : ℝ) * ⟪x1, dz + p.gamma • fastRFB_v M F p z₀ y₀ w₀ (k + 1)⟫_ℝ +
            (p.alpha - 1) * p.gamma * ∑ i ∈ Finset.range (k + 1),
              ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ -
            ((k : ℝ) + 1) / 2 * ‖dz‖ ^ 2) / (p.alpha - 1)
      rw [hid_in, hcast]
      field_simp
      ring
    have hq_cesaro : Tendsto (fun k : ℕ ↦
        fastRFB_q M F p z₀ y₀ w₀ zStar (k + 1) +
          (((k + 1 : ℕ) : ℝ) / (p.alpha - 1)) •
            (fastRFB_q M F p z₀ y₀ w₀ zStar (k + 1) - fastRFB_q M F p z₀ y₀ w₀ zStar k))
        atTop (𝓝 ((l_p + (p.alpha - 1) * p.gamma * S_sum) / (p.alpha - 1))) := by
      have hnum : Tendsto (fun k : ℕ ↦
          fastRFB_p M F p z₀ y₀ w₀ zStar (k + 1) +
            (p.alpha - 1) * p.gamma * ∑ i ∈ Finset.range (k + 1),
              ⟪fastRFB_z M F p z₀ y₀ w₀ (i + 1) - zStar, fastRFB_v M F p z₀ y₀ w₀ (i + 1)⟫_ℝ -
            ((k : ℝ) + 1) / 2 *
              ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k‖ ^ 2)
          atTop (𝓝 (l_p + (p.alpha - 1) * p.gamma * S_sum - 0)) :=
        ((hl_p.comp (tendsto_add_atTop_nat 1)).add
          ((hS_sum.comp (tendsto_add_atTop_nat 1)).const_mul _)).sub hdz_zero
      rw [sub_zero] at hnum
      exact (hnum.div_const (p.alpha - 1)).congr fun k ↦ (hq_rel k).symm
    have hq_lim := lem_lim_u_k_succ (by linarith [p.two_lt_alpha] : 1 ≤ p.alpha - 1) hq_cesaro
    have hnorm_sq_lim : Tendsto (fun k : ℕ ↦ ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2)
        atTop (𝓝 (2 * ((l_p + (p.alpha - 1) * p.gamma * S_sum) / (p.alpha - 1) -
          p.gamma * S_sum))) := by
      have hdiff := (hq_lim.sub (hS_sum.const_mul p.gamma)).const_mul 2
      refine hdiff.congr fun k ↦ ?_
      dsimp only [fastRFB_q]; ring
    have hsqrt_lim := (Real.continuous_sqrt.tendsto _).comp hnorm_sq_lim
    refine ⟨Real.sqrt (2 * ((l_p + (p.alpha - 1) * p.gamma * S_sum) / (p.alpha - 1) -
        p.gamma * S_sum)), ?_⟩
    exact hsqrt_lim.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : H,
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (fastRFB_z M F p z₀ y₀ w₀ (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H w)) → w ∈ S := by
    intro φ hφ w hw_weak
    obtain ⟨zStar, hzStar⟩ := hzer
    obtain ⟨-, -, -, hO_res, -⟩ :=
      fastRFB_bounded_and_bigO_rates M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
    have hres_zero : Tendsto (fun k : ℕ ↦
        fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hnorm0 : Tendsto (fun k : ℕ ↦
          ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) atTop (𝓝 0) :=
        hO_res.trans_tendsto h0
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hL_nn : ((p.Lnn : ℝ)) = p.L := rfl
    have hF_lip' : LipschitzWith p.Lnn F := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, hL_nn] using hF_lip x y
    have hF_mono' : IsMonotoneOperator F :=
      MonotoneOperator.isSetMonotone_ofFun_iff.mp hF_mono
    have hmax_sum : MonotoneOperator.IsMaximalMonotone
        (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)) :=
      hM.add_ofFun_of_lipschitzWith hF_mono' hF_lip'
    have hφ_shift : Tendsto (fun k : ℕ ↦
        toWeakSpace ℝ H (fastRFB_z M F p z₀ y₀ w₀ (φ (k + 1)))) atTop (𝓝 (toWeakSpace ℝ H w)) :=
      hw_weak.comp (tendsto_add_atTop_nat 1)
    have hres_shift : Tendsto (fun k : ℕ ↦
        fastRFB_xi M F p z₀ y₀ w₀ (φ (k + 1)) +
          F (fastRFB_z M F p z₀ y₀ w₀ (φ (k + 1)))) atTop (𝓝 0) :=
      hres_zero.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    have hmem_shift : ∀ k : ℕ,
        fastRFB_xi M F p z₀ y₀ w₀ (φ (k + 1)) +
          F (fastRFB_z M F p z₀ y₀ w₀ (φ (k + 1))) ∈
          MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)
            (fastRFB_z M F p z₀ y₀ w₀ (φ (k + 1))) := fun k ↦ by
      have hk1 : 1 ≤ φ (k + 1) := (Nat.le_add_left 1 k).trans (hφ.id_le (k + 1))
      rw [MonotoneOperator.mem_opAdd_iff]
      exact ⟨fastRFB_xi M F p z₀ y₀ w₀ (φ (k + 1)),
        fastRFB_xi_mem hM F p z₀ y₀ w₀ hk1, F (fastRFB_z M F p z₀ y₀ w₀ (φ (k + 1))), rfl, rfl⟩
    exact hmax_sum.mem_of_tendsto_toWeakSpace_of_tendsto hφ_shift hres_shift hmem_shift
  exact lem_opial hzer hdist hcluster

/-- Nonergodic $o(1/k)$ convergence rates for the Fast RFB algorithm along any trajectory
when $z_* \in \mathrm{zer}(M + F)$: step differences $\|z_k - z_{k-1}\|$, operator residual
$\|\xi_k + F(z_k)\|$, inner-product pairing $\langle \xi_k + F(z_k), z_k - z_* \rangle$,
tangent residual $r_{\mathrm{tan}}(z_k)$, and fixed-point residual $r_{\mathrm{fix}}(z_k)$. -/
theorem fastRFB_littleO_rates (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F))
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))) :
    (fun k : ℕ ↦ ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦
          ⟪fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k),
            fastRFB_z M F p z₀ y₀ w₀ k - zStar⟫_ℝ) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ tangentResidual M F (fastRFB_z M F p z₀ y₀ w₀ k)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      (fun k : ℕ ↦ fixedPointResidual M F p.gamma (fastRFB_z M F p z₀ y₀ w₀ k)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let s : ℝ := (1 + p.alpha / (4 * p.c - p.alpha) + 2) / 2
  have hs0 : 0 < s := by
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos p.four_mul_c_sub_alpha_pos
    dsimp only [s]; linarith
  have hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s := by
    dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
  have hs2 : s < 2 := by dsimp only [s]; linarith [p.one_add_alpha_div_lt_two]
  obtain ⟨lamLo, lamHi, -, hlam_lt, -, -, hE⟩ :=
    fastRFB_tendsto_E_and_G M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar hs1 hs2
  let lam : ℝ := (lamLo + lamHi) / 2
  obtain ⟨l_E, hl_E, -⟩ := hE lam (by dsimp only [lam]; linarith) (by dsimp only [lam]; linarith)
  obtain ⟨l_p, hl_p⟩ := fastRFB_p_tendsto M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
    hlam_lt (fun lam' h1 h2 ↦ let ⟨l', hlE', _⟩ := hE lam' h1 h2; ⟨l', hlE'⟩)
  obtain ⟨-, hdv, hv, hdz⟩ :=
    fastRFB_summable_inner_and_steps M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
  obtain ⟨K₀, hK₀, _, C₃, C₄, _, _, _, _, _, _, hC₃, hC₄, _⟩ :=
    fastRFB_explicit_bounds_at M p hM hF_mono hF_lip z₀ y₀ w₀ hzStar
  let h_s : ℕ → ℝ := fun k ↦ ((k : ℝ) ^ 2 / 2) *
    (‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
      (2 - s) * s * p.gamma ^ 2 * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2)
  have hh_nonneg : ∀ k : ℕ, 0 ≤ h_s k := fun k ↦ by
    have h2s : 0 ≤ 2 - s := by linarith
    dsimp only [h_s]
    positivity
  have hh_eq : ∀ k : ℕ, h_s k =
      fastRFB_E M F p z₀ y₀ w₀ zStar lam s k - 4 * lam * fastRFB_p M F p z₀ y₀ w₀ zStar k -
        p.gamma ^ 2 * (((2 - s) * p.c + (p.alpha - p.c) * s) * (k : ℝ) +
            2 * (p.alpha - p.c) * p.c) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 -
        4 * (p.alpha - p.c) * lam * p.gamma *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ := by
    intro k
    rw [fastRFB_E_eq_expanded]
    dsimp only [h_s]
    ring
  have hkv2_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ C₄ ^ 2 * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (C₄ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ h0
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by have := hK₀.trans hk; positivity
    have hv_le : ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₄ / (k : ℝ) :=
      (le_div_iff₀' hk_pos).mpr (hC₄ k hk)
    calc (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2
        ≤ (k : ℝ) * (C₄ / (k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) hk_pos.le
      _ = C₄ ^ 2 * (1 / (k : ℝ)) := by field_simp
  have hv2_zero : Tendsto (fun k : ℕ ↦ ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ C₄ ^ 2 * (1 / (k : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
          tendsto_one_div_atTop_nhds_zero_nat.pow 2
        simpa only [one_div, zero_pow two_ne_zero, inv_pow] using h1
      simpa only [mul_zero] using hinv2.const_mul (C₄ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by have := hK₀.trans hk; positivity
    have hv_le : ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₄ / (k : ℝ) :=
      (le_div_iff₀' hk_pos).mpr (hC₄ k hk)
    calc ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2
        ≤ (C₄ / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      _ = C₄ ^ 2 * (1 / (k : ℝ) ^ 2) := by ring
  have hxv_zero : Tendsto (fun k : ℕ ↦
      ⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (C₃ * C₄) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (C₃ * C₄)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by have := hK₀.trans hk; positivity
    have hv_le : ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ≤ C₄ / (k : ℝ) :=
      (le_div_iff₀' hk_pos).mpr (hC₄ k hk)
    rw [Real.norm_eq_abs]
    calc |⟪fastRFB_z M F p z₀ y₀ w₀ k - zStar, fastRFB_v M F p z₀ y₀ w₀ k⟫_ℝ|
        ≤ ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ C₃ * (C₄ / (k : ℝ)) := mul_le_mul (hC₃ k hk) hv_le (norm_nonneg _) (by positivity)
      _ = (C₃ * C₄) * (1 / (k : ℝ)) := by ring
  have hh_lim : Tendsto h_s atTop (𝓝 (l_E - 4 * lam * l_p)) := by
    have hlin_v : Tendsto (fun k : ℕ ↦
        p.gamma ^ 2 * (((2 - s) * p.c + (p.alpha - p.c) * s) * (k : ℝ) +
            2 * (p.alpha - p.c) * p.c) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) atTop (𝓝 0) := by
      have h1 := ((hkv2_zero.const_mul (p.gamma ^ 2 * ((2 - s) * p.c + (p.alpha - p.c) * s))).add
        (hv2_zero.const_mul (p.gamma ^ 2 * (2 * (p.alpha - p.c) * p.c))))
      simp only [mul_zero, add_zero] at h1
      exact h1.congr fun k ↦ by ring
    have htot := ((hl_E.sub (hl_p.const_mul (4 * lam))).sub hlin_v).sub
      (hxv_zero.const_mul (4 * (p.alpha - p.c) * lam * p.gamma))
    simp only [mul_zero, sub_zero] at htot
    exact htot.congr fun k ↦ (hh_eq k).symm
  have hh_div_sum : Summable (fun k : ℕ ↦ h_s k / (k : ℝ)) := by
    have hdz_shift : Summable (fun k : ℕ ↦ (k : ℝ) *
        ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2) := by
      have hdz_m : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
          ‖fastRFB_z M F p z₀ y₀ w₀ (m + 1) - fastRFB_z M F p z₀ y₀ w₀ m‖ ^ 2) := by
        have hdz_0 : Summable (fun m : ℕ ↦
            ‖fastRFB_z M F p z₀ y₀ w₀ (m + 1) - fastRFB_z M F p z₀ y₀ w₀ m‖ ^ 2) := by
          rw [← summable_nat_add_iff 1]
          refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
            ((summable_nat_add_iff 1).mpr hdz)
          have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          exact le_mul_of_one_le_left (sq_nonneg _) hm1
        have h1 := hdz.add hdz_0
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (fun m ↦ ?_) h1
        push_cast; ring_nf; linarith
      rw [← summable_nat_add_iff 1]
      exact hdz_m.congr fun m ↦ by simp only [Nat.add_sub_cancel]
    have hv_shift : Summable (fun k : ℕ ↦ (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) := by
      have hv_base : Summable (fun m : ℕ ↦ (m : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ ^ 2) :=
        hv.congr fun m ↦ by rw [fastRFB_v_succ, add_comm]
      have hv_m : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ ^ 2) := by
        have hv_0 : Summable (fun m : ℕ ↦ ‖fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ ^ 2) := by
          rw [← summable_nat_add_iff 1]
          refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
            ((summable_nat_add_iff 1).mpr hv_base)
          have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          exact le_mul_of_one_le_left (sq_nonneg _) hm1
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (fun m ↦ ?_) (hv_base.add hv_0)
        push_cast; ring_nf; linarith
      rw [← summable_nat_add_iff 1]
      exact hv_m
    have hmaj := (hdz_shift.mul_left 4).add
      (hv_shift.mul_left ((1 / 2 : ℝ) * (2 + s) * s * p.gamma ^ 2))
    rw [← summable_nat_add_iff 1] at hmaj ⊢
    refine Summable.of_nonneg_of_le (fun m ↦ div_nonneg (hh_nonneg _) (Nat.cast_nonneg _))
      (fun m ↦ ?_) hmaj
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    let dz := fastRFB_z M F p z₀ y₀ w₀ (m + 1) - fastRFB_z M F p z₀ y₀ w₀ (m + 1 - 1)
    let v := fastRFB_v M F p z₀ y₀ w₀ (m + 1)
    have htri : ‖(2 : ℝ) • dz + (s * p.gamma) • v‖ ^ 2 ≤
        8 * ‖dz‖ ^ 2 + 2 * (s * p.gamma) ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ‖(2 : ℝ) • dz + (s * p.gamma) • v‖ ≤ 2 * ‖dz‖ + (s * p.gamma) * ‖v‖ := by
        calc ‖(2 : ℝ) • dz + (s * p.gamma) • v‖
            ≤ ‖(2 : ℝ) • dz‖ + ‖(s * p.gamma) • v‖ := norm_add_le _ _
          _ = 2 * ‖dz‖ + (s * p.gamma) * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg two_pos.le,
                Real.norm_of_nonneg (mul_nonneg hs0.le p.gamma_pos.le)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hab : (2 * ‖dz‖ + (s * p.gamma) * ‖v‖) ^ 2 ≤
          2 * (2 * ‖dz‖) ^ 2 + 2 * ((s * p.gamma) * ‖v‖) ^ 2 := by
        nlinarith [sq_nonneg (2 * ‖dz‖ - (s * p.gamma) * ‖v‖)]
      linarith
    have hdiv_eq : h_s (m + 1) / ((m + 1 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) / 2) *
          (‖(2 : ℝ) • dz + (s * p.gamma) • v‖ ^ 2 +
            (2 - s) * s * p.gamma ^ 2 * ‖v‖ ^ 2) := by
      dsimp only [h_s, dz, v]; field_simp
    rw [hdiv_eq]
    have hle1 : (((m + 1 : ℕ) : ℝ) / 2) *
          (‖(2 : ℝ) • dz + (s * p.gamma) • v‖ ^ 2 + (2 - s) * s * p.gamma ^ 2 * ‖v‖ ^ 2) ≤
        (((m + 1 : ℕ) : ℝ) / 2) *
          (8 * ‖dz‖ ^ 2 + 2 * (s * p.gamma) ^ 2 * ‖v‖ ^ 2 + (2 - s) * s * p.gamma ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add htri le_rfl) (by positivity)
    have hle2 : (((m + 1 : ℕ) : ℝ) / 2) *
          (8 * ‖dz‖ ^ 2 + 2 * (s * p.gamma) ^ 2 * ‖v‖ ^ 2 +
            (2 - s) * s * p.gamma ^ 2 * ‖v‖ ^ 2) =
        4 * (((m + 1 : ℕ) : ℝ) * ‖dz‖ ^ 2) +
          (1 / 2 : ℝ) * (2 + s) * s * p.gamma ^ 2 * (((m + 1 : ℕ) : ℝ) * ‖v‖ ^ 2) := by ring
    exact hle1.trans_eq hle2
  have hh_zero : l_E - 4 * lam * l_p = 0 :=
    tendsto_zero_of_exists_tendsto_of_summable_div_nat hh_nonneg hh_lim hh_div_sum
  rw [hh_zero] at hh_lim
  have h2s_pos : 0 < (2 - s) * s * p.gamma ^ 2 :=
    mul_pos (mul_pos (by linarith) hs0) (sq_pos_of_pos p.gamma_pos)
  have hkv_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun k : ℕ ↦
        (2 - s) * s * p.gamma ^ 2 * ((k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖) ^ 2)
        atTop (𝓝 0) := by
      have h2_lim : Tendsto (fun k : ℕ ↦ 2 * h_s k) atTop (𝓝 0) := by
        simpa only [mul_zero] using hh_lim.const_mul 2
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h2_lim
      dsimp only [h_s]
      have hnn : 0 ≤ ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := sq_nonneg _
      have h1 : (2 - s) * s * p.gamma ^ 2 * ((k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖) ^ 2 =
          2 * (((k : ℝ) ^ 2 / 2) *
            ((2 - s) * s * p.gamma ^ 2 * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2)) := by ring
      rw [h1]
      nlinarith [sq_nonneg (k : ℝ)]
    have hsq_only : Tendsto (fun k : ℕ ↦ ((k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖) ^ 2)
        atTop (𝓝 0) := by
      have h1 := hsq_zero.const_mul ((2 - s) * s * p.gamma ^ 2)⁻¹
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ h2s_pos.ne', one_mul]
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_only
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun k ↦ Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))
  have hk_comb_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) *
        ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖) ^ 2) atTop (𝓝 0) := by
      have h2_lim : Tendsto (fun k : ℕ ↦ 2 * h_s k) atTop (𝓝 0) := by
        simpa only [mul_zero] using hh_lim.const_mul 2
      refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) h2_lim
      dsimp only [h_s]
      have hnn : 0 ≤ (2 - s) * s * p.gamma ^ 2 * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := by positivity
      have h1 : ((k : ℝ) *
            ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
              (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖) ^ 2 =
          2 * (((k : ℝ) ^ 2 / 2) * ‖(2 : ℝ) •
            (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
            (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2) := by ring
      rw [h1]
      nlinarith [sq_nonneg (k : ℝ)]
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun k ↦ Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))
  have hk_dz_zero : Tendsto (fun k : ℕ ↦
      (k : ℝ) * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) *
        ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ +
        (s * p.gamma) * ((k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        (hk_comb_zero.add (hkv_zero.const_mul (s * p.gamma))).const_mul (1 / 2 : ℝ)
    refine squeeze_zero (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) (fun k ↦ ?_) hbound
    have htri : 2 * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ≤
        ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
          (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ +
        (s * p.gamma) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ := by
      have hid : (2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) =
          ((2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
            (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k) -
          (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k := by abel
      have hnorm : ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1))‖ =
          2 * ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg two_pos.le]
      conv_lhs => rw [← hnorm, hid]
      calc ‖((2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
              (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k) -
            (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖
          ≤ ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
              (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ +
            ‖(s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ := norm_sub_le _ _
        _ = ‖(2 : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
              (s * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k‖ +
            (s * p.gamma) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs0.le p.gamma_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg k)
    linarith
  have hdv_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖) atTop (𝓝 0) := by
    have hdv_base := fastRFB_tendsto_mul_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hdv
    have hdv_succ : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖) atTop (𝓝 0) := by
      have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      have hmul := hratio.mul hdv_base
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hdv_succ.congr fun k ↦ by simp only [Nat.add_sub_cancel]
  have hk_res_zero : Tendsto (fun k : ℕ ↦
      (k : ℝ) * ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦
        (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ +
          (k : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ k‖) atTop (𝓝 0) := by
      simpa only [add_zero] using hdv_zero.add hkv_zero
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) ?_ hbound
    filter_upwards [eventually_ge_atTop 2] with k hk
    rcases k with _ | _ | m
    · exact absurd hk (by omega)
    · exact absurd hk (by omega)
    · have h1 : fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) =
          (fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) -
            fastRFB_v M F p z₀ y₀ w₀ (m + 2)) + fastRFB_v M F p z₀ y₀ w₀ (m + 2) := by abel
      have hlip := fastRFB_lip_bound M p hF_lip z₀ y₀ w₀ (Nat.le_add_left 1 m)
      have htri : ‖fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2))‖ ≤
          ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2) - fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ +
            ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ := by
        calc ‖fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2))‖
            ≤ ‖fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) -
                  fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ +
                ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ := by
              simpa only [← h1] using norm_add_le
                (fastRFB_xi M F p z₀ y₀ w₀ (m + 2) + F (fastRFB_z M F p z₀ y₀ w₀ (m + 2)) -
                  fastRFB_v M F p z₀ y₀ w₀ (m + 2)) (fastRFB_v M F p z₀ y₀ w₀ (m + 2))
          _ ≤ ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2) - fastRFB_v M F p z₀ y₀ w₀ (m + 1)‖ +
                ‖fastRFB_v M F p z₀ y₀ w₀ (m + 2)‖ := add_le_add hlip le_rfl
      rw [show m + 2 - 1 = m + 1 from rfl]
      have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (m + 2))
      linarith
  have hk_inn_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      |⟪fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k),
        fastRFB_z M F p z₀ y₀ w₀ k - zStar⟫_ℝ|) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ C₃ * ((k : ℝ) *
        ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hk_res_zero.const_mul C₃
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)) ?_ hbound
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hcs := abs_real_inner_le_norm
      (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k))
      (fastRFB_z M F p z₀ y₀ w₀ k - zStar)
    calc (k : ℝ) * |⟪fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k),
          fastRFB_z M F p z₀ y₀ w₀ k - zStar⟫_ℝ|
        ≤ (k : ℝ) * (‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖ *
            ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖) :=
          mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg k)
      _ ≤ (k : ℝ) * (‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖ * C₃) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₃ k hk) (norm_nonneg _))
            (Nat.cast_nonneg k)
      _ = C₃ * ((k : ℝ) * ‖fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_z M F p z₀ y₀ w₀ k)‖) := by
          ring
  have hk_rtan_zero : Tendsto (fun k : ℕ ↦
      (k : ℝ) * tangentResidual M F (fastRFB_z M F p z₀ y₀ w₀ k)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦
        mul_nonneg (Nat.cast_nonneg k) (tangentResidual_nonneg _ _ _))
      ?_ hk_res_zero
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hle := tangentResidual_le_norm_of_mem (F := F) (fastRFB_xi_mem hM F p z₀ y₀ w₀ hk)
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
  have hk_rfix_zero : Tendsto (fun k : ℕ ↦
      (k : ℝ) * fixedPointResidual M F p.gamma (fastRFB_z M F p z₀ y₀ w₀ k)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ p.gamma *
        ((k : ℝ) * tangentResidual M F (fastRFB_z M F p z₀ y₀ w₀ k))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hk_rtan_zero.const_mul p.gamma
    refine squeeze_zero' (Eventually.of_forall fun k ↦
        mul_nonneg (Nat.cast_nonneg k) (fixedPointResidual_nonneg _ _ _ _))
      ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hne : (M (fastRFB_z M F p z₀ y₀ w₀ k)).Nonempty :=
      ⟨fastRFB_xi M F p z₀ y₀ w₀ k, fastRFB_xi_mem hM F p z₀ y₀ w₀ hk⟩
    have hle := fixedPointResidual_le_mul_tangentResidual hM F p.gamma_pos hne
    have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
    linarith
  have ho_rtan : (fun k : ℕ ↦ tangentResidual M F (fastRFB_z M F p z₀ y₀ w₀ k)) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    isLittleO_real_inv_of_tendsto_mul_zero
      (hk_rtan_zero.congr fun k ↦ by rw [abs_of_nonneg (tangentResidual_nonneg _ _ _)])
  have ho_rfix : (fun k : ℕ ↦ fixedPointResidual M F p.gamma (fastRFB_z M F p z₀ y₀ w₀ k))
      =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    isLittleO_real_inv_of_tendsto_mul_zero
      (hk_rfix_zero.congr fun k ↦ by rw [abs_of_nonneg (fixedPointResidual_nonneg _ _ _ _)])
  exact ⟨isLittleO_inv_of_tendsto_mul_zero hk_dz_zero,
    isLittleO_inv_of_tendsto_mul_zero hk_res_zero,
    isLittleO_real_inv_of_tendsto_mul_zero hk_inn_zero,
    ho_rtan,
    ho_rfix⟩

end WeakAndRates

section Witnesses

/-- Non-vacuity benchmark on `ℝ`: for `M = ofFun id`, `F = id`, and default parameters, `0` is a
zero of `M + F`, the iterates converge weakly to `0`, and all `o(1/k)` rates hold. -/
theorem fastRFB_convergence_witness_real :
    let M := MonotoneOperator.ofFun (id : ℝ → ℝ)
    let F : ℝ → ℝ := id
    let p : FastRFBParams := default
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)) ∧
      (∃ zStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)),
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ ℝ (fastRFB_z M F p 1 2 3 k))
          atTop (𝓝 (toWeakSpace ℝ ℝ zStar))) ∧
      (fun k : ℕ ↦ fixedPointResidual M F p.gamma (fastRFB_z M F p 1 2 3 k)) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  let M := MonotoneOperator.ofFun (id : ℝ → ℝ)
  let F : ℝ → ℝ := id
  let p : FastRFBParams := default
  have hM : MonotoneOperator.IsMaximalMonotone M := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hF_mono : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F) :=
    MonotoneOperator.isSetMonotone_ofFun_id
  have hF_lip : ∀ x y : ℝ, ‖F x - F y‖ ≤ p.L * ‖x - y‖ := fun x y ↦ by
    have hL : p.L = 1 := rfl
    rw [hL, one_mul]; rfl
  have hz0 : (0 : ℝ) ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, rfl, 0, rfl, zero_add 0⟩
  exact ⟨hz0, fastRFB_tendsto_toWeakSpace M p hM hF_mono hF_lip 1 2 3 ⟨0, hz0⟩,
    (fastRFB_littleO_rates M p hM hF_mono hF_lip 1 2 3 hz0).2.2.2.2⟩

end Witnesses

end Papers.arxiv_2412_11505

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.CuttingPlane
public import Papers.arxiv_2412_00585.SaddlePointBasic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Jensen

/-!
# Proximal Bundle Method for Saddle-Point Problems (PB-SPP)

Formalizes the Proximal Bundle method for convex-concave nonsmooth composite saddle-point problems
(PB-SPP), its inner PDCP cycle convergence rates, outer descent inequalities, ergodic primal-dual
gap rate with diminishing proximal parameters `\lambda_k = \lambda_1 / \sqrt{k}`, total
inner-iteration complexity `O((M D / \bar\varepsilon)^{5/2})`, and IPPF instance inclusion.

## Main declarations

* `Papers.arxiv_2412_00585.IsPbSppRun`, `pbSppRun_isIppfStep`: Algorithm PB-SPP execution trace
  and IPPF instance certificate.
* `Papers.arxiv_2412_00585.pbSpp_inner_gap_x_le`, `pbSpp_inner_gap_y_le`,
  `pbSpp_inner_sufficiency`: inner PDCP convergence rates.
* `Papers.arxiv_2412_00585.pbSpp_outer_x_le`, `pbSpp_outer_y_le`, `pbSpp_outer_comb_le`:
  decoupled and combined outer descent inequalities.
* `Papers.arxiv_2412_00585.pbSpp_sum_gap_le`, `pbSpp_primalDual_gap_le`,
  `pbSpp_outer_complexity`, `pbSpp_total_complexity`: ergodic gap rate and
  `O((M D / \bar\varepsilon)^{5/2})` total complexity.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`): `\label{alg:PB-SPP}`, `\label{prop:PB-SPP-IPPF}`.

## Formalization Notes

* As recorded in `SaddlePointBasic.lean`, the IPPF tolerance in `\label{prop:PB-SPP-IPPF}` is
  `\delta_k = \lambda_k \bar\varepsilon` (repairing the missing factor of `2` in
  `\lambda_k \bar\varepsilon / 2`).
-/

public section

noncomputable section

open Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma toLp_sub_norm_sq {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (a u : H₁) (b v : H₂) :
    ‖WithLp.toLp 2 (a, b) - WithLp.toLp 2 (u, v)‖ ^ 2 = ‖a - u‖ ^ 2 + ‖b - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, real_inner_self_eq_norm_sq]

private lemma pdcp_real_gap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} {h : H → EReal} {g' : H → H} {M D lam : ℝ} {x₀ : H}
    {Γ : ℕ → H → EReal} {x tx s : ℕ → H} (hh : IsClosedConvex h) (hM : 0 < M)
    (hg_lin : ∀ u v, h u ≠ ⊤ → h v ≠ ⊤ → g u - (g v + ⟪g' v, u - v⟫) ≤ 2 * M * ‖u - v‖)
    (hdiam : ∀ u v, h u ≠ ⊤ → h v ≠ ⊤ → ‖u - v‖ ≤ D)
    (hr : IsPdcpRun (fun u ↦ (g u : EReal)) h g' lam x₀ pdcpWeight Γ x tx s)
    {l : ℕ} (hl : 1 ≤ l) :
    pdcpGap (fun u ↦ (g u : EReal)) h lam x₀ (Γ l) (x l) (tx l) ≤
      4 * M * D / ((l : ℝ) * ((l : ℝ) + 1)) + 16 * lam * M ^ 2 / ((l : ℝ) + 1) := by
  have hlam : 0 < lam := hr.lam_pos
  have hstep : ∀ {j : ℕ}, 1 ≤ j →
      triWeight j * (pdcpModelVal (Γ j) h lam x₀ (x j)).toReal +
        ((j : ℝ) + 1) * (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x (j + 1))).toReal -
        8 * lam * M ^ 2 ≤
      triWeight (j + 1) * (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal := by
    intro j hj
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hx_j : h (x j) ≠ ⊤ := hr.h_x_ne_top hj
    have hx_next : h (x (j + 1)) ≠ ⊤ := hr.h_x_ne_top hj1
    obtain ⟨Γbar, hΓbar_cc, hΓbar_le, hcomb, _, hquad⟩ :=
      gbm_quad_growth hh (fun _ _ ↦ EReal.coe_ne_top _) hx_j (hr.gbmStep hj)
    have hΓbar_top : Γbar (x (j + 1)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hΓbar_le _)
    have hΓ1_top : Γ (j + 1) (x (j + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hr.Γ_le_f hj1 _)
    set pr := (proxRegularizer h lam x₀ (x (j + 1))).toReal
    set gb := (Γbar (x (j + 1))).toReal
    set ell := linearization (fun u ↦ (g u : EReal)) g' (x j) (x (j + 1)) with hell_def
    have hcomb_real : pdcpWeight j * gb + (1 - pdcpWeight j) * ell ≤
        (Γ (j + 1) (x (j + 1))).toReal := by
      have hc := hcomb (x (j + 1))
      rwa [← EReal.coe_toReal hΓbar_top (hΓbar_cc.ne_bot _), erealLinearization_def,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_toReal hΓ1_top ((hr.closedConvex_Γ hj1).ne_bot _), EReal.coe_le_coe_iff] at hc
    have hm_next := toReal_pdcpModelVal ((hr.closedConvex_Γ hj1).ne_bot _) hΓ1_top
      (hh.ne_bot _) hx_next (lam := lam) (x₀ := x₀)
    have hbar_next : (Γbar (x (j + 1)) + proxRegularizer h lam x₀ (x (j + 1))).toReal = gb + pr :=
      EReal.toReal_add hΓbar_top (hΓbar_cc.ne_bot _)
        ((proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hx_next)
        (proxRegularizer_ne_bot (hh.ne_bot _) lam x₀)
    have hlhs : triWeight (j + 1) * (pdcpWeight j * (gb + pr) + (1 - pdcpWeight j) * (ell + pr)) =
        triWeight j * (gb + pr) + ((j : ℝ) + 1) * (ell + pr) := by
      rw [mul_add, ← mul_assoc, triWeight_succ_mul_pdcpWeight, ← mul_assoc,
        triWeight_succ_mul_one_sub_pdcpWeight]
    have hscaled : triWeight j * (gb + pr) + ((j : ℝ) + 1) * (ell + pr) ≤
        triWeight (j + 1) * (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal := by
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : pdcpWeight j * (gb + pr) + (1 - pdcpWeight j) * (ell + pr) ≤
          (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal)
        (le_of_lt (triWeight_pos hj1))]
    have hq := hquad (x (j + 1)) hx_next; rw [hbar_next] at hq
    have hq_mul : triWeight j * (pdcpModelVal (Γ j) h lam x₀ (x j)).toReal +
        triWeight j / (2 * lam) * ‖x (j + 1) - x j‖ ^ 2 ≤ triWeight j * (gb + pr) := by
      have hrew : triWeight j * (‖x (j + 1) - x j‖ ^ 2 / (2 * lam)) =
          triWeight j / (2 * lam) * ‖x (j + 1) - x j‖ ^ 2 := by ring
      linarith [mul_le_mul_of_nonneg_left hq (le_of_lt (triWeight_pos hj))]
    have hlin_mul : ((j : ℝ) + 1) *
          (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x (j + 1))).toReal -
        2 * ((j : ℝ) + 1) * M * ‖x (j + 1) - x j‖ ≤ ((j : ℝ) + 1) * (ell + pr) := by
      have hlin := hg_lin (x (j + 1)) (x j) hx_next hx_j
      have hell : ell = g (x j) + ⟪g' (x j), x (j + 1) - x j⟫ := by
        rw [hell_def, linearization_def, EReal.toReal_coe]
      have hobj : (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x (j + 1))).toReal =
          g (x (j + 1)) + pr := by
        rw [proxObjective_def, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
          ((proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hx_next)
          (proxRegularizer_ne_bot (hh.ne_bot _) lam x₀), EReal.toReal_coe]
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x (j + 1))).toReal -
          2 * M * ‖x (j + 1) - x j‖ ≤ ell + pr)
        (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    have hAj_pos : 0 < triWeight j := triWeight_pos hj
    have hyoung := mul_sub_mul_sq_le (b := triWeight j / (2 * lam)) (by positivity)
      (2 * ((j : ℝ) + 1) * M) ‖x (j + 1) - x j‖
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hsimp : (2 * ((j : ℝ) + 1) * M) ^ 2 / (4 * (triWeight j / (2 * lam))) =
        4 * lam * M ^ 2 * (((j : ℝ) + 1) / (j : ℝ)) := by
      rw [triWeight_def]
      field_simp [ne_of_gt hj_pos, ne_of_gt (by positivity : (0 : ℝ) < (j : ℝ) + 1), ne_of_gt hlam]
      ring
    have hratio : ((j : ℝ) + 1) / (j : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hconst : (2 * ((j : ℝ) + 1) * M) ^ 2 / (4 * (triWeight j / (2 * lam))) ≤
        8 * lam * M ^ 2 := by
      have hc_nn : 0 ≤ 4 * lam * M ^ 2 := by positivity
      rw [hsimp]; nlinarith
    linarith
  have ht1 : pdcpGap (fun u ↦ (g u : EReal)) h lam x₀ (Γ 1) (x 1) (tx 1) ≤ 2 * M * D := by
    have hx1 : h (x 1) ≠ ⊤ := hr.h_x_ne_top le_rfl
    have hobj : (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x 1)).toReal =
        g (x 1) + (proxRegularizer h lam x₀ (x 1)).toReal := by
      rw [proxObjective_def, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        ((proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hx1)
        (proxRegularizer_ne_bot (hh.ne_bot _) lam x₀), EReal.toReal_coe]
    rw [pdcpGap_def, hr.tx_one, hr.Γ_one, hobj,
      toReal_pdcpModelVal (erealLinearization_ne_bot _ _ _ _) (erealLinearization_ne_top _ _ _ _)
        (hh.ne_bot _) hx1,
      toReal_erealLinearization, linearization_def, EReal.toReal_coe]
    nlinarith [hg_lin (x 1) x₀ hx1 hr.h_x₀_ne_top, hdiam (x 1) x₀ hx1 hr.h_x₀_ne_top]
  have htri : triWeight l * pdcpGap (fun u ↦ (g u : EReal)) h lam x₀ (Γ l) (x l) (tx l) ≤
      triWeight 1 * pdcpGap (fun u ↦ (g u : EReal)) h lam x₀ (Γ 1) (x 1) (tx 1) +
        8 * lam * M ^ 2 * ((l : ℝ) - 1) := by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have htx_step := mul_le_mul_of_nonneg_left (hr.tx_ineq hk)
        (le_of_lt (triWeight_pos (Nat.succ_pos k)))
      have htx_rew : triWeight (k + 1) *
            (pdcpWeight k * (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (tx k)).toReal +
              (1 - pdcpWeight k) *
                (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x (k + 1))).toReal) =
          triWeight k * (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (tx k)).toReal +
            ((k : ℝ) + 1) *
              (proxObjective (fun u ↦ (g u : EReal)) h lam x₀ (x (k + 1))).toReal := by
        rw [mul_add, ← mul_assoc, triWeight_succ_mul_pdcpWeight, ← mul_assoc,
          triWeight_succ_mul_one_sub_pdcpWeight]
      have hrec := hstep hk
      rw [pdcpGap_def, mul_sub]; rw [pdcpGap_def, mul_sub] at ih; push_cast; linarith
  rw [triWeight_one, one_mul] at htri
  have hc8 : 0 ≤ 8 * lam * M ^ 2 := by positivity
  have hle : triWeight l * pdcpGap (fun u ↦ (g u : EReal)) h lam x₀ (Γ l) (x l) (tx l) ≤
      2 * M * D + 8 * lam * M ^ 2 * (l : ℝ) := by nlinarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hdiv := (le_div_iff₀' (triWeight_pos hl)).mpr hle
  have hrhs : (2 * M * D + 8 * lam * M ^ 2 * (l : ℝ)) / triWeight l =
      4 * M * D / ((l : ℝ) * ((l : ℝ) + 1)) + 16 * lam * M ^ 2 / ((l : ℝ) + 1) := by
    rw [triWeight_def]; field_simp [ne_of_gt hl_pos,
      ne_of_gt (by positivity : (0 : ℝ) < (l : ℝ) + 1)]; ring
  linarith

private lemma pbSpp_outer_one_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} {h Γ : H → EReal} {lam εbar : ℝ} {x_prev x_curr tx u : H}
    (hh : IsClosedConvex h) (hΓ : IsClosedConvex Γ) (hlam : 0 < lam)
    (hx_curr : h x_curr ≠ ⊤) (hu : h u ≠ ⊤) (hΓ_le : ∀ z, h z ≠ ⊤ → Γ z ≤ (g z : EReal))
    (hmin : ∀ z, Γ x_curr + proxRegularizer h lam x_prev x_curr ≤
      Γ z + proxRegularizer h lam x_prev z)
    (val : ℝ) (hgap : val + ‖tx - x_prev‖ ^ 2 / (2 * lam) -
      (Γ x_curr + proxRegularizer h lam x_prev x_curr).toReal ≤ εbar / 4) :
    val - (g u + (h u).toReal) ≤
      εbar / 4 + ‖u - x_prev‖ ^ 2 / (2 * lam) - ‖u - x_curr‖ ^ 2 / (2 * lam) -
        ‖tx - x_prev‖ ^ 2 / (2 * lam) := by
  have hΓ_curr : Γ x_curr ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hΓ_le x_curr hx_curr)
  have hΓ_u : Γ u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hΓ_le u hu)
  have hqg := toReal_add_proxRegularizer_quad_growth hΓ.ne_bot hh.ne_bot
    hΓ.convex_epigraph hh.convex_epigraph hlam hΓ_curr hx_curr hmin hΓ_u hu
  have hΓ_u_le : (Γ u).toReal ≤ g u := by
    have h1 := hΓ_le u hu; rwa [← EReal.coe_toReal hΓ_u (hΓ.ne_bot u), EReal.coe_le_coe_iff] at h1
  have hm := EReal.toReal_add hΓ_curr (hΓ.ne_bot x_curr)
    ((proxRegularizer_ne_top_iff (hh.ne_bot x_curr) lam x_prev).mpr hx_curr)
    (proxRegularizer_ne_bot (hh.ne_bot x_curr) lam x_prev)
  rw [toReal_proxRegularizer (hh.ne_bot u) hu] at hqg; linarith

private lemma telescoping_inv_lam_le (a : ℕ → ℝ) {lam : ℕ → ℝ} {lam₁ B : ℝ}
    (hlam₁ : 0 < lam₁) (hlam : ∀ i ≥ 1, lam i = lam₁ / Real.sqrt (i : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (ha_le : ∀ i ≤ k, a i ≤ B) :
    ∑ i ∈ Finset.Icc 1 k, (a (i - 1) - a i) / (2 * lam i) ≤
      B / (2 * lam k) - a k / (2 * lam k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    have hlam1_pos : 0 < lam 1 := by rw [hlam 1 le_rfl]; simp [hlam₁]
    rw [hIcc, Finset.sum_singleton, Nat.sub_self, sub_div]
    linarith [div_le_div_of_nonneg_right (ha_le 0 (by omega)) (by positivity : 0 ≤ 2 * lam 1)]
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
    have hprev := ih (fun i hi ↦ ha_le i (le_trans hi (Nat.le_succ m)))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlam_m : 0 < lam m := by rw [hlam m hm]; positivity
    have hlam_m1 : 0 < lam (m + 1) := by rw [hlam (m + 1) (Nat.succ_pos m)]; positivity
    have hlam_le : lam (m + 1) ≤ lam m := by
      rw [hlam (m + 1) (Nat.succ_pos m), hlam m hm]
      exact div_le_div_of_nonneg_left (le_of_lt hlam₁) (Real.sqrt_pos.mpr hm_pos)
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))
    have hdiff_nonneg : 0 ≤ 1 / (2 * lam (m + 1)) - 1 / (2 * lam m) := by
      linarith [one_div_le_one_div_of_le (by positivity : 0 < 2 * lam (m + 1))
        (by linarith : 2 * lam (m + 1) ≤ 2 * lam m)]
    have hmul := mul_le_mul_of_nonneg_right (ha_le m (Nat.le_succ m)) hdiff_nonneg
    have hsub : (a (m + 1 - 1) - a (m + 1)) / (2 * lam (m + 1)) =
        a m / (2 * lam (m + 1)) - a (m + 1) / (2 * lam (m + 1)) := by
      rw [Nat.add_sub_cancel, sub_div]
    have hrew1 : a m * (1 / (2 * lam (m + 1)) - 1 / (2 * lam m)) =
        a m / (2 * lam (m + 1)) - a m / (2 * lam m) := by ring
    have hrew2 : B * (1 / (2 * lam (m + 1)) - 1 / (2 * lam m)) =
        B / (2 * lam (m + 1)) - B / (2 * lam m) := by ring
    linarith

section PbSpp

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Execution trace of Algorithm PB-SPP (`alg:PB-SPP`, eqs. `eq:xk-spp`, `eq:yk-spp`,
`ineq:cvx`, `ineq:spp-accuracy`). -/
def IsPbSppRun (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (lam : ℕ → ℝ) (εbar : ℝ) (x₀ : H₁) (y₀ : H₂)
    (Γx : ℕ → H₁ → EReal) (negΓy : ℕ → H₂ → EReal)
    (x tx : ℕ → H₁) (y ty : ℕ → H₂) : Prop :=
  0 < εbar ∧ h₁ x₀ ≠ ⊤ ∧ h₂ y₀ ≠ ⊤ ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
    ∀ k ≥ 1, 0 < lam k ∧ IsClosedConvex (Γx k) ∧ IsClosedConvex (negΓy k) ∧
      (∀ u, h₁ u ≠ ⊤ → Γx k u ≤ (f u (y (k - 1)) : EReal)) ∧
      (∀ v, h₂ v ≠ ⊤ → negΓy k v ≤ ((-f (x (k - 1)) v : ℝ) : EReal)) ∧
      h₁ (x k) ≠ ⊤ ∧ h₂ (y k) ≠ ⊤ ∧ h₁ (tx k) ≠ ⊤ ∧ h₂ (ty k) ≠ ⊤ ∧
      (∀ u, Γx k (x k) + proxRegularizer h₁ (lam k) (x (k - 1)) (x k) ≤
        Γx k u + proxRegularizer h₁ (lam k) (x (k - 1)) u) ∧
      (∀ v, negΓy k (y k) + proxRegularizer h₂ (lam k) (y (k - 1)) (y k) ≤
        negΓy k v + proxRegularizer h₂ (lam k) (y (k - 1)) v) ∧
      pbSppGapX f h₁ (Γx k) (lam k) (x (k - 1)) (x k) (tx k) (y (k - 1)) ≤ εbar / 4 ∧
      pbSppGapY f h₂ (negΓy k) (lam k) (x (k - 1)) (y (k - 1)) (y k) (ty k) ≤ εbar / 4

/-- Defining formula for `IsPbSppRun`. -/
theorem isPbSppRun_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (lam : ℕ → ℝ) (εbar : ℝ) (x₀ : H₁) (y₀ : H₂)
    (Γx : ℕ → H₁ → EReal) (negΓy : ℕ → H₂ → EReal) (x tx : ℕ → H₁) (y ty : ℕ → H₂) :
    IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty =
      (0 < εbar ∧ h₁ x₀ ≠ ⊤ ∧ h₂ y₀ ≠ ⊤ ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
        ∀ k ≥ 1, 0 < lam k ∧ IsClosedConvex (Γx k) ∧ IsClosedConvex (negΓy k) ∧
          (∀ u, h₁ u ≠ ⊤ → Γx k u ≤ (f u (y (k - 1)) : EReal)) ∧
          (∀ v, h₂ v ≠ ⊤ → negΓy k v ≤ ((-f (x (k - 1)) v : ℝ) : EReal)) ∧
          h₁ (x k) ≠ ⊤ ∧ h₂ (y k) ≠ ⊤ ∧ h₁ (tx k) ≠ ⊤ ∧ h₂ (ty k) ≠ ⊤ ∧
          (∀ u, Γx k (x k) + proxRegularizer h₁ (lam k) (x (k - 1)) (x k) ≤
            Γx k u + proxRegularizer h₁ (lam k) (x (k - 1)) u) ∧
          (∀ v, negΓy k (y k) + proxRegularizer h₂ (lam k) (y (k - 1)) (y k) ≤
            negΓy k v + proxRegularizer h₂ (lam k) (y (k - 1)) v) ∧
          pbSppGapX f h₁ (Γx k) (lam k) (x (k - 1)) (x k) (tx k) (y (k - 1)) ≤ εbar / 4 ∧
          pbSppGapY f h₂ (negΓy k) (lam k) (x (k - 1)) (y (k - 1)) (y k) (ty k) ≤ εbar / 4) := by
  rfl

section PbSppProjections

variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
variable {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
variable {Γx : ℕ → H₁ → EReal} {negΓy : ℕ → H₂ → EReal}
variable {x tx : ℕ → H₁} {y ty : ℕ → H₂}

private theorem IsPbSppRun.step (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < lam k ∧ IsClosedConvex (Γx k) ∧ IsClosedConvex (negΓy k) ∧
      (∀ u, h₁ u ≠ ⊤ → Γx k u ≤ (f u (y (k - 1)) : EReal)) ∧
      (∀ v, h₂ v ≠ ⊤ → negΓy k v ≤ ((-f (x (k - 1)) v : ℝ) : EReal)) ∧
      h₁ (x k) ≠ ⊤ ∧ h₂ (y k) ≠ ⊤ ∧ h₁ (tx k) ≠ ⊤ ∧ h₂ (ty k) ≠ ⊤ ∧
      (∀ u, Γx k (x k) + proxRegularizer h₁ (lam k) (x (k - 1)) (x k) ≤
        Γx k u + proxRegularizer h₁ (lam k) (x (k - 1)) u) ∧
      (∀ v, negΓy k (y k) + proxRegularizer h₂ (lam k) (y (k - 1)) (y k) ≤
        negΓy k v + proxRegularizer h₂ (lam k) (y (k - 1)) v) ∧
      pbSppGapX f h₁ (Γx k) (lam k) (x (k - 1)) (x k) (tx k) (y (k - 1)) ≤ εbar / 4 ∧
      pbSppGapY f h₂ (negΓy k) (lam k) (x (k - 1)) (y (k - 1)) (y k) (ty k) ≤ εbar / 4 :=
  (isPbSppRun_def f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ▸ hr).2.2.2.2.2 k hk

theorem IsPbSppRun.εbar_pos (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty) :
    0 < εbar := (isPbSppRun_def f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ▸ hr).1
theorem IsPbSppRun.h₁_x₀_ne_top (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty) :
    h₁ x₀ ≠ ⊤ := (isPbSppRun_def f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ▸ hr).2.1
theorem IsPbSppRun.h₂_y₀_ne_top (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty) :
    h₂ y₀ ≠ ⊤ := (isPbSppRun_def f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ▸ hr).2.2.1
theorem IsPbSppRun.x_zero (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty) :
    x 0 = x₀ := (isPbSppRun_def f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ▸ hr).2.2.2.1
theorem IsPbSppRun.y_zero (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty) :
    y 0 = y₀ := (isPbSppRun_def f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ▸ hr).2.2.2.2.1
theorem IsPbSppRun.lam_pos (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) : 0 < lam k := (hr.step hk).1
theorem IsPbSppRun.closedConvex_Γx (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) : IsClosedConvex (Γx k) := (hr.step hk).2.1
theorem IsPbSppRun.closedConvex_negΓy (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) : IsClosedConvex (negΓy k) := (hr.step hk).2.2.1
theorem IsPbSppRun.Γx_le (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) (u : H₁) (hu : h₁ u ≠ ⊤) : Γx k u ≤ (f u (y (k - 1)) : EReal) :=
  (hr.step hk).2.2.2.1 u hu
theorem IsPbSppRun.negΓy_le (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) (v : H₂) (hv : h₂ v ≠ ⊤) : negΓy k v ≤ ((-f (x (k - 1)) v : ℝ) : EReal) :=
  (hr.step hk).2.2.2.2.1 v hv
theorem IsPbSppRun.h₁_x_ne_top (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    (k : ℕ) : h₁ (x k) ≠ ⊤ := by
  cases k with
  | zero => rw [hr.x_zero]; exact hr.h₁_x₀_ne_top
  | succ m => exact (hr.step (Nat.succ_pos m)).2.2.2.2.2.1
theorem IsPbSppRun.h₂_y_ne_top (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    (k : ℕ) : h₂ (y k) ≠ ⊤ := by
  cases k with
  | zero => rw [hr.y_zero]; exact hr.h₂_y₀_ne_top
  | succ m => exact (hr.step (Nat.succ_pos m)).2.2.2.2.2.2.1
theorem IsPbSppRun.h₁_tx_ne_top (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) : h₁ (tx k) ≠ ⊤ := (hr.step hk).2.2.2.2.2.2.2.1
theorem IsPbSppRun.h₂_ty_ne_top (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) : h₂ (ty k) ≠ ⊤ := (hr.step hk).2.2.2.2.2.2.2.2.1
theorem IsPbSppRun.isMin_x (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) (u : H₁) :
    Γx k (x k) + proxRegularizer h₁ (lam k) (x (k - 1)) (x k) ≤
      Γx k u + proxRegularizer h₁ (lam k) (x (k - 1)) u :=
  (hr.step hk).2.2.2.2.2.2.2.2.2.1 u
theorem IsPbSppRun.isMin_y (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) (v : H₂) :
    negΓy k (y k) + proxRegularizer h₂ (lam k) (y (k - 1)) (y k) ≤
      negΓy k v + proxRegularizer h₂ (lam k) (y (k - 1)) v :=
  (hr.step hk).2.2.2.2.2.2.2.2.2.2.1 v
theorem IsPbSppRun.gapX_le (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) :
    pbSppGapX f h₁ (Γx k) (lam k) (x (k - 1)) (x k) (tx k) (y (k - 1)) ≤ εbar / 4 :=
  (hr.step hk).2.2.2.2.2.2.2.2.2.2.2.1
theorem IsPbSppRun.gapY_le (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) :
    pbSppGapY f h₂ (negΓy k) (lam k) (x (k - 1)) (y (k - 1)) (y k) (ty k) ≤ εbar / 4 :=
  (hr.step hk).2.2.2.2.2.2.2.2.2.2.2.2

/-- Every step of a PB-SPP run is an IPPF step with `\sigma = 0` and sharp tolerance
`\delta_k = \lambda_k \bar\varepsilon` (`prop:PB-SPP-IPPF`). -/
theorem pbSppRun_isIppfStep (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty) {k : ℕ} (hk : 1 ≤ k) :
    IsIppfStep f h₁ h₂ 0 (lam k)
      (pbSppEpsX f h₁ (Γx k) (lam k) (x (k - 1)) (x k) (tx k) (y (k - 1)) +
        pbSppEpsY f h₂ (negΓy k) (lam k) (x (k - 1)) (y (k - 1)) (y k) (ty k))
      (lam k * εbar) (x (k - 1)) (x k) (tx k) (y (k - 1)) (y k) (ty k) :=
  pbSppStep_isIppfStep hh₁ hh₂ (hr.closedConvex_Γx hk) (hr.closedConvex_negΓy hk)
    (hr.lam_pos hk) hr.εbar_pos (hr.h₁_x_ne_top (k - 1)) (hr.h₂_y_ne_top (k - 1))
    (hr.h₁_x_ne_top k) (hr.h₂_y_ne_top k) (hr.h₁_tx_ne_top hk) (hr.h₂_ty_ne_top hk)
    (hr.Γx_le hk) (hr.negΓy_le hk) (hr.isMin_x hk) (hr.isMin_y hk) (hr.gapX_le hk) (hr.gapY_le hk)

end PbSppProjections

section InnerConvergence

variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
variable {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D lam : ℝ}

/-- Convergence rate of the primal inner PDCP subproblem gap `t_k^x` (`prop:spp-inner`). -/
theorem pbSpp_inner_gap_x_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x_prev : H₁} {y_prev : H₂} (hy_prev : h₂ y_prev ≠ ⊤)
    {Γx : ℕ → H₁ → EReal} {xc txc sx : ℕ → H₁}
    (hr : IsPdcpRun (fun u ↦ (f u y_prev : EReal)) h₁ (fun u ↦ fx' u y_prev) lam x_prev
      pdcpWeight Γx xc txc sx) {l : ℕ} (hl : 1 ≤ l) :
    pbSppGapX f h₁ (Γx l) lam x_prev (xc l) (txc l) y_prev ≤
      4 * M * D / ((l : ℝ) * ((l : ℝ) + 1)) + 16 * lam * M ^ 2 / ((l : ℝ) + 1) := by
  have hh₁ := ho.closedConvex_h₁; have htx : h₁ (txc l) ≠ ⊤ := hr.h_tx_ne_top hl
  rw [pbSppGapX_def, toReal_sppPartialPrimal f y_prev (hh₁.ne_bot _) htx,
    ← EReal.toReal_coe (f (txc l) y_prev),
    ← toReal_proxObjective (f := fun u ↦ (f u y_prev : EReal)) (h := h₁)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hh₁.ne_bot _) htx,
    ← pdcpModelVal_def, ← pdcpGap_def]
  exact pdcp_real_gap_le hh₁ ho.M_pos
    (fun u v hu hv ↦ by simpa only [sppLinX_def] using spp_sub_linX_le ho hv hu hy_prev)
    (fun u v hu hv ↦ by
      have hsq : ‖u - v‖ ^ 2 = ‖WithLp.toLp 2 (u, y_prev) - WithLp.toLp 2 (v, y_prev)‖ ^ 2 := by
        rw [toLp_sub_norm_sq, sub_self, norm_zero]; ring
      have hle : ‖u - v‖ ≤ ‖WithLp.toLp 2 (u, y_prev) - WithLp.toLp 2 (v, y_prev)‖ := by
        nlinarith [norm_nonneg (u - v),
          norm_nonneg (WithLp.toLp 2 (u, y_prev) - WithLp.toLp 2 (v, y_prev))]
      exact hle.trans (ho.diam_le hu hv hy_prev hy_prev)) hr hl

/-- Convergence rate of the dual inner PDCP subproblem gap `t_k^y` (`prop:spp-inner`). -/
theorem pbSpp_inner_gap_y_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x_prev : H₁} {y_prev : H₂} (hx_prev : h₁ x_prev ≠ ⊤)
    {negΓy : ℕ → H₂ → EReal} {yc tyc sy : ℕ → H₂}
    (hr : IsPdcpRun (fun v ↦ ((-f x_prev v : ℝ) : EReal)) h₂ (fun v ↦ -fy' x_prev v) lam y_prev
      pdcpWeight negΓy yc tyc sy) {l : ℕ} (hl : 1 ≤ l) :
    pbSppGapY f h₂ (negΓy l) lam x_prev y_prev (yc l) (tyc l) ≤
      4 * M * D / ((l : ℝ) * ((l : ℝ) + 1)) + 16 * lam * M ^ 2 / ((l : ℝ) + 1) := by
  have hh₂ := ho.closedConvex_h₂; have hty : h₂ (tyc l) ≠ ⊤ := hr.h_tx_ne_top hl
  rw [pbSppGapY_def, toReal_sppPartialDual f x_prev (hh₂.ne_bot _) hty,
    ← EReal.toReal_coe (-f x_prev (tyc l)),
    ← toReal_proxObjective (f := fun v ↦ ((-f x_prev v : ℝ) : EReal)) (h := h₂)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hh₂.ne_bot _) hty,
    ← pdcpModelVal_def, ← pdcpGap_def]
  exact pdcp_real_gap_le hh₂ ho.M_pos
    (fun u v hu hv ↦ by
      have hlin := spp_linY_sub_le ho hx_prev hv hu
      rw [sppLinY_def] at hlin; rw [inner_neg_left]; linarith)
    (fun u v hu hv ↦ by
      have hsq : ‖u - v‖ ^ 2 = ‖WithLp.toLp 2 (x_prev, u) - WithLp.toLp 2 (x_prev, v)‖ ^ 2 := by
        rw [toLp_sub_norm_sq, sub_self, norm_zero]; ring
      have hle : ‖u - v‖ ≤ ‖WithLp.toLp 2 (x_prev, u) - WithLp.toLp 2 (x_prev, v)‖ := by
        nlinarith [norm_nonneg (u - v),
          norm_nonneg (WithLp.toLp 2 (x_prev, u) - WithLp.toLp 2 (x_prev, v))]
      exact hle.trans (ho.diam_le hx_prev hx_prev hu hv)) hr hl

omit [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] in
/-- Sufficient inner cycle length to enforce the `\bar\varepsilon / 4` accuracy criterion
(`ineq:spp-accuracy`). -/
theorem pbSpp_inner_sufficiency {εbar : ℝ}
    (hM : 0 < M) (hD : 0 < D) (hlam : 0 < lam) (hεbar : 0 < εbar) {l : ℕ} (hl : 1 ≤ l)
    (hl_ge : Real.sqrt (32 * M * D / εbar) + 128 * lam * M ^ 2 / εbar ≤ (l : ℝ)) :
    4 * M * D / ((l : ℝ) * ((l : ℝ) + 1)) + 16 * lam * M ^ 2 / ((l : ℝ) + 1) ≤ εbar / 4 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hlin_nn : 0 ≤ 128 * lam * M ^ 2 / εbar := by positivity
  have hsqrt_le : Real.sqrt (32 * M * D / εbar) ≤ (l : ℝ) := by linarith
  have hsq : 32 * M * D / εbar ≤ (l : ℝ) ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at h1
  have hterm1 : 4 * M * D / ((l : ℝ) * ((l : ℝ) + 1)) ≤ εbar / 8 := by
    rw [div_le_iff₀ (mul_pos hl_pos hl1_pos)]; nlinarith [(div_le_iff₀ hεbar).mp hsq]
  have hlin_le : 128 * lam * M ^ 2 / εbar ≤ (l : ℝ) := by
    linarith [Real.sqrt_nonneg (32 * M * D / εbar)]
  have hterm2 : 16 * lam * M ^ 2 / ((l : ℝ) + 1) ≤ εbar / 8 := by
    rw [div_le_iff₀ hl1_pos]; nlinarith [(div_le_iff₀ hεbar).mp hlin_le]
  linarith

end InnerConvergence

section OuterAnalysis

variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
variable {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D : ℝ}
variable {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
variable {Γx : ℕ → H₁ → EReal} {negΓy : ℕ → H₂ → EReal}
variable {x tx : ℕ → H₁} {y ty : ℕ → H₂}

/-- Primal outer descent inequality (`lem:spp-outer`, `ineq:p`). -/
theorem pbSpp_outer_x_le (hh₁ : IsClosedConvex h₁)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) {u : H₁} (hu : h₁ u ≠ ⊤) :
    (sppPartialPrimal f h₁ (y (k - 1)) (tx k)).toReal -
        (sppPartialPrimal f h₁ (y (k - 1)) u).toReal ≤
      εbar / 4 + ‖u - x (k - 1)‖ ^ 2 / (2 * lam k) -
        ‖u - x k‖ ^ 2 / (2 * lam k) - ‖tx k - x (k - 1)‖ ^ 2 / (2 * lam k) := by
  have hgap := hr.gapX_le hk; rw [pbSppGapX_def] at hgap
  rw [toReal_sppPartialPrimal f (y (k - 1)) (hh₁.ne_bot u) hu]
  exact pbSpp_outer_one_le hh₁ (hr.closedConvex_Γx hk) (hr.lam_pos hk) (hr.h₁_x_ne_top k) hu
    (hr.Γx_le hk) (hr.isMin_x hk) (sppPartialPrimal f h₁ (y (k - 1)) (tx k)).toReal hgap

/-- Dual outer descent inequality (`lem:spp-outer`, `ineq:d`). -/
theorem pbSpp_outer_y_le (hh₂ : IsClosedConvex h₂)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) {v : H₂} (hv : h₂ v ≠ ⊤) :
    (sppPartialDual f h₂ (x (k - 1)) (ty k)).toReal -
        (sppPartialDual f h₂ (x (k - 1)) v).toReal ≤
      εbar / 4 + ‖v - y (k - 1)‖ ^ 2 / (2 * lam k) -
        ‖v - y k‖ ^ 2 / (2 * lam k) - ‖ty k - y (k - 1)‖ ^ 2 / (2 * lam k) := by
  have hgap := hr.gapY_le hk; rw [pbSppGapY_def] at hgap
  rw [toReal_sppPartialDual f (x (k - 1)) (hh₂.ne_bot v) hv]
  exact pbSpp_outer_one_le hh₂ (hr.closedConvex_negΓy hk) (hr.lam_pos hk) (hr.h₂_y_ne_top k) hv
    (hr.negΓy_le hk) (hr.isMin_y hk) (sppPartialDual f h₂ (x (k - 1)) (ty k)).toReal hgap

/-- Combined primal-dual outer descent inequality (`lem:spp-outer-comb`,
`ineq:spp-outer-comb`). -/
theorem pbSpp_outer_comb_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {k : ℕ} (hk : 1 ≤ k) {u : H₁} {v : H₂} (hu : h₁ u ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    sppObj f h₁ h₂ (tx k) v - sppObj f h₁ h₂ u (ty k) ≤
      εbar / 2 +
        ‖WithLp.toLp 2 (x (k - 1), y (k - 1)) - WithLp.toLp 2 (u, v)‖ ^ 2 / (2 * lam k) -
        ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (u, v)‖ ^ 2 / (2 * lam k) +
        4 * lam k * M ^ 2 := by
  have hh₁ := ho.closedConvex_h₁; have hh₂ := ho.closedConvex_h₂
  have hx_prev := hr.h₁_x_ne_top (k - 1); have hy_prev := hr.h₂_y_ne_top (k - 1)
  have htx := hr.h₁_tx_ne_top hk; have hty := hr.h₂_ty_ne_top hk
  have hpx := pbSpp_outer_x_le hh₁ hr hk hu; have hpy := pbSpp_outer_y_le hh₂ hr hk hv
  rw [toReal_sppPartialPrimal f (y (k - 1)) (hh₁.ne_bot _) htx,
    toReal_sppPartialPrimal f (y (k - 1)) (hh₁.ne_bot _) hu] at hpx
  rw [toReal_sppPartialDual f (x (k - 1)) (hh₂.ne_bot _) hty,
    toReal_sppPartialDual f (x (k - 1)) (hh₂.ne_bot _) hv] at hpy
  have hly1 := (abs_le.mp (spp_lipschitz_y ho hu hy_prev hty)).1
  have hly2 := (abs_le.mp (spp_lipschitz_y ho htx hy_prev hty)).2
  have hlx1 := (abs_le.mp (abs_spp_sub_x_le ho hx_prev htx hv)).2
  have hlx2 := (abs_le.mp (abs_spp_sub_x_le ho hx_prev htx hty)).1
  have hq1 := two_mul_sub_sq_div_le (hr.lam_pos hk) M ‖tx k - x (k - 1)‖
  have hq2 := two_mul_sub_sq_div_le (hr.lam_pos hk) M ‖ty k - y (k - 1)‖
  have hnorm_prev : ‖WithLp.toLp 2 (x (k - 1), y (k - 1)) - WithLp.toLp 2 (u, v)‖ ^ 2 =
      ‖u - x (k - 1)‖ ^ 2 + ‖v - y (k - 1)‖ ^ 2 := by
    rw [toLp_sub_norm_sq, norm_sub_rev (x (k - 1)) u, norm_sub_rev (y (k - 1)) v]
  have hnorm_curr : ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (u, v)‖ ^ 2 =
      ‖u - x k‖ ^ 2 + ‖v - y k‖ ^ 2 := by
    rw [toLp_sub_norm_sq, norm_sub_rev (x k) u, norm_sub_rev (y k) v]
  rw [sppObj_def, sppObj_def, hnorm_prev, hnorm_curr, add_div, add_div]; linarith

/-- Pointwise ergodic saddle-point gap bound for PB-SPP with `\lambda_i = \lambda_1 / \sqrt{i}`
(`prop:pb-spp`, `ineq:spp-sum`, `ineq:tele`). -/
theorem pbSpp_sum_gap_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam : ∀ i ≥ 1, lam i = lam₁ / Real.sqrt (i : ℝ))
    {k : ℕ} (hk : 1 ≤ k) {u : H₁} {v : H₂} (hu : h₁ u ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    sppObj f h₁ h₂ (avgIcc tx k) v - sppObj f h₁ h₂ u (avgIcc ty k) ≤
      εbar / 2 + 8 * lam₁ * M ^ 2 / Real.sqrt (k : ℝ) + D ^ 2 / (2 * lam₁ * Real.sqrt (k : ℝ)) := by
  have hh₁ := ho.closedConvex_h₁; have hh₂ := ho.closedConvex_h₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (ne_of_gt hk_pos)]
  have htx_dom : ∀ i ∈ Finset.Icc 1 k, h₁ (tx i) ≠ ⊤ := fun i hi ↦
    hr.h₁_tx_ne_top (Finset.mem_Icc.mp hi).1
  have hty_dom : ∀ i ∈ Finset.Icc 1 k, h₂ (ty i) ≠ ⊤ := fun i hi ↦
    hr.h₂_ty_ne_top (Finset.mem_Icc.mp hi).1
  have hfx_avg : f (avgIcc tx k) v ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, f (tx i) v := by
    have hj := (ho.convexOn_x hv).map_sum_le (t := Finset.Icc 1 k) (w := fun _ ↦ (k : ℝ)⁻¹)
      (p := tx) (fun _ _ ↦ by positivity) hsum_w htx_dom
    rw [avgIcc_def, Finset.smul_sum]; simpa [Finset.mul_sum, smul_eq_mul] using hj
  have hfy_avg : (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, f u (ty i) ≤ f u (avgIcc ty k) := by
    have hj := (ho.concaveOn_y hu).le_map_sum (t := Finset.Icc 1 k) (w := fun _ ↦ (k : ℝ)⁻¹)
      (p := ty) (fun _ _ ↦ by positivity) hsum_w hty_dom
    rw [avgIcc_def, Finset.smul_sum]; simpa [Finset.mul_sum, smul_eq_mul] using hj
  have hh1_avg := (toReal_avgIcc_le hh₁.ne_bot hh₁.convex_epigraph hk htx_dom).2
  have hh2_avg := (toReal_avgIcc_le hh₂.ne_bot hh₂.convex_epigraph hk hty_dom).2
  have hjensen : sppObj f h₁ h₂ (avgIcc tx k) v - sppObj f h₁ h₂ u (avgIcc ty k) ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, (sppObj f h₁ h₂ (tx i) v - sppObj f h₁ h₂ u (ty i)) := by
    have hc1 : ∑ _i ∈ Finset.Icc 1 k, (h₁ u).toReal = (k : ℝ) * (h₁ u).toReal := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hc2 : ∑ _i ∈ Finset.Icc 1 k, (h₂ v).toReal = (k : ℝ) * (h₂ v).toReal := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsplit : ∑ i ∈ Finset.Icc 1 k, (sppObj f h₁ h₂ (tx i) v - sppObj f h₁ h₂ u (ty i)) =
        (∑ i ∈ Finset.Icc 1 k, f (tx i) v) - (∑ i ∈ Finset.Icc 1 k, f u (ty i)) +
          (∑ i ∈ Finset.Icc 1 k, (h₁ (tx i)).toReal) + (∑ i ∈ Finset.Icc 1 k, (h₂ (ty i)).toReal) -
          (k : ℝ) * (h₁ u).toReal - (k : ℝ) * (h₂ v).toReal := by
      simp only [sppObj_def]; rw [← hc1, ← hc2]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_obj :
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, (sppObj f h₁ h₂ (tx i) v - sppObj f h₁ h₂ u (ty i)) =
          (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, f (tx i) v) -
            (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, f u (ty i)) +
            (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, (h₁ (tx i)).toReal) +
            (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, (h₂ (ty i)).toReal) -
            (h₁ u).toReal - (h₂ v).toReal := by rw [hsplit]; field_simp [ne_of_gt hk_pos]
    rw [sppObj_def, sppObj_def, hsum_obj]; linarith
  set a : ℕ → ℝ := fun i ↦ ‖WithLp.toLp 2 (x i, y i) - WithLp.toLp 2 (u, v)‖ ^ 2
  have hsum_step :
      ∑ i ∈ Finset.Icc 1 k, (sppObj f h₁ h₂ (tx i) v - sppObj f h₁ h₂ u (ty i)) ≤
        (k : ℝ) * (εbar / 2) + (∑ i ∈ Finset.Icc 1 k, (a (i - 1) - a i) / (2 * lam i)) +
          (∑ i ∈ Finset.Icc 1 k, 4 * lam i * M ^ 2) := by
    have hconst : ∑ _i ∈ Finset.Icc 1 k, (εbar / 2) = (k : ℝ) * (εbar / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hcomb := pbSpp_outer_comb_le ho hr (Finset.mem_Icc.mp hi).1 hu hv
    rw [sub_div]; linarith
  have htele : ∑ i ∈ Finset.Icc 1 k, (a (i - 1) - a i) / (2 * lam i) ≤ D ^ 2 / (2 * lam k) := by
    have h1 := telescoping_inv_lam_le a hlam₁ hlam hk fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (ho.diam_le (hr.h₁_x_ne_top i) hu (hr.h₂_y_ne_top i) hv) 2
    have hlam_k : 0 < lam k := hr.lam_pos hk
    linarith [div_nonneg (sq_nonneg (‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (u, v)‖))
      (by positivity : 0 ≤ 2 * lam k)]
  have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
  have htele_div : (k : ℝ)⁻¹ * (D ^ 2 / (2 * lam k)) = D ^ 2 / (2 * lam₁ * Real.sqrt (k : ℝ)) := by
    rw [hlam k hk]; field_simp [ne_of_gt hk_pos, ne_of_gt hlam₁, ne_of_gt hsqrt_k_pos]; nlinarith
  have hM_sum : (k : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 k, 4 * lam i * M ^ 2) ≤
      8 * lam₁ * M ^ 2 / Real.sqrt (k : ℝ) := by
    have hrew : ∑ i ∈ Finset.Icc 1 k, 4 * lam i * M ^ 2 =
        (4 * lam₁ * M ^ 2) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hlam i (Finset.mem_Icc.mp hi).1]; ring
    rw [hrew]
    have hle := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le k)
      (by positivity : 0 ≤ (k : ℝ)⁻¹ * (4 * lam₁ * M ^ 2))
    have hrhs : (k : ℝ)⁻¹ * (4 * lam₁ * M ^ 2) * (2 * Real.sqrt (k : ℝ)) =
        8 * lam₁ * M ^ 2 / Real.sqrt (k : ℝ) := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hsqrt_k_pos]; nlinarith
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_step (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
  have htele_scaled := mul_le_mul_of_nonneg_left htele (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
  have hconst_cancel : (k : ℝ)⁻¹ * ((k : ℝ) * (εbar / 2)) = εbar / 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hk_pos), one_mul]
  rw [mul_add, mul_add, hconst_cancel] at hscaled; linarith

/-- Ergodic primal-dual gap bound and `\varepsilon`-saddle-point certificate for PB-SPP with
`\lambda_i = \lambda_1 / \sqrt{i}` (`prop:pb-spp`, `ineq:spp-gap`). -/
theorem pbSpp_primalDual_gap_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hlam : ∀ i ≥ 1, lam i = lam₁ / Real.sqrt (i : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    sppPrimalVal f h₁ h₂ (avgIcc tx k) - sppDualVal f h₁ h₂ (avgIcc ty k) ≤
        ((εbar / 2 + 8 * lam₁ * M ^ 2 / Real.sqrt (k : ℝ) +
          D ^ 2 / (2 * lam₁ * Real.sqrt (k : ℝ)) : ℝ) : EReal) ∧
      IsEpsSaddlePoint f h₁ h₂
        (εbar / 2 + 8 * lam₁ * M ^ 2 / Real.sqrt (k : ℝ) +
          D ^ 2 / (2 * lam₁ * Real.sqrt (k : ℝ))) (avgIcc tx k) (avgIcc ty k) := by
  have hh₁ := ho.closedConvex_h₁; have hh₂ := ho.closedConvex_h₂
  have havg_x : h₁ (avgIcc tx k) ≠ ⊤ :=
    avgIcc_mem_of_convex hh₁.convex_dom hk fun i hi ↦ hr.h₁_tx_ne_top (Finset.mem_Icc.mp hi).1
  have havg_y : h₂ (avgIcc ty k) ≠ ⊤ :=
    avgIcc_mem_of_convex hh₂.convex_dom hk fun i hi ↦ hr.h₂_ty_ne_top (Finset.mem_Icc.mp hi).1
  have heps : IsEpsSaddlePoint f h₁ h₂
      (εbar / 2 + 8 * lam₁ * M ^ 2 / Real.sqrt (k : ℝ) + D ^ 2 / (2 * lam₁ * Real.sqrt (k : ℝ)))
      (avgIcc tx k) (avgIcc ty k) :=
    (isEpsSaddlePoint_iff_forall hh₁ hh₂ havg_x havg_y).mpr fun u hu v hv ↦
      pbSpp_sum_gap_le ho hr hlam₁ hlam hk hu hv
  exact ⟨(isEpsSaddlePoint_iff hh₁ hh₂ havg_x havg_y).mp heps, heps⟩

/-- Outer convergence rate and outer iteration complexity of PB-SPP with `\lambda_1 = D / (4 M)`
and `\lambda_i = \lambda_1 / \sqrt{i}` (`thm:pb-spp`). -/
theorem pbSpp_outer_complexity (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty)
    (hlam : ∀ i ≥ 1, lam i = D / (4 * M) / Real.sqrt (i : ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    sppPrimalVal f h₁ h₂ (avgIcc tx k) - sppDualVal f h₁ h₂ (avgIcc ty k) ≤
        ((εbar / 2 + 4 * M * D / Real.sqrt (k : ℝ) : ℝ) : EReal) ∧
      (64 * M ^ 2 * D ^ 2 / εbar ^ 2 ≤ (k : ℝ) →
        IsEpsSaddlePoint f h₁ h₂ εbar (avgIcc tx k) (avgIcc ty k)) := by
  have hM : 0 < M := ho.M_pos; have hD : 0 < D := ho.D_pos; have hεbar : 0 < εbar := hr.εbar_pos
  have hlam₁ : 0 < D / (4 * M) := by positivity
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hgap := (pbSpp_primalDual_gap_le ho hr hlam₁ hlam hk).1
  have hsimp : εbar / 2 + 8 * (D / (4 * M)) * M ^ 2 / Real.sqrt (k : ℝ) +
      D ^ 2 / (2 * (D / (4 * M)) * Real.sqrt (k : ℝ)) =
      εbar / 2 + 4 * M * D / Real.sqrt (k : ℝ) := by
    field_simp [ne_of_gt hM, ne_of_gt hD, ne_of_gt hsqrt_k_pos]; ring
  rw [hsimp] at hgap
  refine ⟨hgap, fun hk_ge ↦ ?_⟩
  have hh₁ := ho.closedConvex_h₁; have hh₂ := ho.closedConvex_h₂
  have havg_x : h₁ (avgIcc tx k) ≠ ⊤ :=
    avgIcc_mem_of_convex hh₁.convex_dom hk fun i hi ↦ hr.h₁_tx_ne_top (Finset.mem_Icc.mp hi).1
  have havg_y : h₂ (avgIcc ty k) ≠ ⊤ :=
    avgIcc_mem_of_convex hh₂.convex_dom hk fun i hi ↦ hr.h₂_ty_ne_top (Finset.mem_Icc.mp hi).1
  have hsq : (8 * M * D / εbar) ^ 2 ≤ (k : ℝ) := by
    have : (8 * M * D / εbar) ^ 2 = 64 * M ^ 2 * D ^ 2 / εbar ^ 2 := by ring
    linarith
  have hsqrt_ge : 8 * M * D / εbar ≤ Real.sqrt (k : ℝ) :=
    (Real.sqrt_sq (by positivity : 0 ≤ 8 * M * D / εbar)) ▸ Real.sqrt_le_sqrt hsq
  have hterm : 4 * M * D / Real.sqrt (k : ℝ) ≤ εbar / 2 := by
    rw [div_le_iff₀ hsqrt_k_pos]; linarith [(div_le_iff₀ hεbar).mp hsqrt_ge]
  exact (isEpsSaddlePoint_iff hh₁ hh₂ havg_x havg_y).mpr
    (hgap.trans (EReal.coe_le_coe_iff.mpr (by linarith)))

/-- Constructing an outer `IsPbSppRun` trace from coupled inner primal and dual `IsPdcpRun`
cycles terminating with `t_k^x, t_k^y ≤ \bar\varepsilon / 4` (`alg:PB-SPP`). -/
theorem IsPbSppRun.of_pdcpCycles {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂}
    {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
    {Γx : ℕ → H₁ → EReal} {negΓy : ℕ → H₂ → EReal}
    {x tx : ℕ → H₁} {y ty : ℕ → H₂}
    {taux tauy : ℕ → ℕ → ℝ} {Γx_in : ℕ → ℕ → H₁ → EReal} {negΓy_in : ℕ → ℕ → H₂ → EReal}
    {x_in tx_in sx_in : ℕ → ℕ → H₁} {y_in ty_in sy_in : ℕ → ℕ → H₂} {lx ly : ℕ → ℕ}
    (hεbar : 0 < εbar) (hx₀ : h₁ x₀ ≠ ⊤) (hy₀ : h₂ y₀ ≠ ⊤)
    (hx_zero : x 0 = x₀) (hy_zero : y 0 = y₀)
    (hcycles : ∀ k ≥ 1, 0 < lam k ∧ 1 ≤ lx k ∧ 1 ≤ ly k ∧
      IsPdcpRun (fun u ↦ (f u (y (k - 1)) : EReal)) h₁ (fun u ↦ fx' u (y (k - 1)))
        (lam k) (x (k - 1)) (taux k) (Γx_in k) (x_in k) (tx_in k) (sx_in k) ∧
      IsPdcpRun (fun v ↦ ((-f (x (k - 1)) v : ℝ) : EReal)) h₂ (fun v ↦ -fy' (x (k - 1)) v)
        (lam k) (y (k - 1)) (tauy k) (negΓy_in k) (y_in k) (ty_in k) (sy_in k) ∧
      pbSppGapX f h₁ (Γx_in k (lx k)) (lam k) (x (k - 1)) (x_in k (lx k)) (tx_in k (lx k))
        (y (k - 1)) ≤ εbar / 4 ∧
      pbSppGapY f h₂ (negΓy_in k (ly k)) (lam k) (x (k - 1)) (y (k - 1)) (y_in k (ly k))
        (ty_in k (ly k)) ≤ εbar / 4 ∧
      Γx k = Γx_in k (lx k) ∧ negΓy k = negΓy_in k (ly k) ∧
      x k = x_in k (lx k) ∧ tx k = tx_in k (lx k) ∧
      y k = y_in k (ly k) ∧ ty k = ty_in k (ly k)) :
    IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty := by
  rw [isPbSppRun_def]
  refine ⟨hεbar, hx₀, hy₀, hx_zero, hy_zero, fun k hk ↦ ?_⟩
  obtain ⟨hlamk, hlx, hly, hrx, hry, hgx, hgy, hΓx, hΓy, hxk, htxk, hyk, htyk⟩ := hcycles k hk
  rw [hΓx, hΓy, hxk, htxk, hyk, htyk]
  exact ⟨hlamk, hrx.closedConvex_Γ hlx, hry.closedConvex_Γ hly,
    fun u _ ↦ hrx.Γ_le_f hlx u, fun v _ ↦ hry.Γ_le_f hly v,
    hrx.h_x_ne_top hlx, hry.h_x_ne_top hly, hrx.h_tx_ne_top hlx, hry.h_tx_ne_top hly,
    fun u ↦ by simpa only [pdcpModelVal_def] using hrx.isMin_x hlx u,
    fun v ↦ by simpa only [pdcpModelVal_def] using hry.isMin_x hly v, hgx, hgy⟩

/-- Any inner primal/dual PDCP solver family parameterized by `(lam, x_prev, y_prev)` induces a
coupled sequence of terminating PB-SPP cycles with minimal first-exit stopping indices `lx, ly`
(`alg:PB-SPP`). -/
theorem exists_pbSpp_cycles {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
    {Γx_of : ℝ → H₁ → H₂ → ℕ → H₁ → EReal} {x_of tx_of sx_of : ℝ → H₁ → H₂ → ℕ → H₁}
    {negΓy_of : ℝ → H₁ → H₂ → ℕ → H₂ → EReal} {y_of ty_of sy_of : ℝ → H₁ → H₂ → ℕ → H₂}
    (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hlam_pos : ∀ k ≥ 1, 0 < lam k) (hx₀ : h₁ x₀ ≠ ⊤) (hy₀ : h₂ y₀ ≠ ⊤)
    (hx_solver : ∀ (l : ℝ) (xp : H₁) (yp : H₂), 0 < l → h₁ xp ≠ ⊤ → h₂ yp ≠ ⊤ →
      IsPdcpRun (fun u ↦ (f u yp : EReal)) h₁ (fun u ↦ fx' u yp) l xp pdcpWeight
        (Γx_of l xp yp) (x_of l xp yp) (tx_of l xp yp) (sx_of l xp yp))
    (hy_solver : ∀ (l : ℝ) (xp : H₁) (yp : H₂), 0 < l → h₁ xp ≠ ⊤ → h₂ yp ≠ ⊤ →
      IsPdcpRun (fun v ↦ ((-f xp v : ℝ) : EReal)) h₂ (fun v ↦ -fy' xp v) l yp pdcpWeight
        (negΓy_of l xp yp) (y_of l xp yp) (ty_of l xp yp) (sy_of l xp yp)) :
    ∃ (lx ly : ℕ → ℕ) (Γx : ℕ → H₁ → EReal) (negΓy : ℕ → H₂ → EReal)
        (x tx : ℕ → H₁) (y ty : ℕ → H₂), x 0 = x₀ ∧ y 0 = y₀ ∧
      ∀ k ≥ 1, 0 < lam k ∧ 1 ≤ lx k ∧ 1 ≤ ly k ∧
        IsPdcpRun (fun u ↦ (f u (y (k - 1)) : EReal)) h₁ (fun u ↦ fx' u (y (k - 1)))
          (lam k) (x (k - 1)) pdcpWeight
          (Γx_of (lam k) (x (k - 1)) (y (k - 1))) (x_of (lam k) (x (k - 1)) (y (k - 1)))
          (tx_of (lam k) (x (k - 1)) (y (k - 1))) (sx_of (lam k) (x (k - 1)) (y (k - 1))) ∧
        IsPdcpRun (fun v ↦ ((-f (x (k - 1)) v : ℝ) : EReal)) h₂ (fun v ↦ -fy' (x (k - 1)) v)
          (lam k) (y (k - 1)) pdcpWeight
          (negΓy_of (lam k) (x (k - 1)) (y (k - 1))) (y_of (lam k) (x (k - 1)) (y (k - 1)))
          (ty_of (lam k) (x (k - 1)) (y (k - 1))) (sy_of (lam k) (x (k - 1)) (y (k - 1))) ∧
        pbSppGapX f h₁ (Γx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k)) (lam k) (x (k - 1))
          (x_of (lam k) (x (k - 1)) (y (k - 1)) (lx k))
          (tx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k)) (y (k - 1)) ≤ εbar / 4 ∧
        pbSppGapY f h₂ (negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (ly k)) (lam k) (x (k - 1))
          (y (k - 1)) (y_of (lam k) (x (k - 1)) (y (k - 1)) (ly k))
          (ty_of (lam k) (x (k - 1)) (y (k - 1)) (ly k)) ≤ εbar / 4 ∧
        (∀ j, 1 ≤ j → j < lx k →
          εbar / 4 < pbSppGapX f h₁ (Γx_of (lam k) (x (k - 1)) (y (k - 1)) j) (lam k) (x (k - 1))
            (x_of (lam k) (x (k - 1)) (y (k - 1)) j)
            (tx_of (lam k) (x (k - 1)) (y (k - 1)) j) (y (k - 1))) ∧
        (∀ j, 1 ≤ j → j < ly k →
          εbar / 4 < pbSppGapY f h₂ (negΓy_of (lam k) (x (k - 1)) (y (k - 1)) j) (lam k)
            (x (k - 1)) (y (k - 1)) (y_of (lam k) (x (k - 1)) (y (k - 1)) j)
            (ty_of (lam k) (x (k - 1)) (y (k - 1)) j)) ∧
        Γx k = Γx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k) ∧
        negΓy k = negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (ly k) ∧
        x k = x_of (lam k) (x (k - 1)) (y (k - 1)) (lx k) ∧
        tx k = tx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k) ∧
        y k = y_of (lam k) (x (k - 1)) (y (k - 1)) (ly k) ∧
        ty k = ty_of (lam k) (x (k - 1)) (y (k - 1)) (ly k) := by
  classical
  have hM := ho.M_pos; have hD := ho.D_pos
  have hx_ex : ∀ (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}),
      ∃ j : ℕ, 1 ≤ j ∧
        pbSppGapX f h₁ (Γx_of l.1 z.1.1 z.1.2 j) l.1 z.1.1 (x_of l.1 z.1.1 z.1.2 j)
          (tx_of l.1 z.1.1 z.1.2 j) z.1.2 ≤ εbar / 4 := fun l z ↦ by
    set R := Real.sqrt (32 * M * D / εbar) + 128 * l.1 * M ^ 2 / εbar
    have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (div_pos (mul_pos (mul_pos (by norm_num) l.2) (sq_pos_of_pos hM)) hεbar)
    refine ⟨⌈R⌉₊, Nat.ceil_pos.mpr hR_pos,
      (pbSpp_inner_gap_x_le ho z.2.2 (hx_solver l.1 z.1.1 z.1.2 l.2 z.2.1 z.2.2)
        (Nat.ceil_pos.mpr hR_pos)).trans
        (pbSpp_inner_sufficiency hM hD l.2 hεbar (Nat.ceil_pos.mpr hR_pos) (Nat.le_ceil R))⟩
  have hy_ex : ∀ (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}),
      ∃ j : ℕ, 1 ≤ j ∧
        pbSppGapY f h₂ (negΓy_of l.1 z.1.1 z.1.2 j) l.1 z.1.1 z.1.2 (y_of l.1 z.1.1 z.1.2 j)
          (ty_of l.1 z.1.1 z.1.2 j) ≤ εbar / 4 := fun l z ↦ by
    set R := Real.sqrt (32 * M * D / εbar) + 128 * l.1 * M ^ 2 / εbar
    have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (div_pos (mul_pos (mul_pos (by norm_num) l.2) (sq_pos_of_pos hM)) hεbar)
    refine ⟨⌈R⌉₊, Nat.ceil_pos.mpr hR_pos,
      (pbSpp_inner_gap_y_le ho z.2.1 (hy_solver l.1 z.1.1 z.1.2 l.2 z.2.1 z.2.2)
        (Nat.ceil_pos.mpr hR_pos)).trans
        (pbSpp_inner_sufficiency hM hD l.2 hεbar (Nat.ceil_pos.mpr hR_pos) (Nat.le_ceil R))⟩
  let stopX (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}) : ℕ :=
    Nat.find (hx_ex l z)
  let stopY (l : {r : ℝ // 0 < r}) (z : {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤}) : ℕ :=
    Nat.find (hy_ex l z)
  have hstopX : ∀ l z, 1 ≤ stopX l z ∧
      pbSppGapX f h₁ (Γx_of l.1 z.1.1 z.1.2 (stopX l z)) l.1 z.1.1
        (x_of l.1 z.1.1 z.1.2 (stopX l z)) (tx_of l.1 z.1.1 z.1.2 (stopX l z)) z.1.2 ≤ εbar / 4 ∧
      ∀ j, 1 ≤ j → j < stopX l z →
        εbar / 4 < pbSppGapX f h₁ (Γx_of l.1 z.1.1 z.1.2 j) l.1 z.1.1
          (x_of l.1 z.1.1 z.1.2 j) (tx_of l.1 z.1.1 z.1.2 j) z.1.2 := fun l z ↦ by
    obtain ⟨h1, h2⟩ := Nat.find_spec (hx_ex l z)
    refine ⟨h1, h2, fun j hj1 hjlt ↦ ?_⟩
    have hnot := Nat.find_min (hx_ex l z) hjlt; push Not at hnot; exact hnot hj1
  have hstopY : ∀ l z, 1 ≤ stopY l z ∧
      pbSppGapY f h₂ (negΓy_of l.1 z.1.1 z.1.2 (stopY l z)) l.1 z.1.1 z.1.2
        (y_of l.1 z.1.1 z.1.2 (stopY l z)) (ty_of l.1 z.1.1 z.1.2 (stopY l z)) ≤ εbar / 4 ∧
      ∀ j, 1 ≤ j → j < stopY l z →
        εbar / 4 < pbSppGapY f h₂ (negΓy_of l.1 z.1.1 z.1.2 j) l.1 z.1.1 z.1.2
          (y_of l.1 z.1.1 z.1.2 j) (ty_of l.1 z.1.1 z.1.2 j) := fun l z ↦ by
    obtain ⟨h1, h2⟩ := Nat.find_spec (hy_ex l z)
    refine ⟨h1, h2, fun j hj1 hjlt ↦ ?_⟩
    have hnot := Nat.find_min (hy_ex l z) hjlt; push Not at hnot; exact hnot hj1
  let state : ℕ → {p : H₁ × H₂ // h₁ p.1 ≠ ⊤ ∧ h₂ p.2 ≠ ⊤} :=
    Nat.rec ⟨(x₀, y₀), hx₀, hy₀⟩ fun n prev ↦
      let ln : {r : ℝ // 0 < r} := ⟨lam (n + 1), hlam_pos (n + 1) (Nat.succ_pos n)⟩
      ⟨(x_of ln.1 prev.1.1 prev.1.2 (stopX ln prev), y_of ln.1 prev.1.1 prev.1.2 (stopY ln prev)),
        (hx_solver ln.1 prev.1.1 prev.1.2 ln.2 prev.2.1 prev.2.2).h_x_ne_top (hstopX ln prev).1,
        (hy_solver ln.1 prev.1.1 prev.1.2 ln.2 prev.2.1 prev.2.2).h_x_ne_top (hstopY ln prev).1⟩
  let x : ℕ → H₁ := fun k ↦ (state k).1.1
  let y : ℕ → H₂ := fun k ↦ (state k).1.2
  let lx : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k then stopX ⟨lam k, hlam_pos k hk⟩ (state (k - 1)) else 0
  let ly : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k then stopY ⟨lam k, hlam_pos k hk⟩ (state (k - 1)) else 0
  refine ⟨lx, ly,
    fun k ↦ Γx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k),
    fun k ↦ negΓy_of (lam k) (x (k - 1)) (y (k - 1)) (ly k),
    x, fun k ↦ tx_of (lam k) (x (k - 1)) (y (k - 1)) (lx k),
    y, fun k ↦ ty_of (lam k) (x (k - 1)) (y (k - 1)) (ly k),
    rfl, rfl, fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ n =>
    let ln : {r : ℝ // 0 < r} := ⟨lam (n + 1), hlam_pos (n + 1) (Nat.succ_pos n)⟩
    have hlx_eq : lx (n + 1) = stopX ln (state n) := by simp [lx, ln]
    have hly_eq : ly (n + 1) = stopY ln (state n) := by simp [ly, ln]
    obtain ⟨hx1, hx2, hx3⟩ := hstopX ln (state n)
    obtain ⟨hy1, hy2, hy3⟩ := hstopY ln (state n)
    refine ⟨ln.2, by rw [hlx_eq]; exact hx1, by rw [hly_eq]; exact hy1,
      hx_solver ln.1 (x n) (y n) ln.2 (state n).2.1 (state n).2.2,
      hy_solver ln.1 (x n) (y n) ln.2 (state n).2.1 (state n).2.2,
      by simpa only [Nat.add_sub_cancel, hlx_eq] using hx2,
      by simpa only [Nat.add_sub_cancel, hly_eq] using hy2,
      fun j hj1 hjlt ↦ by
        rw [Nat.add_sub_cancel]; rw [hlx_eq] at hjlt; exact hx3 j hj1 hjlt,
      fun j hj1 hjlt ↦ by
        rw [Nat.add_sub_cancel]; rw [hly_eq] at hjlt; exact hy3 j hj1 hjlt,
      rfl, rfl,
      by change x_of ln.1 (state n).1.1 (state n).1.2 (stopX ln (state n)) = _
         simp [x, y, hlx_eq, ln],
      rfl,
      by change y_of ln.1 (state n).1.1 (state n).1.2 (stopY ln (state n)) = _
         simp [x, y, hly_eq, ln],
      rfl⟩

/-- Total iteration complexity of PB-SPP with `\lambda_1 = D / (4 M)` and
`\lambda_i = \lambda_1 / \sqrt{i}` (`thm:pb-spp`): given coupled inner primal and dual
`IsPdcpRun` cycles using `pdcpWeight` with first-exit stopping indices `lx i, ly i` for
`t_i^x, t_i^y ≤ \bar\varepsilon / 4`, derives `IsPbSppRun`, proves `IsEpsSaddlePoint` at outer
iteration `K = max 1 ⌈64 M^2 D^2 / \bar\varepsilon^2⌉₊`, and bounds the actual inner iteration
sums `∑ lx i` and `∑ ly i` (and their combined total) by `O((M D / \bar\varepsilon)^{5/2})`. -/
theorem pbSpp_total_complexity {lam : ℕ → ℝ} {εbar : ℝ} {x₀ : H₁} {y₀ : H₂}
    {Γx : ℕ → H₁ → EReal} {negΓy : ℕ → H₂ → EReal}
    {x tx : ℕ → H₁} {y ty : ℕ → H₂}
    {Γx_in : ℕ → ℕ → H₁ → EReal} {negΓy_in : ℕ → ℕ → H₂ → EReal}
    {x_in tx_in sx_in : ℕ → ℕ → H₁} {y_in ty_in sy_in : ℕ → ℕ → H₂} {lx ly : ℕ → ℕ}
    (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hx₀ : h₁ x₀ ≠ ⊤) (hy₀ : h₂ y₀ ≠ ⊤) (hx_zero : x 0 = x₀) (hy_zero : y 0 = y₀)
    (hlam : ∀ i ≥ 1, lam i = D / (4 * M) / Real.sqrt (i : ℝ))
    (hcycles : ∀ i ≥ 1, 1 ≤ lx i ∧ 1 ≤ ly i ∧
      IsPdcpRun (fun u ↦ (f u (y (i - 1)) : EReal)) h₁ (fun u ↦ fx' u (y (i - 1)))
        (lam i) (x (i - 1)) pdcpWeight (Γx_in i) (x_in i) (tx_in i) (sx_in i) ∧
      IsPdcpRun (fun v ↦ ((-f (x (i - 1)) v : ℝ) : EReal)) h₂ (fun v ↦ -fy' (x (i - 1)) v)
        (lam i) (y (i - 1)) pdcpWeight (negΓy_in i) (y_in i) (ty_in i) (sy_in i) ∧
      pbSppGapX f h₁ (Γx_in i (lx i)) (lam i) (x (i - 1)) (x_in i (lx i)) (tx_in i (lx i))
        (y (i - 1)) ≤ εbar / 4 ∧
      pbSppGapY f h₂ (negΓy_in i (ly i)) (lam i) (x (i - 1)) (y (i - 1)) (y_in i (ly i))
        (ty_in i (ly i)) ≤ εbar / 4 ∧
      (∀ j, 1 ≤ j → j < lx i →
        εbar / 4 < pbSppGapX f h₁ (Γx_in i j) (lam i) (x (i - 1)) (x_in i j) (tx_in i j)
          (y (i - 1))) ∧
      (∀ j, 1 ≤ j → j < ly i →
        εbar / 4 < pbSppGapY f h₂ (negΓy_in i j) (lam i) (x (i - 1)) (y (i - 1)) (y_in i j)
          (ty_in i j)) ∧
      Γx i = Γx_in i (lx i) ∧ negΓy i = negΓy_in i (ly i) ∧
      x i = x_in i (lx i) ∧ tx i = tx_in i (lx i) ∧
      y i = y_in i (ly i) ∧ ty i = ty_in i (ly i)) :
    let K : ℕ := max 1 ⌈64 * M ^ 2 * D ^ 2 / εbar ^ 2⌉₊
    let B : ℝ :=
      (Real.sqrt (32 * M * D / εbar) + 1) * (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) +
        64 * M * D / εbar * Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1)
    IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty ∧
      IsEpsSaddlePoint f h₁ h₂ εbar (avgIcc tx K) (avgIcc ty K) ∧
      (∀ i ∈ Finset.Icc 1 K,
        (lx i : ℝ) ≤
          Real.sqrt (32 * M * D / εbar) + 32 * M * D / (εbar * Real.sqrt (i : ℝ)) + 1 ∧
        (ly i : ℝ) ≤
          Real.sqrt (32 * M * D / εbar) + 32 * M * D / (εbar * Real.sqrt (i : ℝ)) + 1) ∧
      ((∑ i ∈ Finset.Icc 1 K, lx i : ℕ) : ℝ) ≤ B ∧
      ((∑ i ∈ Finset.Icc 1 K, ly i : ℕ) : ℝ) ≤ B ∧
      (1 ≤ M * D / εbar →
        ((∑ i ∈ Finset.Icc 1 K, (lx i + ly i) : ℕ) : ℝ) ≤ 2048 * (M * D / εbar) ^ (5 / 2 : ℝ)) := by
  intro K B
  have hM : 0 < M := ho.M_pos; have hD : 0 < D := ho.D_pos
  have hlam_pos : ∀ i ≥ 1, 0 < lam i := fun i hi ↦ by
    rw [hlam i hi]
    have hsq : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hi)
    positivity
  have hr : IsPbSppRun f h₁ h₂ lam εbar x₀ y₀ Γx negΓy x tx y ty :=
    IsPbSppRun.of_pdcpCycles hεbar hx₀ hy₀ hx_zero hy_zero fun i hi ↦ by
      obtain ⟨hlx, hly, hrx, hry, hgx, hgy, _, _, hΓx, hΓy, hxi, htxi, hyi, htyi⟩ := hcycles i hi
      exact ⟨hlam_pos i hi, hlx, hly, hrx, hry, hgx, hgy, hΓx, hΓy, hxi, htxi, hyi, htyi⟩
  have hK_arg_pos : 0 < 64 * M ^ 2 * D ^ 2 / εbar ^ 2 := by positivity
  have hK_eq : K = ⌈64 * M ^ 2 * D ^ 2 / εbar ^ 2⌉₊ := max_eq_right (Nat.ceil_pos.mpr hK_arg_pos)
  have hK_pos : 1 ≤ K := le_max_left _ _
  have hK_ge : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 ≤ (K : ℝ) := hK_eq ▸ Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1 :=
    hK_eq ▸ le_of_lt (Nat.ceil_lt_add_one (le_of_lt hK_arg_pos))
  have hl_bound : ∀ i ∈ Finset.Icc 1 K,
      (lx i : ℝ) ≤
        Real.sqrt (32 * M * D / εbar) + 32 * M * D / (εbar * Real.sqrt (i : ℝ)) + 1 ∧
      (ly i : ℝ) ≤
        Real.sqrt (32 * M * D / εbar) + 32 * M * D / (εbar * Real.sqrt (i : ℝ)) + 1 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨_, _, hrx, hry, _, _, hmin_x, hmin_y, _⟩ := hcycles i hi1
    have hsqrt_i : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hi1)
    set Ri := Real.sqrt (32 * M * D / εbar) + 32 * M * D / (εbar * Real.sqrt (i : ℝ))
    have hRi_pos : 0 < Ri := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    have hNi1 : 1 ≤ ⌈Ri⌉₊ := Nat.ceil_pos.mpr hRi_pos
    have heq : 128 * lam i * M ^ 2 / εbar = 32 * M * D / (εbar * Real.sqrt (i : ℝ)) := by
      rw [hlam i hi1]; field_simp [ne_of_gt hM, ne_of_gt hεbar, ne_of_gt hsqrt_i]; ring
    have hsuff := pbSpp_inner_sufficiency hM hD (hlam_pos i hi1) hεbar hNi1
      (by linarith [Nat.le_ceil Ri])
    have hgx_N := (pbSpp_inner_gap_x_le ho (hr.h₂_y_ne_top (i - 1)) hrx hNi1).trans hsuff
    have hgy_N := (pbSpp_inner_gap_y_le ho (hr.h₁_x_ne_top (i - 1)) hry hNi1).trans hsuff
    have hlx_le : lx i ≤ ⌈Ri⌉₊ := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hgx_N (hmin_x ⌈Ri⌉₊ hNi1 hgt)
    have hly_le : ly i ≤ ⌈Ri⌉₊ := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hgy_N (hmin_y ⌈Ri⌉₊ hNi1 hgt)
    have hceil_lt : (⌈Ri⌉₊ : ℝ) ≤ Ri + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hRi_pos))
    exact ⟨(Nat.cast_le.mpr hlx_le).trans hceil_lt, (Nat.cast_le.mpr hly_le).trans hceil_lt⟩
  have hsum_of_bound : ∀ (seq : ℕ → ℕ),
      (∀ i ∈ Finset.Icc 1 K, (seq i : ℝ) ≤
        Real.sqrt (32 * M * D / εbar) + 32 * M * D / (εbar * Real.sqrt (i : ℝ)) + 1) →
      ((∑ i ∈ Finset.Icc 1 K, seq i : ℕ) : ℝ) ≤ B := by
    intro seq hseq
    rw [Nat.cast_sum]
    have hterm_le : ∀ i ∈ Finset.Icc 1 K, (seq i : ℝ) ≤
        (Real.sqrt (32 * M * D / εbar) + 1) +
          (32 * M * D / εbar) * ((1 : ℝ) / Real.sqrt (i : ℝ)) := by
      intro i hi
      have hrew : 32 * M * D / (εbar * Real.sqrt (i : ℝ)) =
          (32 * M * D / εbar) * ((1 : ℝ) / Real.sqrt (i : ℝ)) := by ring
      linarith [hseq i hi]
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum1
    have hinv := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le K)
      (by positivity : 0 ≤ 32 * M * D / εbar)
    have hinv_rew : 32 * M * D / εbar * (2 * Real.sqrt (K : ℝ)) =
        64 * M * D / εbar * Real.sqrt (K : ℝ) := by ring
    have hprod1 := mul_le_mul_of_nonneg_left hK_le
      (by positivity : 0 ≤ Real.sqrt (32 * M * D / εbar) + 1)
    have hprod1_comm : (K : ℝ) * (Real.sqrt (32 * M * D / εbar) + 1) =
        (Real.sqrt (32 * M * D / εbar) + 1) * (K : ℝ) := mul_comm _ _
    have hprod2 : 64 * M * D / εbar * Real.sqrt (K : ℝ) ≤
        64 * M * D / εbar * Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK_le) (by positivity)
    linarith
  have hsum_x : ((∑ i ∈ Finset.Icc 1 K, lx i : ℕ) : ℝ) ≤ B :=
    hsum_of_bound lx fun i hi ↦ (hl_bound i hi).1
  have hsum_y : ((∑ i ∈ Finset.Icc 1 K, ly i : ℕ) : ℝ) ≤ B :=
    hsum_of_bound ly fun i hi ↦ (hl_bound i hi).2
  refine ⟨hr, (pbSpp_outer_complexity ho hr hlam hK_pos).2 hK_ge, hl_bound, hsum_x, hsum_y, ?_⟩
  intro ha_ge
  set a := M * D / εbar
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge
  have hsqrt_a_ge : 1 ≤ Real.sqrt a := Real.sqrt_one ▸ Real.sqrt_le_sqrt ha_ge
  have hK_quad : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1 ≤ 65 * a ^ 2 := by
    have heq : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 = 64 * a ^ 2 := by simp only [a]; ring
    nlinarith
  have hfac1 : Real.sqrt (32 * M * D / εbar) + 1 ≤ 7 * Real.sqrt a := by
    have hrew : 32 * M * D / εbar = 32 * a := by simp only [a]; ring
    rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
    have h32 : Real.sqrt 32 ≤ 6 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)) ▸ Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg a]
  have hp1 : (Real.sqrt (32 * M * D / εbar) + 1) * (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) ≤
      455 * (a ^ 2 * Real.sqrt a) := by
    linarith [mul_le_mul hfac1 hK_quad (by positivity) (by positivity)]
  have hfac2 : Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) ≤ 17 / 2 * a :=
    (Real.sqrt_sq (by positivity : 0 ≤ 17 / 2 * a)) ▸
      Real.sqrt_le_sqrt (by nlinarith : 64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1 ≤ (17 / 2 * a) ^ 2)
  have hp2 : 64 * M * D / εbar * Real.sqrt (64 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) ≤
      544 * (a ^ 2 * Real.sqrt a) := by
    have hrew : 64 * M * D / εbar = 64 * a := by simp only [a]; ring
    rw [hrew]; nlinarith [mul_le_mul_of_nonneg_left hfac2 (by positivity : 0 ≤ 64 * a)]
  have h52 : (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  have hrpow : a ^ (5 / 2 : ℝ) = a ^ 2 * Real.sqrt a := by
    rw [h52, Real.rpow_add ha_pos, Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hsum_xy : ((∑ i ∈ Finset.Icc 1 K, (lx i + ly i) : ℕ) : ℝ) =
      ((∑ i ∈ Finset.Icc 1 K, lx i : ℕ) : ℝ) + ((∑ i ∈ Finset.Icc 1 K, ly i : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Nat.cast_add]
  rw [hsum_xy, hrpow]; nlinarith

end OuterAnalysis

end PbSpp

end Papers.arxiv_2412_00585

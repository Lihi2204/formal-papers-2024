module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.ProjectionEstimatesM3

import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Dimensional Reduction and Main Blow-Up Theorems (`P.reduction3`, `T.mainResultIntro`)

Completes Section `\ref{S.generalcase}` and Theorem `\ref{T.mainResultIntro}` of
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`):
- sharp `O(δ_β² (1 + |β|)²)` projection reduction `\eqref{E.projection3}`
  (`abs_tildeCProj_add_I1_add_I2_add_I3_le`),
- Proposition `\ref{P.reduction3}` (`prop_reduction3`, L1650–1660, with repaired remainder
  `O(δ_β / |log δ_β|)` matching `I₂`'s true `O(|β| δ_β^{3/2})` remainder at L1732),
- Theorem `\ref{T.mainResultmgeq3}` (`thm_mainResultmgeq3`, L1454–1468), and
- Theorem `\ref{T.mainResultIntro}` (`thm_mainResultIntro`, L507–527) for all `m ≥ 2` and `k ≥ 2`,
  together with its display-order reindexed companion `thm_mainResultIntro_reindexed`.

## Main declarations

* `Papers.arxiv_2411_07951.abs_tildeCProj_add_I1_add_I2_add_I3_le`:
  sharp `O(δ_β² (1 + |β|)²)` reduction `\eqref{E.projection3}`.
* `prop_reduction3`:
  Proposition `\ref{P.reduction3}` (`arXiv:2411.07951`, L1650–1660, repaired remainder
  `O(δ_β / |log δ_β|)`).
* `thm_mainResultmgeq3`:
  Theorem `\ref{T.mainResultmgeq3}` (`arXiv:2411.07951`, L1454–1468).
* `thm_mainResultIntro`, `thm_mainResultIntro_reindexed`:
  Theorem `\ref{T.mainResultIntro}` (`arXiv:2411.07951`, L507–527) for all `m ≥ 2` and `k ≥ 2`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.projection3}`, Proposition `\ref{P.reduction3}` (L1650–1740):
    `abs_tildeCProj_add_I1_add_I2_add_I3_le`, `prop_reduction3`.
  * Theorem `\ref{T.mainResultmgeq3}` (L1454–1468, L1742–1758): `thm_mainResultmgeq3`.
  * Theorem `\ref{T.mainResultIntro}` (L507–527): `thm_mainResultIntro`,
    `thm_mainResultIntro_reindexed`.

## Formalization Notes

See `Papers/arxiv_2411_07951/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2411_07951/Errata.lean` for `\eqref{E.Kk}`, `\ref{T.mainResultIntro}` L515 vs
L593/L1443/L1476, and Proposition `\ref{P.reduction3}` L1657 vs L1732.
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

private lemma fact_dual_red : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private lemma dotH1_inner_sub_left (x y z : DotH1) :
    ⟪x - y, z⟫_ℝ = ⟪x, z⟫_ℝ - ⟪y, z⟫_ℝ :=
  inner_sub_left x y z

private lemma dotH1_inner_smul_left (c : ℝ) (x y : DotH1) :
    ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ :=
  real_inner_smul_left x y c

private lemma dotH1_sum_inner {ι : Type*} (s : Finset ι) (f : ι → DotH1) (x : DotH1) :
    ⟪∑ i ∈ s, f i, x⟫_ℝ = ∑ i ∈ s, ⟪f i, x⟫_ℝ :=
  sum_inner s f x

private lemma dotH1_inner_of_sub₂_eq_zero {a b c : DotH1} (h : a - b - c = 0) (w : DotH1) :
    ⟪a, w⟫_ℝ = ⟪b, w⟫_ℝ + ⟪c, w⟫_ℝ := by
  have ha : a = b + c := by rw [add_comm]; exact eq_add_of_sub_eq (sub_eq_zero.mp h)
  exact (congrArg (⟪·, w⟫_ℝ) ha).trans (inner_add_left b c w)

private lemma dotH1_inner_of_sub₃_eq_zero {a b c d : DotH1} (h : a - b - c - d = 0) (w : DotH1) :
    ⟪a, w⟫_ℝ = (⟪b, w⟫_ℝ + ⟪c, w⟫_ℝ) + ⟪d, w⟫_ℝ := by
  have h1 : a - b - c = d := sub_eq_zero.mp h
  have h2 : a - b = c + d := by rw [add_comm]; exact eq_add_of_sub_eq h1
  have h3 : a = (b + c) + d := by
    rw [add_assoc, add_comm b (c + d)]; exact eq_add_of_sub_eq h2
  exact (congrArg (⟪·, w⟫_ℝ) h3).trans
    ((inner_add_left (b + c) d w).trans (congrArg (· + ⟪d, w⟫_ℝ) (inner_add_left b c w)))

private lemma abs_sub_split_three_rm {T a1 a2 a3 B i1 i2 i3 b0 b1 b2 b3 : ℝ}
    (h0 : |T + (i1 + i2 + i3)| ≤ b0)
    (h1 : |i1 - a1 * a2 * a3| ≤ b1)
    (h2 : |i2 - B| ≤ b2)
    (h3 : |i3| ≤ b3) :
    |T - (-a1 * a2 * a3 - B)| ≤ b0 + b1 + b2 + b3 := by
  have hid : T - (-a1 * a2 * a3 - B) =
      (T + (i1 + i2 + i3)) - (i1 - a1 * a2 * a3) - (i2 - B) - i3 := by ring
  rw [hid]
  exact ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)).trans
    (add_le_add (add_le_add (add_le_add h0 h1) h2) h3)

/-! ### 1. Proposition `\ref{P.reduction3}` (`\eqref{E.projection3}` + `I₁, I₂, I₃`) -/

/-- Projection reduction `\eqref{E.projection3}` (`arXiv:2411.07951`, L1665, L1695–1697):
`tildeCProj + (I₁ + I₂ + I₃) = O(δ_β² (1 + |β|)²)` uniformly on `t ∈ [a, b]`. -/
theorem abs_tildeCProj_add_I1_add_I2_add_I3_le {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ)
    {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hab : a < b)
    (φSol ψSol : ℝ → ℝ → DotH1)
    {β₁ : ℝ} (hβ₁ : β₁ < -Real.sqrt 2)
    (hψ_K : ∀ {β : ℝ}, β ≤ β₁ → ∀ t ∈ Icc a b, ψSol β t ∈ KktPerp k t β)
    (hbd : ∀ {β : ℝ}, β ≤ β₁ → ∀ t ∈ Icc a b,
      ‖φSol β t‖ + ‖ψSol β t‖ ≤ D * deltaBeta β * (1 + |β|)) :
    ∃ β₀ ≤ β₁, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ t ∈ Icc a b,
      |tildeCProj m k α β φSol ψSol t +
        ((∫ x, (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) +
          β * (∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
            α * ∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * Zkt k t β x)| ≤
        C * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
  let _ := fact_dual_red
  obtain ⟨β_L, _, CL, hCL, hL2⟩ := abs_inner_L2StarDotH1_ZktD1p0_le k hk ha hab
  obtain ⟨β_N, _, CN, hCN, hN2⟩ := abs_inner_tildeN2Star_ZktD1p0_le hm hk α hD ha hab
  let β₀ : ℝ := min β₁ (min β_L β_N)
  have hβ₀_le1 : β₀ ≤ β₁ := min_le_left _ _
  refine ⟨β₀, hβ₀_le1, CL * D + CN + 1, by positivity, fun {β} hβ_le t ht ↦ ?_⟩
  have hβ1_le : β ≤ β₁ := hβ_le.trans hβ₀_le1
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ1_le hβ₁
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hE2_eq : ⟪tildeE2Star m k α t β, ZktD1p0 k t β⟫_ℝ =
      (∫ x, (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) +
        β * (∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α * ∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * Zkt k t β x := by
    rw [inner_tildeE2Star m k α ht0 hβ (ZktD1p0 k t β)]
    have hV_m := memLp_V (k := k) ht0 hβ
    have hi_v5 : Integrable
        (fun x ↦ (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) volume := by
      have hm_v5 : MemLp (fun x ↦ V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5)
          (Sobolev.sobolevDualExp 3) volume :=
        ((memLp_dual_of_five_memLp_six hV_m hV_m hV_m hV_m hV_m).ae_eq
          (ae_of_all _ fun _ ↦ by ring)).sub
          (memLp_finset_sum_fn Finset.univ fun j _ ↦ by
            have hu_j : MemLp (Utj k t β j) 6 volume := by
              have : Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) :=
                funext (Utj_def k t β j)
              rw [this]; exact memLp_bubble (mul_pos ht0 hδ) _
            exact (memLp_dual_of_five_memLp_six hu_j hu_j hu_j hu_j hu_j).ae_eq
              (ae_of_all _ fun _ ↦ by ring))
      exact (integrable_mul_embVal hm_v5 (ZktD1p0 k t β)).congr
        ((embVal_ZktD1p0_ae (k := k) ht0 hβ).mono fun x hx ↦ by dsimp only; rw [hx])
    have hi_uv : Integrable (fun x ↦ β * (U x ^ 3 * V k t β x ^ 2 * Zkt k t β x)) volume := by
      have hm_uv : MemLp (fun x ↦ U x ^ 3 * V k t β x ^ 2) (Sobolev.sobolevDualExp 3) volume :=
        (memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U hV_m hV_m).ae_eq
          (ae_of_all _ fun _ ↦ by ring)
      exact ((integrable_mul_embVal hm_uv (ZktD1p0 k t β)).const_mul β).congr
        ((embVal_ZktD1p0_ae (k := k) ht0 hβ).mono fun x hx ↦ by dsimp only; rw [hx])
    have hE2_split : ∫ x, E2 k t β x * embVal (ZktD1p0 k t β) x =
        (∫ x, (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) +
          β * (∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) := by
      rw [← integral_const_mul, ← integral_add hi_v5 hi_uv]
      refine integral_congr_ae ((embVal_ZktD1p0_ae (k := k) ht0 hβ).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, E2_def]; ring
    rw [hE2_split]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    exact integral_congr_ae
      ((embVal_ZktD1p0_ae (k := k) ht0 hβ).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [tildeCProj_def, dotH1_inner_sub_left, dotH1_inner_sub_left, ← hE2_eq,
    show ⟪L2StarDotH1 k t β (ψSol β t), ZktD1p0 k t β⟫_ℝ -
        ⟪tildeE2Star m k α t β, ZktD1p0 k t β⟫_ℝ -
        ⟪tildeN2Star m k α t β (φSol β t) (ψSol β t), ZktD1p0 k t β⟫_ℝ +
        ⟪tildeE2Star m k α t β, ZktD1p0 k t β⟫_ℝ =
      ⟪L2StarDotH1 k t β (ψSol β t), ZktD1p0 k t β⟫_ℝ -
        ⟪tildeN2Star m k α t β (φSol β t) (ψSol β t), ZktD1p0 k t β⟫_ℝ by ring]
  have bL := hL2 (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht (hψ_K hβ1_le t ht)
  have bN := hN2 (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _))) ht (hbd hβ1_le t ht)
  have hψ_bd : ‖ψSol β t‖ ≤ D * deltaBeta β * (1 + |β|) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hbd hβ1_le t ht)
  have bL' : |⟪L2StarDotH1 k t β (ψSol β t), ZktD1p0 k t β⟫_ℝ| ≤
      CL * D * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
    calc |⟪L2StarDotH1 k t β (ψSol β t), ZktD1p0 k t β⟫_ℝ|
        ≤ CL * deltaBeta β * (D * deltaBeta β * (1 + |β|)) :=
          bL.trans (mul_le_mul_of_nonneg_left hψ_bd (by positivity))
      _ = CL * D * deltaBeta β ^ 2 * (1 + |β|) := by ring
      _ ≤ CL * D * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
          have : 1 + |β| ≤ (1 + |β|) ^ 2 := by nlinarith [abs_nonneg β]
          exact mul_le_mul_of_nonneg_left this (by positivity)
  refine (abs_sub _ _).trans ?_
  nlinarith only [bL', bN, sq_nonneg (deltaBeta β * (1 + |β|))]

private lemma deltaBeta_sq_le_div_log_rm {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β ^ 2 ≤ deltaBeta β / |Real.log (deltaBeta β)| := by
  have hδ := deltaBeta_pos hβ
  have hlog2 := two_lt_abs_log_deltaBeta hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
  rw [le_div_iff₀ hlog_pos, sq, mul_assoc]
  refine mul_le_of_le_one_right hδ.le ?_
  rw [abs_log_deltaBeta_eq_neg_log hβ,
    show -Real.log (deltaBeta β) = Real.log (deltaBeta β)⁻¹ by rw [Real.log_inv]]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
  nlinarith [mul_inv_cancel₀ hδ.ne']

private lemma deltaBeta_three_halves_le_div_log_rm {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β ^ (3 / 2 : ℝ) ≤ deltaBeta β / |Real.log (deltaBeta β)| := by
  have hδ := deltaBeta_pos hβ
  have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
  have hrpow : deltaBeta β ^ (3 / 2 : ℝ) = deltaBeta β * Real.sqrt (deltaBeta β) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc deltaBeta β ^ (3 / 2 : ℝ)
      = deltaBeta β * Real.sqrt (deltaBeta β) := hrpow
    _ ≤ deltaBeta β * (Real.sqrt (deltaBeta β) * |β|) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg _) h1β.le) hδ.le
    _ = deltaBeta β * (1 / |Real.log (deltaBeta β)|) := by rw [sqrt_deltaBeta_mul_abs_eq hβ]
    _ = deltaBeta β / |Real.log (deltaBeta β)| := by ring

private lemma deltaBeta_sq_one_add_abs_sq_le_div_log_rm {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β ^ 2 * (1 + |β|) ^ 2 ≤ 2 * (deltaBeta β / |Real.log (deltaBeta β)|) := by
  have hδ := deltaBeta_pos hβ
  have hlog2 := two_lt_abs_log_deltaBeta hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
  have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
  have h_1b : (1 + |β|) ^ 2 ≤ 4 * |β| ^ 2 := by nlinarith
  have h_bal : deltaBeta β ^ 2 * |β| ^ 2 = deltaBeta β / |Real.log (deltaBeta β)| ^ 2 := by
    calc deltaBeta β ^ 2 * |β| ^ 2 = (deltaBeta β * |β|) ^ 2 := by ring
      _ = (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) ^ 2 := by
          rw [deltaBeta_mul_abs_eq hβ]
      _ = deltaBeta β / |Real.log (deltaBeta β)| ^ 2 := by rw [div_pow, Real.sq_sqrt hδ.le]
  calc deltaBeta β ^ 2 * (1 + |β|) ^ 2
      ≤ deltaBeta β ^ 2 * (4 * |β| ^ 2) := mul_le_mul_of_nonneg_left h_1b (sq_nonneg _)
    _ = 4 * (deltaBeta β ^ 2 * |β| ^ 2) := by ring
    _ = (4 / |Real.log (deltaBeta β)|) * (deltaBeta β / |Real.log (deltaBeta β)|) := by
        rw [h_bal]; ring
    _ ≤ 2 * (deltaBeta β / |Real.log (deltaBeta β)|) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog_pos).mpr (by linarith)) (by positivity)

private lemma abs_sum_I3_le_rm {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ β_I3 < -Real.sqrt 2, ∃ C_I3 > 0, ∀ {β : ℝ}, β ≤ β_I3 → ∀ t ∈ Icc a b,
      |∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α * ∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * Zkt k t β x| ≤
        ((m - 1 : ℕ) : ℝ) * |α| * (2 * C_I3) * (deltaBeta β / |Real.log (deltaBeta β)|) := by
  obtain ⟨β_I3, hβ_I3, C_I3, hCI3, h_I3⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 3) (q := 3) (by norm_num) (by norm_num) (by norm_num) ha hab
  refine ⟨β_I3, hβ_I3, C_I3, hCI3, fun {β} hβ_le t ht ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ_I3
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  let S_fin := Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)
  have h_each : ∀ r ∈ S_fin,
      |α * ∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * Zkt k t β x| ≤
        |α| * (2 * C_I3) * (deltaBeta β / |Real.log (deltaBeta β)|) := fun r hr ↦ by
    have hr_ne : (r : ℕ) ≠ 0 := (Finset.mem_filter.mp hr).2
    rw [abs_mul]
    have hV_m := memLp_V (k := k) ht0 hβ
    have hvr_m : MemLp (fun x ↦ V k t β (rotPoly (m - 1) k r x)) 6 volume := by
      have hvr_ae : embVal (rotPolyOp m k r (VD1p0 k t β)) =ᵐ[volume]
          fun x ↦ V k t β (rotPoly (m - 1) k r x) := by
        rw [rotPolyOp_def]
        filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r) (VD1p0 k t β),
          (rotPoly (m - 1) k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
            (embVal_VD1p0_ae (k := k) ht0 hβ)] with x hx1 hx2
        simp only [Function.comp_apply] at hx2
        exact hx1.trans hx2
      exact (memLp_embVal _).ae_eq hvr_ae
    have hi3 := (integral_six_L6_toReal_le_m3 hV_m hV_m hV_m hvr_m hvr_m hvr_m
      (V_nonneg ht0.le hβ) (V_nonneg ht0.le hβ) (V_nonneg ht0.le hβ)
      (fun _ ↦ V_nonneg ht0.le hβ _) (fun _ ↦ V_nonneg ht0.le hβ _)
      (fun _ ↦ V_nonneg ht0.le hβ _)).1
    have hi_dom : Integrable
        (fun x ↦ V k t β x ^ (3 : ℝ) * V k t β (rotPoly (m - 1) k r x) ^ (3 : ℝ)) volume :=
      hi3.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [Real.rpow_ofNat, Real.rpow_ofNat]; ring)
    have hcr := h_I3 hβ_le ht r hr_ne
    have hint_abs : |∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * Zkt k t β x| ≤
        (2 * C_I3) * (deltaBeta β / |Real.log (deltaBeta β)|) := by
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hi_dom
          (ae_of_all _ fun x ↦ ?_)).trans ?_)
      · dsimp only
        rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (pow_nonneg (V_nonneg ht0.le hβ _) 3)), Real.rpow_ofNat, Real.rpow_ofNat]
        calc V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * |Zkt k t β x|
            ≤ V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * V k t β x :=
              mul_le_mul_of_nonneg_left (abs_Zkt_le_V (k := k) ht0.le hβ x)
                (mul_nonneg (sq_nonneg _) (pow_nonneg (V_nonneg ht0.le hβ _) 3))
          _ = V k t β x ^ 3 * V k t β (rotPoly (m - 1) k r x) ^ 3 := by ring
      · have hcr' : ∫ x, V k t β x ^ (3 : ℝ) * V k t β (rotPoly (m - 1) k r x) ^ (3 : ℝ) ≤
            2 * C_I3 * deltaBeta β ^ (3 / 2 : ℝ) :=
          hcr.trans_eq (by norm_num; ring)
        exact hcr'.trans ((mul_le_mul_of_nonneg_left
          (deltaBeta_three_halves_le_div_log_rm hβ) (by positivity)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hint_abs (abs_nonneg α)).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_each).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S_fin.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S_fin).trans_eq (Fintype.card_fin (m - 1))
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

/-- Proposition `\ref{P.reduction3}` (`arXiv:2411.07951`, L1650–1660, with sharp
`O(δ_β / |log δ_β|)` remainder matching `I₂` at L1732): asymptotic expansion of the direct
multiplier functional `\tilde{\mathtt{c}}(t) = -\tilde{\mathtt{c}}_1 t δ_β -
\tilde{\mathtt{c}}_2 β (t δ_β)^{3/2} |log δ_β| + θ_{3,β}(t)` uniformly on `t ∈ [a, b]`. -/
theorem prop_reduction3 {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (cSol θ3 : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar →
          (∀ t ∈ Icc a b,
            φSol β t ∈ tildeXk m k ∧
            ψSol β t ∈ KktPerp k t β ∧
            ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
            L1StarDotH1 (φSol β t) =
              tildeE1Star m k t β + tildeN1Star m k t β (φSol β t) (ψSol β t) ∧
            L2StarDotH1 k t β (ψSol β t) - tildeE2Star m k α t β -
              tildeN2Star m k α t β (φSol β t) (ψSol β t) =
              cSol β t • (Xk k).starProjection (ZktD1p0 k t β) ∧
            tildeCProj m k α β φSol ψSol t =
              -tildeC1Const k * t * deltaBeta β -
                tildeC2Const k * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| +
                θ3 β t ∧
            |θ3 β t| ≤ C * (deltaBeta β / |Real.log (deltaBeta β)|)) ∧
          ContDiffOn ℝ 1 (cSol β) (Icc a b) := by
  rcases prop_nonlinear3 hm hk α ha hab with ⟨β₁, hβ₁, C_nl, hCnl, φSol, ψSol, cSol, h_nl⟩
  rcases abs_tildeCProj_add_I1_add_I2_add_I3_le hm hk α hCnl ha hab φSol ψSol hβ₁
      (fun hβ t ht ↦ ((h_nl hβ).1 t ht).2.1)
      (fun hβ t ht ↦ ((h_nl hβ).1 t ht).2.2.1) with ⟨β_proj, hβ_proj_le, C_proj, hCproj, h_proj⟩
  rcases integral_V_pow_five_sub_sum_mul_Zkt_sub_le k hk ha hab with ⟨β_I1, _, C_I1, hCI1, h_I1⟩
  rcases beta_integral_U_cubed_V_sq_Zkt_sub_le k hk ha hab with ⟨β_I2, _, C_I2, _, h_I2⟩
  rcases abs_sum_I3_le_rm hm hk α ha hab with ⟨β_I3, _, C_I3, _, h_I3⟩
  have hβ_le_proj : min (min β_proj β_I1) (min β_I2 β_I3) ≤ β_proj :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hβstar_lt : min (min β_proj β_I1) (min β_I2 β_I3) < -Real.sqrt 2 :=
    lt_of_le_of_lt (hβ_le_proj.trans hβ_proj_le) hβ₁
  let C_rem : ℝ := 2 * C_proj + C_I1 + C_I2 + ((m - 1 : ℕ) : ℝ) * |α| * (2 * C_I3) + 1
  refine ⟨min (min β_proj β_I1) (min β_I2 β_I3), hβstar_lt, max C_nl C_rem,
    lt_max_of_lt_left hCnl, φSol, ψSol, cSol,
    fun β t ↦ tildeCProj m k α β φSol ψSol t -
      (-tildeC1Const k * t * deltaBeta β -
        tildeC2Const k * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|),
    fun {β} hβ_le ↦ ?_⟩
  have hβ_nl : β ≤ β₁ := (hβ_le.trans hβ_le_proj).trans hβ_proj_le
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_nl hβ₁
  refine ⟨fun t ht ↦ ?_, (h_nl hβ_nl).2.2.2⟩
  have hδ := deltaBeta_pos hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hpos_div : 0 ≤ deltaBeta β / |Real.log (deltaBeta β)| := div_nonneg hδ.le hlog_pos.le
  have h1β_nn : 0 ≤ 1 + |β| := add_nonneg zero_le_one (abs_nonneg β)
  have hst := (h_nl hβ_nl).1 t ht
  have b_proj : |tildeCProj m k α β φSol ψSol t +
        ((∫ x, (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) +
          β * (∫ x, U x ^ 3 * V k t β x ^ 2 * Zkt k t β x) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
            α * ∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * Zkt k t β x)| ≤
      2 * C_proj * (deltaBeta β / |Real.log (deltaBeta β)|) := by
    refine ((h_proj (hβ_le.trans hβ_le_proj) t ht).trans_eq (mul_assoc _ _ _)).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (deltaBeta_sq_one_add_abs_sq_le_div_log_rm hβ) hCproj.le).trans_eq (by ring)
  have b_I1 := (h_I1 (hβ_le.trans ((min_le_left _ _).trans (min_le_right _ _))) ht).trans
    (mul_le_mul_of_nonneg_left (deltaBeta_sq_le_div_log_rm hβ) hCI1.le)
  have b_I2 := h_I2 (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht
  have b_I3 := h_I3 (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _))) t ht
  have hθ3_bd : |tildeCProj m k α β φSol ψSol t -
        (-tildeC1Const k * t * deltaBeta β -
          tildeC2Const k * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|)| ≤
      C_rem * (deltaBeta β / |Real.log (deltaBeta β)|) := by
    have hsum4 := abs_sub_split_three_rm b_proj b_I1 b_I2 b_I3
    have heq_c : 2 * C_proj * (deltaBeta β / |Real.log (deltaBeta β)|) +
        C_I1 * (deltaBeta β / |Real.log (deltaBeta β)|) +
        C_I2 * (deltaBeta β / |Real.log (deltaBeta β)|) +
        ((m - 1 : ℕ) : ℝ) * |α| * (2 * C_I3) * (deltaBeta β / |Real.log (deltaBeta β)|) =
        (C_rem - 1) * (deltaBeta β / |Real.log (deltaBeta β)|) := by
      dsimp only [C_rem]; ring
    exact (hsum4.trans_eq heq_c).trans
      (mul_le_mul_of_nonneg_right (sub_le_self C_rem zero_le_one) hpos_div)
  exact ⟨hst.1, hst.2.1, hst.2.2.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C_nl C_rem) hδ.le) h1β_nn),
    hst.2.2.2.1, hst.2.2.2.2.1, (add_sub_cancel _ _).symm,
    hθ3_bd.trans (mul_le_mul_of_nonneg_right (le_max_right C_nl C_rem) hpos_div)⟩

/-! ### 2. Theorem `\ref{T.mainResultmgeq3}` and Theorem `\ref{T.mainResultIntro}` -/

private lemma tildeC_main_eq_factor {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 ≤ t)
    (hβ : β < -Real.sqrt 2) :
    -tildeC1Const k * t * deltaBeta β -
      tildeC2Const k * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| =
      tildeC2Const k * t * (Real.sqrt t - Real.sqrt (tStar k)) * deltaBeta β := by
  have hδ := deltaBeta_pos hβ
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hc1 := c1Const_pos hk
  have hc2 := c2Const_pos hk
  have hrpow_t : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have hrpow_δ : deltaBeta β ^ (3 / 2 : ℝ) = deltaBeta β * Real.sqrt (deltaBeta β) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hbal : β * (Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|) = -1 := by
    rw [sqrt_deltaBeta_mul_abs_log hβ]; field_simp [hβ_neg.ne]
  have htstar_sqrt : Real.sqrt (tStar k) = tildeC1Const k / tildeC2Const k := by
    rw [tStar_def, Real.sqrt_sq (by positivity), tildeC1Const_eq_c1Const, tildeC2Const_eq]
    field_simp [hc2.ne']
  have htc2_pos : 0 < tildeC2Const k := by rw [tildeC2Const_eq]; positivity
  rw [Real.mul_rpow ht hδ.le, hrpow_t, hrpow_δ, htstar_sqrt]
  have hmul : tildeC2Const k * t * (Real.sqrt t - tildeC1Const k / tildeC2Const k) =
      -tildeC1Const k * t + tildeC2Const k * (t * Real.sqrt t) := by
    field_simp [htc2_pos.ne']; ring
  rw [hmul]
  linear_combination -tildeC2Const k * (t * Real.sqrt t) * deltaBeta β * hbal

private lemma embVal_rotPolyOp_eq_rm (m k : ℕ) (r : Fin (m - 1)) (v : DotH1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    embVal (rotPolyOp m k r v) x =
      embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x :=
  congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦ embVal (f v) x) (rotPolyOp_def m k r)

private lemma mul_sum_mul_eq_sum_const_mul {ι : Type*} (s : Finset ι) (c a w : ℝ)
    (f : ι → ℝ) :
    ∑ r ∈ s, c * (a * f r * w) = (c * a * ∑ r ∈ s, f r) * w := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isWeakNonlocalSysPosPart_u_of_res_zero {m k : ℕ} {β : ℝ} {u v : DotH1}
    (h_res1 : u - posPartBilinRiesz u u -
      ∑ r : Fin (m - 1), β • posPartBilinRiesz u (rotPolyOp m k r v) = 0)
    (w : DotH1) :
    ⟪u, w⟫_ℝ = ∫ x, (max (embVal u x) 0 ^ 5 + β * max (embVal u x) 0 ^ 2 *
      ∑ r : Fin (m - 1),
        max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3) *
      embVal w x := by
  let _ := fact_dual_red
  have hu6 := memLp_posPart_six (memLp_embVal u)
  have hvr6 (r : Fin (m - 1)) := memLp_posPart_six (memLp_embVal (rotPolyOp m k r v))
  have h_u5 : MemLp (fun x ↦ max (embVal u x) 0 ^ 5) (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hu6 hu6 hu6 hu6 hu6).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h_u2vr3 (r : Fin (m - 1)) :
      MemLp (fun x ↦ max (embVal u x) 0 ^ 2 * max (embVal (rotPolyOp m k r v) x) 0 ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hu6 hu6 (hvr6 r) (hvr6 r) (hvr6 r)).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have hsum_eq : (∑ r : Fin (m - 1),
        ⟪β • posPartBilinRiesz u (rotPolyOp m k r v), w⟫_ℝ) =
      ∫ x, (β * max (embVal u x) 0 ^ 2 *
        ∑ r : Fin (m - 1), max (embVal (rotPolyOp m k r v) x) 0 ^ 3) * embVal w x := by
    have h_term : ∀ r ∈ (Finset.univ : Finset (Fin (m - 1))),
        ⟪β • posPartBilinRiesz u (rotPolyOp m k r v), w⟫_ℝ =
          ∫ x, β * (max (embVal u x) 0 ^ 2 *
            max (embVal (rotPolyOp m k r v) x) 0 ^ 3 * embVal w x) := fun r _ ↦ by
      rw [dotH1_inner_smul_left, inner_posPartBilinRiesz u (rotPolyOp m k r v) w,
        ← integral_const_mul]
    rw [Finset.sum_congr rfl h_term, ← integral_finset_sum_fn _ fun r _ ↦
      (integrable_mul_embVal (h_u2vr3 r) w).const_mul β]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      mul_sum_mul_eq_sum_const_mul Finset.univ β (max (embVal u x) 0 ^ 2) (embVal w x)
        (fun r ↦ max (embVal (rotPolyOp m k r v) x) 0 ^ 3))
  have h_int_sum : Integrable
      (fun x ↦ (β * max (embVal u x) 0 ^ 2 *
        ∑ r : Fin (m - 1), max (embVal (rotPolyOp m k r v) x) 0 ^ 3) * embVal w x) volume :=
    (integrable_finset_sum_fn Finset.univ fun r _ ↦
      (integrable_mul_embVal (h_u2vr3 r) w).const_mul β).congr
      (ae_of_all _ fun x ↦
        mul_sum_mul_eq_sum_const_mul Finset.univ β (max (embVal u x) 0 ^ 2) (embVal w x)
          (fun r ↦ max (embVal (rotPolyOp m k r v) x) 0 ^ 3))
  have heq_u : ⟪u, w⟫_ℝ =
      (∫ x, max (embVal u x) 0 ^ 5 * embVal w x) +
        ∫ x, (β * max (embVal u x) 0 ^ 2 *
          ∑ r : Fin (m - 1), max (embVal (rotPolyOp m k r v) x) 0 ^ 3) * embVal w x :=
    (dotH1_inner_of_sub₂_eq_zero h_res1 w).trans
      (congrArg₂ (· + ·) (inner_posPartBilinRiesz_self u w)
        ((dotH1_sum_inner Finset.univ _ w).trans hsum_eq))
  rw [heq_u, ← integral_add (integrable_mul_embVal h_u5 w) h_int_sum]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hs : (∑ r : Fin (m - 1), max (embVal (rotPolyOp m k r v) x) 0 ^ 3) =
      ∑ r : Fin (m - 1), max (embVal
        (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [embVal_rotPolyOp_eq_rm]
  rw [hs]; ring

private lemma isWeakNonlocalSysPosPart_v_of_res_zero {m k : ℕ} {α β : ℝ} {u v : DotH1}
    (h_res2 : v - posPartBilinRiesz v v - β • posPartBilinRiesz v u -
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
        α • posPartBilinRiesz v (rotPolyOp m k r v) = 0)
    (w : DotH1) :
    ⟪v, w⟫_ℝ = ∫ x, (max (embVal v x) 0 ^ 5 + β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2 +
      α * max (embVal v x) 0 ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3) *
      embVal w x := by
  let _ := fact_dual_red
  have hu6 := memLp_posPart_six (memLp_embVal u)
  have hv6 := memLp_posPart_six (memLp_embVal v)
  have hvr6 (r : Fin (m - 1)) := memLp_posPart_six (memLp_embVal (rotPolyOp m k r v))
  have h_v5 : MemLp (fun x ↦ max (embVal v x) 0 ^ 5) (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hv6 hv6 hv6 hv6 hv6).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h_v2u3 : MemLp (fun x ↦ max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3)
      (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hv6 hv6 hu6 hu6 hu6).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h_v2vr3 (r : Fin (m - 1)) :
      MemLp (fun x ↦ max (embVal v x) 0 ^ 2 * max (embVal (rotPolyOp m k r v) x) 0 ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hv6 hv6 (hvr6 r) (hvr6 r) (hvr6 r)).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  let S_f := Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)
  have hsum_eq : (∑ r ∈ S_f,
        ⟪α • posPartBilinRiesz v (rotPolyOp m k r v), w⟫_ℝ) =
      ∫ x, (α * max (embVal v x) 0 ^ 2 *
        ∑ r ∈ S_f, max (embVal (rotPolyOp m k r v) x) 0 ^ 3) * embVal w x := by
    have h_term : ∀ r ∈ S_f,
        ⟪α • posPartBilinRiesz v (rotPolyOp m k r v), w⟫_ℝ =
          ∫ x, α * (max (embVal v x) 0 ^ 2 *
            max (embVal (rotPolyOp m k r v) x) 0 ^ 3 * embVal w x) := fun r _ ↦ by
      rw [dotH1_inner_smul_left, inner_posPartBilinRiesz v (rotPolyOp m k r v) w,
        ← integral_const_mul]
    rw [Finset.sum_congr rfl h_term, ← integral_finset_sum_fn _ fun r _ ↦
      (integrable_mul_embVal (h_v2vr3 r) w).const_mul α]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      mul_sum_mul_eq_sum_const_mul S_f α (max (embVal v x) 0 ^ 2) (embVal w x)
        (fun r ↦ max (embVal (rotPolyOp m k r v) x) 0 ^ 3))
  have h_int_sum : Integrable
      (fun x ↦ (α * max (embVal v x) 0 ^ 2 *
        ∑ r ∈ S_f, max (embVal (rotPolyOp m k r v) x) 0 ^ 3) * embVal w x) volume :=
    (integrable_finset_sum_fn S_f fun r _ ↦
      (integrable_mul_embVal (h_v2vr3 r) w).const_mul α).congr
      (ae_of_all _ fun x ↦
        mul_sum_mul_eq_sum_const_mul S_f α (max (embVal v x) 0 ^ 2) (embVal w x)
          (fun r ↦ max (embVal (rotPolyOp m k r v) x) 0 ^ 3))
  have h_mid : ⟪β • posPartBilinRiesz v u, w⟫_ℝ =
      ∫ x, β * (max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x) :=
    (dotH1_inner_smul_left β (posPartBilinRiesz v u) w).trans
      ((congrArg (β * ·) (inner_posPartBilinRiesz v u w)).trans
        (integral_const_mul β _).symm)
  have heq_v : ⟪v, w⟫_ℝ =
      ((∫ x, max (embVal v x) 0 ^ 5 * embVal w x) +
        ∫ x, β * (max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x)) +
        ∫ x, (α * max (embVal v x) 0 ^ 2 *
          ∑ r ∈ S_f, max (embVal (rotPolyOp m k r v) x) 0 ^ 3) * embVal w x :=
    (dotH1_inner_of_sub₃_eq_zero h_res2 w).trans
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (inner_posPartBilinRiesz_self v w) h_mid)
        ((dotH1_sum_inner S_f _ w).trans hsum_eq))
  have h_int12 : Integrable
      (fun x ↦ max (embVal v x) 0 ^ 5 * embVal w x +
        β * (max (embVal v x) 0 ^ 2 * max (embVal u x) 0 ^ 3 * embVal w x)) volume :=
    (integrable_mul_embVal h_v5 w).add ((integrable_mul_embVal h_v2u3 w).const_mul β)
  rw [heq_v,
    ← integral_add (integrable_mul_embVal h_v5 w)
      ((integrable_mul_embVal h_v2u3 w).const_mul β),
    ← integral_add h_int12 h_int_sum]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [S_f]
  have hs : (∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
        max (embVal (rotPolyOp m k r v) x) 0 ^ 3) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
        max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [embVal_rotPolyOp_eq_rm]
  rw [hs]; ring

private lemma isWeakNonlocalSysPosPart_of_res_zero {m k : ℕ} {α β : ℝ} {u v : DotH1}
    (h_res1 : u - posPartBilinRiesz u u -
      ∑ r : Fin (m - 1), β • posPartBilinRiesz u (rotPolyOp m k r v) = 0)
    (h_res2 : v - posPartBilinRiesz v v - β • posPartBilinRiesz v u -
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
        α • posPartBilinRiesz v (rotPolyOp m k r v) = 0) :
    IsWeakNonlocalSysPosPart m k α β u v :=
  (isWeakNonlocalSysPosPart_def m k α β u v).mpr
    ⟨isWeakNonlocalSysPosPart_u_of_res_zero h_res1,
      isWeakNonlocalSysPosPart_v_of_res_zero h_res2⟩

private lemma thm_mainResultmgeq3_full {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) :
    ∃ βstar < -Real.sqrt 2,
      ∃ (tBeta : ℝ → ℝ) (φBeta ψBeta : ℝ → DotH1) (tildeDelta : ℝ → ℝ)
        (xiBeta : ℝ → Fin k → EuclideanSpace ℝ (Fin 3)),
        (∀ {β : ℝ}, β ≤ βstar →
          tBeta β ∈ Icc (tStar k / 2) (3 * tStar k / 2) ∧
          tildeDelta β = tBeta β * deltaBeta β ∧
          VD1p0 k (tBeta β) β = ∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j) ∧
          tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) ∧
          φBeta β ∈ tildeXk m k ∧
          ψBeta β ∈ Xk k ∧
          IsWeakNonlocalSys m k α β (U_D1p0 + φBeta β)
            ((∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β)) ∧
        Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) ∧
        (∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j))) ∧
        IsTheta atBot (fun β ↦ Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|)
          (fun β ↦ -1 / β) ∧
        Tendsto (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β))
          atBot (𝓝 (Real.sqrt (tStar k))) := by
  classical
  have ht0_pos := tStar_pos hk
  let s₀ := Real.sqrt (tStar k)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr ht0_pos
  have htc2_pos : 0 < tildeC2Const k := by
    rw [tildeC2Const_eq]; have := c2Const_pos hk; positivity
  let a : ℝ := tStar k / 2
  let b : ℝ := 3 * tStar k / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb_pos : 0 < b := ha.trans hab
  obtain ⟨β₁, hβ₁, C_red, hCred, φSol, ψSol, cSol, θ3, h_red⟩ := prop_reduction3 hm hk α ha hab
  obtain ⟨β_Z, hβ_Z, hZ_ge⟩ := norm_sq_starProjection_Xk_ZktD1p0_ge hk ha hab.le
  obtain ⟨B_bδ, hB_bδ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / (4 * b)) (by positivity))
  have ha_gap : Real.sqrt a < s₀ := by
    dsimp only [a, s₀]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hb_gap : s₀ < Real.sqrt b := by
    dsimp only [b, s₀]; exact Real.sqrt_lt_sqrt ht0_pos.le (by linarith)
  let γ_gap : ℝ := min (tildeC2Const k * a * (s₀ - Real.sqrt a))
    (tildeC2Const k * b * (Real.sqrt b - s₀))
  have hγ_pos : 0 < γ_gap := lt_min
    (mul_pos (mul_pos htc2_pos ha) (sub_pos.mpr ha_gap))
    (mul_pos (mul_pos htc2_pos hb_pos) (sub_pos.mpr hb_gap))
  obtain ⟨B_ivt, hB_ivt⟩ := Filter.eventually_atBot.mp
    (tendsto_abs_log_deltaBeta_atBot.eventually_gt_atTop (2 * C_red / γ_gap))
  let β_root : ℝ := min (min β₁ β_Z) (min B_bδ B_ivt)
  have hβ_root_lt : β_root < -Real.sqrt 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hβ₁
  have h_root_ex : ∀ {β : ℝ}, β ≤ β_root →
      ∃ t ∈ Icc a b, tildeCProj m k α β φSol ψSol t = 0 := fun {β} hβ_le ↦ by
    have hβ_r1 : β ≤ β₁ := hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_r1 hβ₁
    have hδ := deltaBeta_pos hβ
    have hlog_gt : 2 * C_red / γ_gap < |Real.log (deltaBeta β)| :=
      hB_ivt β (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
    have hrem_lt : C_red * (deltaBeta β / |Real.log (deltaBeta β)|) <
        (1 / 2) * (γ_gap * deltaBeta β) := by
      have hdiv : C_red / |Real.log (deltaBeta β)| < γ_gap / 2 := by
        rw [div_lt_iff₀ hlog_pos]
        have := (div_lt_iff₀ hγ_pos).mp hlog_gt
        linarith
      calc C_red * (deltaBeta β / |Real.log (deltaBeta β)|)
          = (C_red / |Real.log (deltaBeta β)|) * deltaBeta β := by ring
        _ < (γ_gap / 2) * deltaBeta β := mul_lt_mul_of_pos_right hdiv hδ
        _ = (1 / 2) * (γ_gap * deltaBeta β) := by ring
    have hsol := (h_red hβ_r1).1
    have hcd_c := (h_red hβ_r1).2
    have hb_dom : b < 1 / (2 * deltaBeta β) := by
      have h0 := hB_bδ β (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at h0
      rw [lt_div_iff₀ (by positivity)]
      have h1 : b * (2 * deltaBeta β) < b * (2 * (1 / (4 * b))) :=
        mul_lt_mul_of_pos_left (by linarith) hb_pos
      have h2 : b * (2 * (1 / (4 * b))) = 1 / 2 := by field_simp [hb_pos.ne']; ring
      linarith
    have h_cont : ContinuousOn (tildeCProj m k α β φSol ψSol) (Icc a b) := by
      have h_eq_on : Set.EqOn (tildeCProj m k α β φSol ψSol)
          (fun s ↦ cSol β s * ‖(Xk k).starProjection (ZktD1p0 k s β)‖ ^ 2) (Icc a b) :=
        fun s hs ↦ tildeCProj_eq_cSol_mul_norm_sq m k α β φSol ψSol (hsol s hs).2.2.2.2.1
      refine ContinuousOn.congr ?_ h_eq_on
      have hZ_c : ContinuousOn (fun s ↦ ZktD1p0 k s β) (Icc a b) :=
        (contDiffOn_ZktD1p0 k hβ).continuousOn.mono fun s hs ↦
          ⟨ha.trans_le hs.1, hs.2.trans_lt hb_dom⟩
      have hP_c : ContinuousOn
          (fun s ↦ ‖(Xk k).starProjection (ZktD1p0 k s β)‖ ^ 2) (Icc a b) :=
        (((Xk k).starProjection.continuous.comp_continuousOn hZ_c).norm).pow 2
      exact hcd_c.continuousOn.mul hP_c
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have ha_exp := (hsol a ha_mem).2.2.2.2.2
    have hb_exp := (hsol b hb_mem).2.2.2.2.2
    have hγδ_pos : 0 < γ_gap * deltaBeta β := mul_pos hγ_pos hδ
    have ha_neg : tildeCProj m k α β φSol ψSol a ≤ 0 := by
      rw [ha_exp.1, tildeC_main_eq_factor hk ha.le hβ]
      have h1 := (abs_le.mp ha_exp.2).2
      have h2 : γ_gap ≤ tildeC2Const k * a * (s₀ - Real.sqrt a) := min_le_left _ _
      have h3 : tildeC2Const k * a * (Real.sqrt a - s₀) * deltaBeta β ≤
          -(γ_gap * deltaBeta β) := by nlinarith only [h2, hδ]
      dsimp only [s₀] at h3
      linarith only [h1, h3, hrem_lt, hγδ_pos]
    have hb_pos_val : 0 ≤ tildeCProj m k α β φSol ψSol b := by
      rw [hb_exp.1, tildeC_main_eq_factor hk hb_pos.le hβ]
      have h1 := (abs_le.mp hb_exp.2).1
      have h2 : γ_gap ≤ tildeC2Const k * b * (Real.sqrt b - s₀) := min_le_right _ _
      have h3 : γ_gap * deltaBeta β ≤
          tildeC2Const k * b * (Real.sqrt b - s₀) * deltaBeta β :=
        mul_le_mul_of_nonneg_right h2 hδ.le
      dsimp only [s₀] at h3
      linarith only [h1, h3, hrem_lt, hγδ_pos]
    exact intermediate_value_Icc hab.le h_cont ⟨ha_neg, hb_pos_val⟩
  let tRoot (β : ℝ) : ℝ := if h : β ≤ β_root then (h_root_ex h).choose else tStar k
  have htRoot_spec : ∀ {β : ℝ} (hβ_le : β ≤ β_root),
      tRoot β ∈ Icc a b ∧ tildeCProj m k α β φSol ψSol (tRoot β) = 0 := fun hβ_le ↦ by
    dsimp only [tRoot]; rw [dite_eq_left hβ_le]; exact (h_root_ex hβ_le).choose_spec
  have htRoot_lim : Tendsto tRoot atBot (𝓝 (tStar k)) := by
    have h_sqrt_lim : Tendsto (fun β ↦ Real.sqrt (tRoot β)) atBot (𝓝 s₀) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have h_inv : Tendsto
          (fun β ↦ (C_red / (tildeC2Const k * a)) / |Real.log (deltaBeta β)|) atBot (𝓝 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot)
      filter_upwards [eventually_le_atBot β_root,
        (Metric.tendsto_nhds.mp h_inv) ε hε] with β hβ_le hlt
      have hβ_r1 : β ≤ β₁ := hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_r1 hβ₁
      have hδ := deltaBeta_pos hβ
      have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      obtain ⟨ht_mem, ht_zero⟩ := htRoot_spec hβ_le
      obtain ⟨_, hθ_bd⟩ := ((h_red hβ_r1).1 (tRoot β) ht_mem).2.2.2.2.2
      have h_eq0 := ((h_red hβ_r1).1 (tRoot β) ht_mem).2.2.2.2.2.1
      rw [ht_zero, tildeC_main_eq_factor hk (ha.le.trans ht_mem.1) hβ] at h_eq0
      have h_abs_eq : |tildeC2Const k * tRoot β * (Real.sqrt (tRoot β) - s₀)| * deltaBeta β =
          |θ3 β (tRoot β)| := by
        have h_th : θ3 β (tRoot β) =
            -(tildeC2Const k * tRoot β * (Real.sqrt (tRoot β) - s₀) * deltaBeta β) := by
          dsimp only [s₀]; linarith only [h_eq0]
        symm
        rw [h_th, abs_neg, abs_mul, abs_of_pos hδ]
      have h_lo : tildeC2Const k * a * |Real.sqrt (tRoot β) - s₀| * deltaBeta β ≤
          C_red * (deltaBeta β / |Real.log (deltaBeta β)|) := by
        have h1 : tildeC2Const k * a * |Real.sqrt (tRoot β) - s₀| ≤
            |tildeC2Const k * tRoot β * (Real.sqrt (tRoot β) - s₀)| := by
          rw [abs_mul, abs_of_pos (mul_pos htc2_pos (ha.trans_le ht_mem.1))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_mem.1 htc2_pos.le) (abs_nonneg _)
        exact (mul_le_mul_of_nonneg_right h1 hδ.le).trans (h_abs_eq.trans_le hθ_bd)
      have h_div : tildeC2Const k * a * |Real.sqrt (tRoot β) - s₀| ≤
          C_red / |Real.log (deltaBeta β)| :=
        le_of_mul_le_mul_right (h_lo.trans_eq (by ring)) hδ
      have h_dist : |Real.sqrt (tRoot β) - s₀| ≤
          (C_red / (tildeC2Const k * a)) / |Real.log (deltaBeta β)| := by
        rw [div_div, le_div_iff₀ (mul_pos (mul_pos htc2_pos ha) hlog_pos)]
        have := (le_div_iff₀ hlog_pos).mp h_div
        linarith
      rw [Real.dist_eq]
      exact h_dist.trans_lt hlt
    have h_sq : Tendsto (fun β ↦ Real.sqrt (tRoot β) ^ 2) atBot (𝓝 (s₀ ^ 2)) :=
      h_sqrt_lim.pow 2
    rw [show s₀ ^ 2 = tStar k from Real.sq_sqrt ht0_pos.le] at h_sq
    refine h_sq.congr' ?_
    filter_upwards [eventually_le_atBot β_root] with β hβ_le
    exact Real.sq_sqrt (ha.le.trans (htRoot_spec hβ_le).1.1)
  let tildeDelta (β : ℝ) : ℝ := tRoot β * deltaBeta β
  let xiBeta (β : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) := xi k (tRoot β) β j
  let φBeta (β : ℝ) : DotH1 := if β ≤ β_root then φSol β (tRoot β) else 0
  let ψBeta (β : ℝ) : DotH1 := if β ≤ β_root then ψSol β (tRoot β) else 0
  obtain ⟨h_td_mem_ev, h_td_lim, h_td_theta⟩ :=
    tendsto_tildeDelta_scaling_atBot ht0_pos htRoot_lim
  have h_db_abs : Tendsto (fun β ↦ C_red * deltaBeta β * (1 + |β|)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 : Tendsto
        (fun β ↦ (2 * C_red) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|))
        atBot (𝓝 0) := by
      have hs : Tendsto (fun β ↦ Real.sqrt (deltaBeta β)) atBot (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_deltaBeta_atBot
      have hl : Tendsto (fun β ↦ |Real.log (deltaBeta β)|⁻¹) atBot (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul (hs.mul hl)
    filter_upwards [eventually_lt_atBot (-Real.sqrt 2),
      (Metric.tendsto_nhds.mp h1) ε hε] with β hβ hlt
    have hδ := deltaBeta_pos hβ
    have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hle : C_red * deltaBeta β * (1 + |β|) ≤
        (2 * C_red) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
      calc C_red * deltaBeta β * (1 + |β|)
          ≤ C_red * deltaBeta β * (2 * |β|) := by gcongr; linarith
        _ = (2 * C_red) * (deltaBeta β * |β|) := by ring
        _ = (2 * C_red) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
            rw [deltaBeta_mul_abs_eq hβ]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt ⊢
    exact hle.trans_lt hlt
  have hU_pos := norm_U_D1p0_pos
  have h_norm_lim : Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_le_atBot β_root,
      (Metric.tendsto_nhds.mp h_db_abs) ε hε] with β hβ_le hlt
    have hβ_r1 : β ≤ β₁ := hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_r1 hβ₁
    rw [Real.dist_eq, sub_zero, abs_of_pos (by have := deltaBeta_pos hβ; positivity)] at hlt
    dsimp only [φBeta, ψBeta]
    rw [ite_eq_left hβ_le, ite_eq_left hβ_le,
      Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (((h_red hβ_r1).1 (tRoot β) (htRoot_spec hβ_le).1).2.2.1).trans_lt hlt
  have h_xi_lim : ∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j)) := fun j ↦ by
    have hr_lim : Tendsto (fun β ↦ rScale (tRoot β) β) atBot (𝓝 1) := by
      have hsq : Tendsto (fun β ↦ 1 - tRoot β ^ 2 * deltaBeta β ^ 2) atBot (𝓝 1) := by
        simpa only [pow_two, mul_zero, sub_zero] using tendsto_const_nhds.sub
          ((htRoot_lim.mul htRoot_lim).mul (tendsto_deltaBeta_atBot.mul tendsto_deltaBeta_atBot))
      simpa only [Function.comp_def, rScale_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have h_eq : (fun β ↦ xiBeta β j) = fun β ↦ rScale (tRoot β) β • eDir k j :=
      funext fun β ↦ xi_eq_rScale_smul_eDir k (tRoot β) β j
    rw [h_eq]
    simpa only [one_smul] using hr_lim.smul_const (eDir k j)
  obtain ⟨B_all, hB_all⟩ := Filter.eventually_atBot.mp
    (h_td_mem_ev.and ((Metric.tendsto_nhds.mp h_db_abs) (‖U_D1p0‖ / 2) (by positivity)))
  let βstar : ℝ := min β_root B_all
  have hβstar_lt : βstar < -Real.sqrt 2 := lt_of_le_of_lt (min_le_left _ _) hβ_root_lt
  refine ⟨βstar, hβstar_lt, tRoot, φBeta, ψBeta, tildeDelta, xiBeta, fun {β} hβ_le ↦ ?_,
    h_norm_lim, h_xi_lim, h_td_theta, h_td_lim⟩
  have hβ_r : β ≤ β_root := hβ_le.trans (min_le_left _ _)
  obtain ⟨htd_mem, h_u_lt⟩ := hB_all β (hβ_le.trans (min_le_right _ _))
  have hβ_r1 : β ≤ β₁ := hβ_r.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_r1 hβ₁
  have hδ := deltaBeta_pos hβ
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h_u_lt
  obtain ⟨ht_mem, ht_zero⟩ := htRoot_spec hβ_r
  let t₀ := tRoot β
  have ht₀_pos : 0 < t₀ := ha.trans_le ht_mem.1
  obtain ⟨hφ_tilde, hψ_K, hbd_t₀, heq1, heq2, _, _⟩ := (h_red hβ_r1).1 t₀ ht_mem
  have hZ_pos : 0 < ‖(Xk k).starProjection (ZktD1p0 k t₀ β)‖ ^ 2 := by
    have hge := hZ_ge (hβ_r.trans ((min_le_left _ _).trans (min_le_right _ _))) t₀ ht_mem
    have hc : 0 < (k : ℝ) * 15 * Real.sqrt 3 * Real.pi ^ 2 / 128 := by positivity
    exact hc.trans_le hge
  have hc_zero : cSol β t₀ = 0 := by
    have hmul := tildeCProj_eq_cSol_mul_norm_sq m k α β φSol ψSol heq2
    rw [ht_zero] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_right hZ_pos.ne'
  let u := U_D1p0 + φSol β t₀
  let v := VD1p0 k t₀ β + ψSol β t₀
  have h_res1 : u - posPartBilinRiesz u u -
      ∑ r : Fin (m - 1), β • posPartBilinRiesz u (rotPolyOp m k r v) = 0 := by
    dsimp only [u, v]
    rw [← L1StarDotH1_sub_tildeE1Star_sub_tildeN1Star hm k ht₀_pos hβ, heq1]
    abel
  have h_res2 : v - posPartBilinRiesz v v - β • posPartBilinRiesz v u -
      ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
        α • posPartBilinRiesz v (rotPolyOp m k r v) = 0 := by
    dsimp only [u, v]
    rw [← L2StarDotH1_sub_tildeE2Star_sub_tildeN2Star m k α ht₀_pos hβ, heq2, hc_zero, zero_smul]
  have h_pos_sys : IsWeakNonlocalSysPosPart m k α β u v :=
    isWeakNonlocalSysPosPart_of_res_zero h_res1 h_res2
  have hu_ne : u ≠ 0 := by
    intro h0
    have hn : ‖U_D1p0‖ = ‖φSol β t₀‖ := by
      have : U_D1p0 = -φSol β t₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have hle : ‖φSol β t₀‖ ≤ C_red * deltaBeta β * (1 + |β|) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hbd_t₀
    linarith only [hn, hle, h_u_lt, hU_pos]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hn : ‖VD1p0 k t₀ β‖ = ‖ψSol β t₀‖ := by
      have : VD1p0 k t₀ β = -ψSol β t₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have hv_ge := norm_U_D1p0_le_norm_VD1p0 (by omega : 1 ≤ k) ht₀_pos hβ
    have hle : ‖ψSol β t₀‖ ≤ C_red * deltaBeta β * (1 + |β|) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans hbd_t₀
    linarith only [hn, hv_ge, hle, h_u_lt, hU_pos]
  have hV_sum : VD1p0 k t₀ β = ∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j) := by
    rw [VD1p0_def]; exact Finset.sum_congr rfl fun j _ ↦ UtjD1p0_def k t₀ β j
  dsimp only [φBeta, ψBeta]
  rw [ite_eq_left hβ_r, ite_eq_left hβ_r, ← hV_sum]
  exact ⟨ht_mem, rfl, rfl, htd_mem, hφ_tilde, KktPerp_le_Xk k t₀ β hψ_K,
    isWeakNonlocalSys_of_posPart h_pos_sys hu_ne hv_ne⟩

/-- Theorem `\ref{T.mainResultmgeq3}` (`arXiv:2411.07951`, L1454–1468): for any `m ≥ 3`, `k ≥ 2`,
and `α ∈ ℝ`, there exists `βstar < -√2` such that for every `β ≤ βstar`, the reduced nonlocal
system `\eqref{2222}` admits a weak solution `(u_β, v_β)` of the form
`u_β = U + φ_β`, `v_β = ∑_{j=1}^k U_{\tilde{δ}_β, ξ_{β,j}} + ψ_β` with `φ_β ∈ \tilde{X}_k`,
`ψ_β ∈ X_k`, `‖φ_β‖ + ‖ψ_β‖ → 0`, `ξ_{β,j} → eDir k j`, and `\tilde{δ}_β ∈ (0, 1/e²)` satisfying
`\tilde{δ}_β^{1/2} |log \tilde{δ}_β| ~ -1 / β` as `β → -∞`. -/
theorem thm_mainResultmgeq3 {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) :
    ∃ βstar < -Real.sqrt 2,
      ∃ (φBeta ψBeta : ℝ → DotH1) (tildeDelta : ℝ → ℝ)
        (xiBeta : ℝ → Fin k → EuclideanSpace ℝ (Fin 3)),
        (∀ {β : ℝ}, β ≤ βstar →
          tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) ∧
          φBeta β ∈ tildeXk m k ∧
          ψBeta β ∈ Xk k ∧
          IsWeakNonlocalSys m k α β (U_D1p0 + φBeta β)
            ((∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β)) ∧
        Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) ∧
        (∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j))) ∧
        IsTheta atBot (fun β ↦ Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|)
          (fun β ↦ -1 / β) ∧
        Tendsto (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β))
          atBot (𝓝 (Real.sqrt (tStar k))) := by
  obtain ⟨βstar, hβstar, _, φBeta, ψBeta, tildeDelta, xiBeta, h_sol, h_norm, h_xi, h_th, h_lim⟩ :=
    thm_mainResultmgeq3_full hm hk α
  refine ⟨βstar, hβstar, φBeta, ψBeta, tildeDelta, xiBeta, fun {β} hβ ↦ ?_,
    h_norm, h_xi, h_th, h_lim⟩
  obtain ⟨_, _, _, htd, hφ, hψ, hsys⟩ := h_sol hβ
  exact ⟨htd, hφ, hψ, hsys⟩

/-- Theorem `\ref{T.mainResultIntro}` (`arXiv:2411.07951`, L507–527, with the body indexing
`uVec m k u_β v_β` of `\eqref{E.beta}` / L593 / L1443 / L1476): for all `m ≥ 2`, `k ≥ 2`, and
`α ∈ ℝ`, there exists `βstar < -√2` such that for every `β ≤ βstar`, the `m`-component competitive
critical system `\eqref{E.systemGeneralIntro}` with `couplingMatrix m α β` admits a finite-energy
solution with pairwise distinct components built from `u_β = U + φ_β` and the rotated `k`-bubble
polygons `v_β ∘ \mathscr{R}_{i,k}` with `‖φ_β‖ + ‖ψ_β‖ → 0`, `ξ_{β,j} → eDir k j`, and
`\tilde{δ}_β^{1/2} |log \tilde{δ}_β| ~ -1 / β` as `β → -∞`. -/
theorem thm_mainResultIntro {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (α : ℝ) :
    ∃ βstar < -Real.sqrt 2,
      ∃ (φBeta ψBeta : ℝ → DotH1) (tildeDelta : ℝ → ℝ)
        (xiBeta : ℝ → Fin k → EuclideanSpace ℝ (Fin 3)),
        (∀ {β : ℝ}, β ≤ βstar →
          let u := U_D1p0 + φBeta β
          let v := (∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β
          tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) ∧
          IsWeakSysM (couplingMatrix m α β) (uVec m k u v) ∧
          Function.Injective (uVec m k u v)) ∧
        Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) ∧
        (∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j))) ∧
        IsTheta atBot (fun β ↦ Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|)
          (fun β ↦ -1 / β) ∧
        Tendsto (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β))
          atBot (𝓝 (Real.sqrt (tStar k))) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · obtain ⟨β₁, hβ₁, φBeta, ψBeta, tildeDelta, xiBeta, h_sol, h_norm, h_xi, h_th, h_lim⟩ :=
      thm_mainResult2eq k hk
    have hU_pos := norm_U_D1p0_pos
    have hgap : 0 < (Real.sqrt 2 - 1) * ‖U_D1p0‖ := by
      have hs2 : 1 < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact mul_pos (by linarith) hU_pos
    obtain ⟨B_n, hB_n⟩ := Filter.eventually_atBot.mp
      ((Metric.tendsto_nhds.mp h_norm) ((Real.sqrt 2 - 1) * ‖U_D1p0‖ / 3) (by positivity))
    let βstar : ℝ := min β₁ B_n
    refine ⟨βstar, lt_of_le_of_lt (min_le_left _ _) hβ₁, φBeta, ψBeta, tildeDelta, xiBeta,
      fun {β} hβ_le ↦ ?_, h_norm, h_xi, h_th, h_lim⟩
    obtain ⟨htd, _, _, hsys2⟩ := h_sol (hβ_le.trans (min_le_left _ _))
    let u := U_D1p0 + φBeta β
    let V₀ := ∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)
    let v := V₀ + ψBeta β
    have hu0_eq : uVec 2 k u v 0 = v := by
      let _ : NeZero (2 - 1) := ⟨by decide⟩
      have h0 : (⟨0, (by decide : (0 : ℕ) < 2 - 1)⟩ : Fin (2 - 1)) = 0 := rfl
      exact (uVec_of_lt u v (by decide : (0 : ℕ) < 2 - 1)).trans
        ((congrArg (fun r ↦ Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (2 - 1) k r) v) h0).trans
          ((congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦ f v) (rotPolyOp_def 2 k 0).symm).trans
            (rotPolyOp_zero v)))
    have hu1_eq : uVec 2 k u v 1 = u := uVec_last (by omega) u v
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
      rcases x with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rw [isWeakSys2_def] at hsys2
    obtain ⟨hu_nn, hu_ne, hv_nn, hv_ne, hu_eq, hv_eq⟩ := hsys2
    have hsysM : IsWeakSysM (couplingMatrix 2 α β) (uVec 2 k u v) := by
      rw [isWeakSysM_def]
      intro i
      rcases hfin2 i with rfl | rfl
      · rw [hu0_eq]
        refine ⟨hv_nn, hv_ne, fun w ↦ ?_⟩
        rw [hv_eq w]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Fin.sum_univ_two, hu0_eq, hu1_eq,
          couplingMatrix_def 2 α β 0 0, ite_eq_left rfl,
          couplingMatrix_def 2 α β 0 1, ite_eq_right (by decide), ite_eq_left (by decide)]
        dsimp only [u, v, V₀]
        ring
      · rw [hu1_eq]
        refine ⟨hu_nn, hu_ne, fun w ↦ ?_⟩
        rw [hu_eq w]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Fin.sum_univ_two, hu0_eq, hu1_eq,
          couplingMatrix_def 2 α β 1 0, ite_eq_right (by decide), ite_eq_left (by decide),
          couplingMatrix_def 2 α β 1 1, ite_eq_left rfl]
        dsimp only [u, v, V₀]
        ring
    have hinj : Function.Injective (uVec 2 k u v) := by
      have hsm := hB_n β (hβ_le.trans (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsm
      have hV_sq : 2 * ‖U_D1p0‖ ^ 2 ≤ ‖V₀‖ ^ 2 := by
        have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
        have h_k : (k : ℝ) * ‖U_D1p0‖ ^ 2 ≤ ‖V₀‖ ^ 2 := by
          dsimp only [V₀]
          rw [← real_inner_self_eq_norm_sq (∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)),
            sum_inner]
          have h_each : ∀ j : Fin k, ‖U_D1p0‖ ^ 2 ≤
              ⟪bubbleD1p0 (tildeDelta β) (xiBeta β j),
                ∑ l : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β l)⟫_ℝ := fun j ↦ by
            classical
            rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              real_inner_self_eq_norm_sq, norm_bubbleD1p0 htd.1]
            have hoff : 0 ≤ ∑ l ∈ Finset.univ.erase j,
                ⟪bubbleD1p0 (tildeDelta β) (xiBeta β j),
                  bubbleD1p0 (tildeDelta β) (xiBeta β l)⟫_ℝ :=
              Finset.sum_nonneg fun l _ ↦ by
                rw [inner_bubbleD1p0 htd.1]
                have heq_i : (∫ x, bubble (tildeDelta β) (xiBeta β j) x ^ 5 *
                      embVal (bubbleD1p0 (tildeDelta β) (xiBeta β l)) x) =
                    ∫ x, bubble (tildeDelta β) (xiBeta β j) x ^ 5 *
                      bubble (tildeDelta β) (xiBeta β l) x :=
                  integral_congr_ae ((embVal_bubbleD1p0_ae htd.1 (xiBeta β l)).mono fun x hx ↦
                    congrArg (bubble (tildeDelta β) (xiBeta β j) x ^ 5 * ·) hx)
                rw [heq_i]
                exact integral_nonneg fun x ↦ mul_nonneg
                  (pow_nonneg (bubble_nonneg htd.1.le _ x) 5) (bubble_nonneg htd.1.le _ x)
            linarith only [hoff]
          refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ h_each j)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith only [hk2, h_k, sq_nonneg ‖U_D1p0‖]
      have hV_norm : Real.sqrt 2 * ‖U_D1p0‖ ≤ ‖V₀‖ := by
        rw [← Real.sqrt_sq (norm_nonneg V₀),
          ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * ‖U_D1p0‖)]
        exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt two_pos.le]; exact hV_sq)
      have hu_lt_v : ‖u‖ < ‖v‖ := by
        have h1 : ‖u‖ ≤ ‖U_D1p0‖ + ‖φBeta β‖ := norm_add_le _ _
        have h2 : ‖V₀‖ ≤ ‖v‖ + ‖ψBeta β‖ := by
          simpa only [v, add_neg_cancel_right, norm_neg] using norm_add_le v (-ψBeta β)
        linarith only [h1, h2, hV_norm, hsm, hgap, norm_nonneg (φBeta β), norm_nonneg (ψBeta β)]
      intro i₁ i₂ heq
      rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl
      · rfl
      · exfalso; rw [hu0_eq, hu1_eq] at heq; rw [heq] at hu_lt_v; exact lt_irrefl _ hu_lt_v
      · exfalso; rw [hu1_eq, hu0_eq] at heq; rw [heq] at hu_lt_v; exact lt_irrefl _ hu_lt_v
      · rfl
    exact ⟨htd, hsysM, hinj⟩
  · have hm_ge3 : 3 ≤ m := hm3
    obtain ⟨β₁, hβ₁, tBeta, φBeta, ψBeta, tildeDelta, xiBeta, h_sol, h_norm, h_xi, h_th, h_lim⟩ :=
      thm_mainResultmgeq3_full hm_ge3 hk α
    have ht0_pos := tStar_pos hk
    have ha : 0 < tStar k / 2 := by positivity
    have hab : tStar k / 2 < 3 * tStar k / 2 := by linarith
    have ht_ev : ∀ᶠ β in atBot, tBeta β ∈ Icc (tStar k / 2) (3 * tStar k / 2) :=
      (eventually_le_atBot β₁).mono fun _ hβ ↦ (h_sol hβ).1
    obtain ⟨B_inj, hB_inj⟩ := Filter.eventually_atBot.mp
      (uVec_ansatz_pairwise_ne hm_ge3 hk ha hab ht_ev h_norm)
    let βstar : ℝ := min β₁ B_inj
    refine ⟨βstar, lt_of_le_of_lt (min_le_left _ _) hβ₁, φBeta, ψBeta, tildeDelta, xiBeta,
      fun {β} hβ_le ↦ ?_, h_norm, h_xi, h_th, h_lim⟩
    have hβ1 : β ≤ β₁ := hβ_le.trans (min_le_left _ _)
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ1 hβ₁
    obtain ⟨ht_mem, htd_eq, hV_eq, htd_mem, hφ_tilde, hψ_Xk, h_nl⟩ := h_sol hβ1
    have ht_pos : 0 < tBeta β := ha.trans_le ht_mem.1
    have htδ_le1 : tBeta β * deltaBeta β ≤ 1 := by
      rw [← htd_eq]
      have h1 : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
      exact htd_mem.2.le.trans (div_le_one_of_le₀ h1 (by positivity))
    let u := U_D1p0 + φBeta β
    let v := (∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β
    have hu_sym : ∀ r : Fin (m - 1),
        Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) u = u := fun r ↦ by
      dsimp only [u]
      rw [lie_d1p0_map_add, d1p0Comp_U_D1p0, (mem_tildeXk_iff.mp hφ_tilde).2 r]
    have hv_Xk : v ∈ Xk k := by
      dsimp only [v]
      rw [← hV_eq]
      exact (Xk k).add_mem (VD1p0_mem_Xk hk ht_pos hβ htδ_le1) hψ_Xk
    have hv_sym : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) v = v :=
      (mem_Xk_iff.mp hv_Xk).2.2.1
    have hinj : Function.Injective (uVec m k u v) := by
      have hinj0 := hB_inj β (hβ_le.trans (min_le_right _ _))
      rwa [hV_eq] at hinj0
    exact ⟨htd_mem, isWeakSysM_of_isWeakNonlocalSys hm_ge3 (by omega) h_nl hu_sym hv_sym, hinj⟩

/-! ### 3. Reindexed Display-Order Companion for `\ref{T.mainResultIntro}` -/

/-- Coupling matrix placing the distinguished single-bubble component at index `0` (`u_1` in
1-based notation, matching L515 of `\ref{T.mainResultIntro}`). -/
def couplingMatrixIntro (m : ℕ) (α β : ℝ) (i j : Fin m) : ℝ :=
  if i = j then 1 else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then β else α

/-- Unfolding lemma for `couplingMatrixIntro`. -/
theorem couplingMatrixIntro_def (m : ℕ) (α β : ℝ) (i j : Fin m) :
    couplingMatrixIntro m α β i j =
      if i = j then 1 else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then β else α := by rfl

/-- Display-order `m`-component vector of L515 (`u_0 = u`, `u_i = v ∘ \mathscr{R}_{i-1,k}` for
`1 ≤ i < m`). -/
def uVecIntro (m k : ℕ) (u v : DotH1) (i : Fin m) : DotH1 :=
  if hi : (i : ℕ) = 0 then u
  else Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k ⟨(i : ℕ) - 1, by omega⟩) v

/-- Unfolding lemma for `uVecIntro`. -/
theorem uVecIntro_def (m k : ℕ) (u v : DotH1) (i : Fin m) :
    uVecIntro m k u v i =
      if hi : (i : ℕ) = 0 then u
      else Sobolev.d1p0CompLinearIsometryEquiv
        (rotPoly (m - 1) k ⟨(i : ℕ) - 1, by omega⟩) v := by rfl

private def introIndexEquiv {m : ℕ} (hm : 1 ≤ m) : Fin m ≃ Fin m where
  toFun i := if _ : (i : ℕ) = 0 then ⟨m - 1, by omega⟩ else ⟨(i : ℕ) - 1, by omega⟩
  invFun j := if _ : (j : ℕ) < m - 1 then ⟨(j : ℕ) + 1, by omega⟩ else ⟨0, by omega⟩
  left_inv i := by
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ↓reduceDIte, lt_self_iff_false]; exact Fin.ext h0.symm
    · have hlt : (i : ℕ) - 1 < m - 1 := by have := i.isLt; omega
      simp only [h0, ↓reduceDIte, hlt]
      exact Fin.ext (by dsimp only; omega)
  right_inv j := by
    by_cases hlt : (j : ℕ) < m - 1
    · have hne : (j : ℕ) + 1 ≠ 0 := by omega
      simp only [hlt, ↓reduceDIte, hne]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by dsimp only; have := j.isLt; omega)

private lemma uVecIntro_eq_comp {m k : ℕ} (hm : 2 ≤ m) (u v : DotH1) (i : Fin m) :
    uVecIntro m k u v i = uVec m k u v (introIndexEquiv (by omega) i) := by
  by_cases h0 : (i : ℕ) = 0
  · simp only [uVecIntro, introIndexEquiv, Equiv.coe_fn_mk, h0, ↓reduceDIte]
    exact (uVec_last (by omega) u v).symm
  · have hlt : (i : ℕ) - 1 < m - 1 := by have := i.isLt; omega
    simp only [uVecIntro, introIndexEquiv, Equiv.coe_fn_mk, h0, ↓reduceDIte]
    exact (uVec_of_lt (m := m) (k := k) u v (i := ⟨(i : ℕ) - 1, by omega⟩)
      (by dsimp only; exact hlt)).symm

private lemma couplingMatrixIntro_eq_comp {m : ℕ} (hm : 2 ≤ m) (α β : ℝ) (i j : Fin m) :
    couplingMatrixIntro m α β i j =
      couplingMatrix m α β (introIndexEquiv (by omega) i) (introIndexEquiv (by omega) j) := by
  let σ := introIndexEquiv (m := m) (by omega)
  have h0_iff (x : Fin m) :
      (x : ℕ) = 0 ↔ ((introIndexEquiv (m := m) (by omega) x : Fin m) : ℕ) + 1 = m := by
    by_cases hx : (x : ℕ) = 0
    · have heq : ((introIndexEquiv (m := m) (by omega) x : Fin m) : ℕ) = m - 1 :=
        congrArg Fin.val (dite_eq_left hx :
          introIndexEquiv (m := m) (by omega) x = ⟨m - 1, by omega⟩)
      rw [heq]; omega
    · have heq : ((introIndexEquiv (m := m) (by omega) x : Fin m) : ℕ) = (x : ℕ) - 1 :=
        congrArg Fin.val (dite_eq_right hx :
          introIndexEquiv (m := m) (by omega) x = ⟨(x : ℕ) - 1, by omega⟩)
      rw [heq]; have := x.isLt; omega
  rw [couplingMatrixIntro, couplingMatrix_def]
  by_cases hij : i = j
  · subst hij; simp
  · have hσ : introIndexEquiv (m := m) (by omega) i ≠
        introIndexEquiv (m := m) (by omega) j := fun h ↦ hij (σ.injective h)
    simp only [hij, hσ, ↓reduceIte, h0_iff]

/-- Display-order companion to `thm_mainResultIntro`: the index order `(u, v, v ∘ \mathscr{R}_1,
..., v ∘ \mathscr{R}_{m-2})` of L515 solves the corresponding reindexed system with
`couplingMatrixIntro m α β`. -/
theorem thm_mainResultIntro_reindexed {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (α : ℝ) :
    ∃ βstar < -Real.sqrt 2,
      ∃ (φBeta ψBeta : ℝ → DotH1) (tildeDelta : ℝ → ℝ)
        (xiBeta : ℝ → Fin k → EuclideanSpace ℝ (Fin 3)),
        (∀ {β : ℝ}, β ≤ βstar →
          let u := U_D1p0 + φBeta β
          let v := (∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β
          tildeDelta β ∈ Ioo (0 : ℝ) (1 / Real.exp 1 ^ 2) ∧
          IsWeakSysM (couplingMatrixIntro m α β) (uVecIntro m k u v) ∧
          Function.Injective (uVecIntro m k u v)) ∧
        Tendsto (fun β ↦ ‖φBeta β‖ + ‖ψBeta β‖) atBot (𝓝 0) ∧
        (∀ j : Fin k, Tendsto (fun β ↦ xiBeta β j) atBot (𝓝 (eDir k j))) ∧
        IsTheta atBot (fun β ↦ Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|)
          (fun β ↦ -1 / β) ∧
        Tendsto (fun β ↦ (Real.sqrt (tildeDelta β) * |Real.log (tildeDelta β)|) / (-1 / β))
          atBot (𝓝 (Real.sqrt (tStar k))) := by
  obtain ⟨βstar, hβstar, φBeta, ψBeta, tildeDelta, xiBeta, h_sol, h_norm, h_xi, h_th, h_lim⟩ :=
    thm_mainResultIntro hm hk α
  let σ := introIndexEquiv (m := m) (by omega)
  refine ⟨βstar, hβstar, φBeta, ψBeta, tildeDelta, xiBeta, fun {β} hβ_le ↦ ?_,
    h_norm, h_xi, h_th, h_lim⟩
  obtain ⟨htd, hsys, hinj⟩ := h_sol hβ_le
  let u := U_D1p0 + φBeta β
  let v := (∑ j : Fin k, bubbleD1p0 (tildeDelta β) (xiBeta β j)) + ψBeta β
  have h_comp : uVecIntro m k u v = uVec m k u v ∘ σ :=
    funext (uVecIntro_eq_comp hm u v)
  refine ⟨htd, ?_, ?_⟩
  · rw [isWeakSysM_def] at hsys ⊢
    intro i
    obtain ⟨hnn, hne, heq⟩ := hsys (σ i)
    rw [uVecIntro_eq_comp hm u v i]
    refine ⟨hnn, hne, fun w ↦ ?_⟩
    rw [heq w]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [uVecIntro_eq_comp hm u v j, couplingMatrixIntro_eq_comp hm α β i j]
  · rw [h_comp]
    exact hinj.comp σ.injective

end Papers.arxiv_2411_07951

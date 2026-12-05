module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v1), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01567.DynamicRegret
public import Papers.arxiv_2402_01567.LowerBounds
public import Papers.arxiv_2402_01567.Optimization
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Optimization-Guarantee Separation Against Baselines (`arXiv:2402.01567v1`)

Comparison of the OLU optimization-guarantee functional `oluObjective` (`∑_{t=1}^T ⟪g_t, u_{t-1}⟫ +
R_T(u_{0:T-1})`) and its 1D counterpart `oluObjective1D` across clipped discounted FTRL (Adam with
`β_1 = β_2 = β`), non-momentum learners (SGD, AdaGrad), and undiscounted clipped FTRL (`β = 1`) on
the 2D benchmark construction and the 1D sparse non-stationary hinge-gradient sequence from Ahn,
Zhang, Kook, and Dai (`arXiv:2402.01567v1`), proved under standard Lean axioms.

## Main declarations

- **2D benchmark dynamic-regret and OLU bounds**: `lowerBound_dftrlClip_dynamicRegret_nonneg`,
  `lowerBound_dftrlClip_oluObjective_ge_neg_horizon`, `lowerBound_dftrlClip_dynamicRegret_le`,
  `lowerBound_dftrlClip_oluObjective_bounds`.
- **Asymptotic Adam separation on the 2D benchmark**: `cor_opt_adam_isBigO`, `cor_opt_adam`,
  `cor_opt_adam_const_schedule`, `cor_opt`, `cor_opt_strict_separation`.
- **1D sparse non-stationary gradient model**: `sparseNonstationaryGrad`,
  `sparseNonstationaryComp`, `sum_sparseNonstationaryGrad_mul_comp`,
  `oluObjective1D_sparseNonstationary_adam_le`.

## Source correspondence

- `main_ICML.tex` `\label{sec:abstract}` (L525–533), `\label{rhs}` (L530), `\label{cor:opt}`
  (L534–544): `cor_opt_adam_isBigO`, `cor_opt_adam`, `cor_opt_adam_const_schedule`, `cor_opt`,
  `cor_opt_strict_separation` (combining `cor_opt_noMomentum` and `cor_opt_noDiscounting` from
  `LowerBounds.lean` with `thm_dftrl_clip_explicit` from `DynamicRegret.lean`).
- `main_ICML.tex` `\label{sec:concrete}` (L618–649), `\label{gt_abstract}` (L621–626),
  `\label{rhs-1d}` (L630–648): `sparseNonstationaryGrad`, `sparseNonstationaryComp`,
  `sum_sparseNonstationaryGrad_mul_comp`, `oluObjective1D_sparseNonstationary_adam_le`.

## Formalization Notes

None in this module (uses the coordinate-wise path-length `≤ 2` benchmark from `LowerBounds.lean`;
see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_01567

open Filter Asymptotics
open scoped BigOperators InnerProductSpace

/-! ### Non-asymptotic bounds on the 2D lower-bound benchmark -/

private lemma dftrlClipVec_one_mem_unitBox2D
    (α β : ℝ) (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    dftrlClipVec 1 α β v m ∈ unitBox2D := by
  rw [mem_unitBox2D_iff]
  intro i
  rw [dftrlClipVec_apply]
  exact Set.mem_Icc.mpr (abs_le.mp (abs_dftrlClip_le zero_le_one α β (fun s ↦ v s i) m))

private lemma maxAbsOn_lowerBoundLoss_coord_le_one (T : ℕ) (i : Fin 2) :
    maxAbsOn (fun t ↦ lowerBoundLoss T t i) T ≤ 1 := by
  rw [maxAbsOn_le_iff zero_le_one]
  intro t ht
  have hnorm : ‖lowerBoundLoss T t‖ = 1 := lowerBoundLoss_norm_eq_one (Finset.mem_Icc.mp ht).1
  simpa [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le (lowerBoundLoss T t) i

/-- On `(lowerBoundLoss T, lowerBoundComp T)`, clipped discounted FTRL on `[-1, 1]^2` always incurs
nonnegative dynamic regret because `lowerBoundComp T (t - 1)` minimizes `⟪v_t, ·⟫` over
`unitBox2D`. -/
theorem lowerBound_dftrlClip_dynamicRegret_nonneg (T : ℕ) (α β : ℝ) :
    0 ≤ dynamicRegret (lowerBoundLoss T) (dftrlClipVec 1 α β (lowerBoundLoss T))
      (lowerBoundComp T) T := by
  rw [dynamicRegret_eq_sum]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have hmin := (isMinOn_iff.mp (lowerBoundComp_isMinOn ht))
    (dftrlClipVec 1 α β (lowerBoundLoss T) (t - 1))
    (dftrlClipVec_one_mem_unitBox2D α β (lowerBoundLoss T) (t - 1))
  rw [inner_sub_right]
  linarith

/-- On `(lowerBoundLoss T, lowerBoundComp T)`, clipped discounted FTRL on `[-1, 1]^2` satisfies
`oluObjective ≥ -T`. -/
theorem lowerBound_dftrlClip_oluObjective_ge_neg_horizon (T : ℕ) (α β : ℝ) :
    -(T : ℝ) ≤ oluObjective (lowerBoundLoss T) (dftrlClipVec 1 α β (lowerBoundLoss T))
      (lowerBoundComp T) T := by
  rw [oluObjective_eq, sum_inner_lowerBoundLoss_lowerBoundComp]
  linarith [lowerBound_dftrlClip_dynamicRegret_nonneg T α β]

/-- Explicit non-asymptotic dynamic-regret upper bound for `dftrlClipVec 1 1 β` (`0 < β < 1`,
`1 ≤ T`) on `(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_dftrlClip_dynamicRegret_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    dynamicRegret (lowerBoundLoss T) (dftrlClipVec 1 1 β (lowerBoundLoss T))
      (lowerBoundComp T) T ≤
      8 / Real.sqrt (1 - β) + 4 / (1 - β) + 8 * Real.sqrt (1 - β) * (T : ℝ) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hcoord : ∀ i : Fin 2,
      dynamicRegret1D (fun t ↦ lowerBoundLoss T t i)
        (fun t ↦ dftrlClipVec 1 1 β (lowerBoundLoss T) t i)
        (fun t ↦ lowerBoundComp T t i) T ≤
        4 / Real.sqrt (1 - β) + 2 / (1 - β) + 4 * Real.sqrt (1 - β) * (T : ℝ) := by
    intro i
    rw [show (fun t ↦ dftrlClipVec 1 1 β (lowerBoundLoss T) t i) =
        dftrlClip 1 1 β (fun t ↦ lowerBoundLoss T t i) from
      funext fun t ↦ dftrlClipVec_apply 1 1 β (lowerBoundLoss T) t i]
    have hu : ∀ t < T, |lowerBoundComp T t i| ≤ 1 := fun t _ ↦
      abs_le.mpr (Set.mem_Icc.mp (mem_unitBox2D_iff.mp (lowerBoundComp_mem_unitBox2D T t) i))
    have hreg := thm_dftrl_clip_explicit zero_lt_one hβ0 hβ1 hT
      (fun t ↦ lowerBoundLoss T t i) (fun t ↦ lowerBoundComp T t i) hu
    have hG : maxAbsOn (fun t ↦ lowerBoundLoss T t i) T ≤ 1 :=
      maxAbsOn_lowerBoundLoss_coord_le_one T i
    have hG0 : 0 ≤ maxAbsOn (fun t ↦ lowerBoundLoss T t i) T := maxAbsOn_nonneg _ T
    have hP : Optimization.pathLength (fun t ↦ lowerBoundComp T t i) T ≤ 2 :=
      lowerBoundComp_coord_pathLength_le_two T i
    have hP0 : 0 ≤ Optimization.pathLength (fun t ↦ lowerBoundComp T t i) T :=
      Optimization.pathLength_nonneg _ T
    have ht1 : 4 * (1 * maxAbsOn (fun t ↦ lowerBoundLoss T t i) T / Real.sqrt (1 - β)) ≤
        4 / Real.sqrt (1 - β) := by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hG (Real.sqrt_nonneg _)) (by norm_num)).trans_eq (by ring)
    have ht2 : maxAbsOn (fun t ↦ lowerBoundLoss T t i) T *
        Optimization.pathLength (fun t ↦ lowerBoundComp T t i) T / (1 - β) ≤ 2 / (1 - β) :=
      div_le_div_of_nonneg_right (by nlinarith) h1β.le
    have ht3 : 4 * (Real.sqrt (1 - β) * 1 * maxAbsOn (fun t ↦ lowerBoundLoss T t i) T * (T : ℝ)) ≤
        4 * Real.sqrt (1 - β) * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hG
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (mul_nonneg (Real.sqrt_nonneg (1 - β)) (Nat.cast_nonneg T)))
      linarith [show 4 * (Real.sqrt (1 - β) * (T : ℝ)) *
          maxAbsOn (fun t ↦ lowerBoundLoss T t i) T =
        4 * (Real.sqrt (1 - β) * 1 * maxAbsOn (fun t ↦ lowerBoundLoss T t i) T * (T : ℝ)) by ring,
        show 4 * (Real.sqrt (1 - β) * (T : ℝ)) * 1 = 4 * Real.sqrt (1 - β) * (T : ℝ) by ring]
    linarith
  rw [dynamicRegret_eq_sum_coords, Fin.sum_univ_two]
  have hsum_rhs : (4 / Real.sqrt (1 - β) + 2 / (1 - β) + 4 * Real.sqrt (1 - β) * (T : ℝ)) +
      (4 / Real.sqrt (1 - β) + 2 / (1 - β) + 4 * Real.sqrt (1 - β) * (T : ℝ)) =
      8 / Real.sqrt (1 - β) + 4 / (1 - β) + 8 * Real.sqrt (1 - β) * (T : ℝ) := by ring
  linarith [hcoord 0, hcoord 1, hsum_rhs]

private lemma sqrt_rpow_neg_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ (-(2 / 3 : ℝ))) = x ^ (-(1 / 3 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- Two-sided `O(T^{2/3})` sandwich around `-T` for `oluObjective` of `dftrlClipVec 1 1 β` with
`β = 1 - c T^{-2/3} > 0` on `(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem lowerBound_dftrlClip_oluObjective_bounds {c : ℝ} (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hβ : 0 < 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ))) :
    let β := 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ));
    -(T : ℝ) ≤ oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 β (lowerBoundLoss T))
      (lowerBoundComp T) T ∧
    oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 β (lowerBoundLoss T))
      (lowerBoundComp T) T ≤
      -(T : ℝ) + (8 / Real.sqrt c + 4 / c + 8 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
  intro β
  refine ⟨lowerBound_dftrlClip_oluObjective_ge_neg_horizon T 1 β, ?_⟩
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hβ1 : β < 1 := by
    dsimp [β]
    linarith [mul_pos hc (Real.rpow_pos_of_pos hT_pos (-(2 / 3 : ℝ)))]
  have hreg := lowerBound_dftrlClip_dynamicRegret_le hβ hβ1 hT
  have h1β : 1 - β = c * (T : ℝ) ^ (-(2 / 3 : ℝ)) := by
    dsimp [β]
    ring
  have hsq : Real.sqrt (1 - β) = Real.sqrt c * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [h1β, Real.sqrt_mul hc.le, sqrt_rpow_neg_two_thirds hT_pos.le]
  have ht1 : 8 / Real.sqrt (1 - β) ≤ (8 / Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hsq, div_mul_eq_div_div, div_eq_mul_inv (8 / Real.sqrt c), ← Real.rpow_neg hT_pos.le,
      neg_neg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3))
      (by positivity)
  have ht2 : 4 / (1 - β) = (4 / c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [h1β, div_mul_eq_div_div, div_eq_mul_inv (4 / c), ← Real.rpow_neg hT_pos.le, neg_neg]
  have ht3 : 8 * Real.sqrt (1 - β) * (T : ℝ) = (8 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hsq, show 8 * (Real.sqrt c * (T : ℝ) ^ (-(1 / 3 : ℝ))) * (T : ℝ) =
      (8 * Real.sqrt c) * ((T : ℝ) ^ (-(1 / 3 : ℝ)) * (T : ℝ)) by ring]
    congr 1
    (conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)])
    rw [← Real.rpow_add hT_pos]
    norm_num
  rw [oluObjective_eq, sum_inner_lowerBoundLoss_lowerBoundComp]
  have hrhs : (8 / Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) + (4 / c) * (T : ℝ) ^ (2 / 3 : ℝ) +
      (8 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) =
      (8 / Real.sqrt c + 4 / c + 8 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by ring
  linarith [hreg, ht1, ht2, ht3, hrhs]

/-! ### Asymptotic `-T + o(T)` separation -/

private lemma rpow_two_thirds_isLittleO_id :
    (fun T : ℕ ↦ (T : ℝ) ^ (2 / 3 : ℝ)) =o[atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (Nat.ceil (ε⁻¹ ^ 3) + 1)] with T hT
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le : ε⁻¹ ^ (3 : ℝ) ≤ (T : ℝ) := by
    rw [show ε⁻¹ ^ (3 : ℝ) = ε⁻¹ ^ (3 : ℕ) by norm_cast]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : Nat.ceil (ε⁻¹ ^ 3) ≤ T))
  have h13 : (T : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε := by
    have hpow := Real.rpow_le_rpow (by positivity) hinv_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (inv_nonneg.mpr hε.le), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpow
    rw [Real.rpow_neg hT_pos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hT_pos _) hε).mpr hpow
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _), Real.norm_of_nonneg hT_pos.le,
    show (2 / 3 : ℝ) = -(1 / 3 : ℝ) + 1 by norm_num, Real.rpow_add hT_pos, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right h13 hT_pos.le

private lemma eventually_rpow_neg_two_thirds_lt {C : ℝ} (hC : 0 < C) :
    ∀ᶠ T : ℕ in atTop, C * (T : ℝ) ^ (-(2 / 3 : ℝ)) < 1 := by
  filter_upwards [eventually_ge_atTop (Nat.ceil ((2 * C) ^ (3 / 2 : ℝ)) + 1)] with T hT
  have hT_gt : (2 * C) ^ (3 / 2 : ℝ) < (T : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (by omega))
  have hT_pos : 0 < (T : ℝ) := lt_trans (by positivity) hT_gt
  have hpow := Real.rpow_lt_rpow (by positivity) hT_gt (by norm_num : (0 : ℝ) < 2 / 3)
  rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
    Real.rpow_one] at hpow
  have hprod : (2 * C) * (T : ℝ) ^ (-(2 / 3 : ℝ)) < 1 := by
    refine (mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hT_pos _)).trans_eq ?_
    rw [← Real.rpow_add hT_pos, show (2 / 3 : ℝ) + -(2 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
  linarith [mul_pos hC (Real.rpow_pos_of_pos hT_pos (-(2 / 3 : ℝ)))]

/-- Under `β_T < 1` eventually and `1 - β_T = Θ(T^{-2/3})`, `β_T ∈ (0, 1)` holds eventually and the
excess OLU objective `oluObjective - (-T)` of `dftrlClipVec 1 1 (β T)` on `(lowerBoundLoss T,
lowerBoundComp T)` is `O(T^{2/3})`. -/
theorem cor_opt_adam_isBigO {β : ℕ → ℝ} (hβ_lt : ∀ᶠ T in atTop, β T < 1)
    (hβ_theta : (fun T : ℕ ↦ 1 - β T) =Θ[atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-(2 / 3 : ℝ)))) :
    (∀ᶠ T in atTop, 0 < β T ∧ β T < 1) ∧
      (fun T : ℕ ↦
        oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
          (lowerBoundComp T) T - (-(T : ℝ))) =O[atTop]
        (fun T : ℕ ↦ (T : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨c₂, hc₂_pos, hc₂_ev⟩ := isBigO_iff'.mp hβ_theta.isBigO
  obtain ⟨c₁, hc₁_pos, hc₁_ev⟩ := isBigO_iff''.mp hβ_theta.isBigO_symm
  have hev_beta : ∀ᶠ T in atTop, 0 < β T ∧ β T < 1 := by
    filter_upwards [hβ_lt, hc₂_ev, eventually_rpow_neg_two_thirds_lt hc₂_pos] with T hlt hup hsmall
    have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    rw [Real.norm_of_nonneg (sub_pos.mpr hlt).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hT0 _)] at hup
    exact ⟨by linarith, hlt⟩
  refine ⟨hev_beta,
    isBigO_iff'.mpr ⟨8 / Real.sqrt c₁ + 4 / c₁ + 8 * Real.sqrt c₂, by positivity, ?_⟩⟩
  filter_upwards [hev_beta, hc₂_ev, hc₁_ev, eventually_ge_atTop 1] with T hβ_in hup hlo hT1
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hT_ge1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT1
  have h1β_pos : 0 < 1 - β T := sub_pos.mpr hβ_in.2
  rw [Real.norm_of_nonneg h1β_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)] at hup
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _),
    Real.norm_of_nonneg h1β_pos.le] at hlo
  have hdiff_eq : oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
      (lowerBoundComp T) T - (-(T : ℝ)) =
      dynamicRegret (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
        (lowerBoundComp T) T := by
    rw [oluObjective_eq, sum_inner_lowerBoundLoss_lowerBoundComp]; ring
  rw [hdiff_eq,
    Real.norm_of_nonneg (lowerBound_dftrlClip_dynamicRegret_nonneg T 1 (β T)),
    Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)]
  have hreg := lowerBound_dftrlClip_dynamicRegret_le hβ_in.1 hβ_in.2 hT1
  have hsq_lo : Real.sqrt c₁ * (T : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt (1 - β T) := by
    have hs := Real.sqrt_le_sqrt hlo
    rwa [Real.sqrt_mul hc₁_pos.le, sqrt_rpow_neg_two_thirds hT_pos.le] at hs
  have hsq_up : Real.sqrt (1 - β T) ≤ Real.sqrt c₂ * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hs := Real.sqrt_le_sqrt hup
    rwa [Real.sqrt_mul hc₂_pos.le, sqrt_rpow_neg_two_thirds hT_pos.le] at hs
  have ht1 : 8 / Real.sqrt (1 - β T) ≤ (8 / Real.sqrt c₁) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hd : 8 / Real.sqrt (1 - β T) ≤ 8 / (Real.sqrt c₁ * (T : ℝ) ^ (-(1 / 3 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (Real.sqrt_pos.mpr hc₁_pos) (Real.rpow_pos_of_pos hT_pos _)) hsq_lo
    refine hd.trans ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv (8 / Real.sqrt c₁), ← Real.rpow_neg hT_pos.le, neg_neg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3))
      (by positivity)
  have ht2 : 4 / (1 - β T) ≤ (4 / c₁) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hd : 4 / (1 - β T) ≤ 4 / (c₁ * (T : ℝ) ^ (-(2 / 3 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num)
        (mul_pos hc₁_pos (Real.rpow_pos_of_pos hT_pos _)) hlo
    refine hd.trans_eq ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv (4 / c₁), ← Real.rpow_neg hT_pos.le, neg_neg]
  have ht3 : 8 * Real.sqrt (1 - β T) * (T : ℝ) ≤ (8 * Real.sqrt c₂) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hm : 8 * Real.sqrt (1 - β T) * (T : ℝ) ≤
        8 * (Real.sqrt c₂ * (T : ℝ) ^ (-(1 / 3 : ℝ))) * (T : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_up (by norm_num)) hT_pos.le
    refine hm.trans_eq ?_
    rw [show 8 * (Real.sqrt c₂ * (T : ℝ) ^ (-(1 / 3 : ℝ))) * (T : ℝ) =
      (8 * Real.sqrt c₂) * ((T : ℝ) ^ (-(1 / 3 : ℝ)) * (T : ℝ)) by ring]
    congr 1
    (conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)])
    rw [← Real.rpow_add hT_pos]
    norm_num
  linarith

/-- **Adam `-T + o(T)` optimization guarantee on the 2D benchmark**: if `β_T < 1` eventually and
`1 - β_T = Θ(T^{-2/3})`, then clipped discounted FTRL `dftrlClipVec 1 1 (β T)` achieves
`oluObjective = -T + o(T)` on `(lowerBoundLoss T, lowerBoundComp T)`. -/
theorem cor_opt_adam {β : ℕ → ℝ} (hβ_lt : ∀ᶠ T in atTop, β T < 1)
    (hβ_theta : (fun T : ℕ ↦ 1 - β T) =Θ[atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-(2 / 3 : ℝ)))) :
    (fun T : ℕ ↦
      oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
        (lowerBoundComp T) T - (-(T : ℝ))) =o[atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  obtain ⟨_, hBigO⟩ := cor_opt_adam_isBigO hβ_lt hβ_theta
  obtain ⟨C, hC_pos, hC_ev⟩ := isBigO_iff'.mp hBigO
  rw [isLittleO_iff]
  intro ε hε
  have hlittle := (isLittleO_iff.mp rpow_two_thirds_isLittleO_id) (div_pos hε hC_pos)
  filter_upwards [hC_ev, hlittle] with T h1 h2
  calc
    ‖oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
        (lowerBoundComp T) T - -(T : ℝ)‖
        ≤ C * ‖(T : ℝ) ^ (2 / 3 : ℝ)‖ := h1
    _ ≤ C * ((ε / C) * ‖(T : ℝ)‖) := mul_le_mul_of_nonneg_left h2 hC_pos.le
    _ = ε * ‖(T : ℝ)‖ := by field_simp [ne_of_gt hC_pos]

/-- Explicit non-vacuity instantiation of `cor_opt_adam` on the canonical schedule
`β_T = 1 - c T^{-2/3}` (`c > 0`). -/
theorem cor_opt_adam_const_schedule {c : ℝ} (hc : 0 < c) :
    let β : ℕ → ℝ := fun T ↦ 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ))
    (∀ᶠ T in atTop, 0 < β T ∧ β T < 1) ∧
      ((fun T : ℕ ↦ 1 - β T) =Θ[atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-(2 / 3 : ℝ)))) ∧
      ((fun T : ℕ ↦
        oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
          (lowerBoundComp T) T - (-(T : ℝ))) =o[atTop] (fun T : ℕ ↦ (T : ℝ))) := by
  intro β
  have hβ_lt : ∀ᶠ T in atTop, β T < 1 := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    dsimp [β]
    linarith [mul_pos hc (Real.rpow_pos_of_pos hT_pos (-(2 / 3 : ℝ)))]
  have htheta : (fun T : ℕ ↦ 1 - β T) =Θ[atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-(2 / 3 : ℝ))) := by
    refine ⟨isBigO_iff'.mpr ⟨c, hc, ?_⟩, isBigO_iff'.mpr ⟨c⁻¹, inv_pos.mpr hc, ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 1] with T _
      dsimp [β]
      rw [sub_sub_cancel, abs_mul, abs_of_pos hc]
    · filter_upwards [eventually_ge_atTop 1] with T _
      dsimp [β]
      rw [sub_sub_cancel, abs_mul, abs_of_pos hc, inv_mul_cancel_left₀ (ne_of_gt hc)]
  exact ⟨(cor_opt_adam_isBigO hβ_lt htheta).1, htheta, cor_opt_adam hβ_lt htheta⟩

/-- **Combined three-part optimization-guarantee comparison on `(lowerBoundLoss, lowerBoundComp)`**:
1. **Adam** (`dftrlClipVec 1 1 (β T)` with `β_T < 1` eventually and `1 - β_T = Θ(T^{-2/3})`)
   achieves `oluObjective = -T + o(T)`.
2. **No momentum** (`noMomentumUpdate`, including SGD and AdaGrad) incurs `oluObjective ≥ -3`.
3. **No discounting** (`dftrlClipVec 1 α 1`, `α ≥ 0`) incurs `oluObjective ≥ -T / 2 - 3 / 2`. -/
theorem cor_opt {β : ℕ → ℝ} (hβ_lt : ∀ᶠ T in atTop, β T < 1)
    (hβ_theta : (fun T : ℕ ↦ 1 - β T) =Θ[atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ((fun T : ℕ ↦
        oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
          (lowerBoundComp T) T - (-(T : ℝ))) =o[atTop] (fun T : ℕ ↦ (T : ℝ))) ∧
      (∀ (T : ℕ) (αVec : ℕ → Fin 2 → ℝ),
        -3 ≤ oluObjective (lowerBoundLoss T) (noMomentumUpdate αVec (lowerBoundLoss T))
          (lowerBoundComp T) T) ∧
      (∀ (T : ℕ) {α : ℝ}, 0 ≤ α →
        -(T : ℝ) / 2 - 3 / 2 ≤ oluObjective (lowerBoundLoss T)
          (dftrlClipVec 1 α 1 (lowerBoundLoss T)) (lowerBoundComp T) T) :=
  ⟨cor_opt_adam hβ_lt hβ_theta, cor_opt_noMomentum, fun T {_} hα ↦ cor_opt_noDiscounting T hα⟩

/-- Eventual strict dominance of Adam (`dftrlClipVec 1 1 (β T)` with `1 - β_T = Θ(T^{-2/3})`) over
both undiscounted clipped FTRL (`β = 1`) and all non-momentum learners on `(lowerBoundLoss T,
lowerBoundComp T)`. -/
theorem cor_opt_strict_separation {β : ℕ → ℝ} (hβ_lt : ∀ᶠ T in atTop, β T < 1)
    (hβ_theta : (fun T : ℕ ↦ 1 - β T) =Θ[atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ∀ᶠ T in atTop,
      (∀ {α : ℝ}, 0 ≤ α →
        oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
          (lowerBoundComp T) T <
        oluObjective (lowerBoundLoss T) (dftrlClipVec 1 α 1 (lowerBoundLoss T))
          (lowerBoundComp T) T) ∧
      (∀ αVec : ℕ → Fin 2 → ℝ,
        oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
          (lowerBoundComp T) T <
        oluObjective (lowerBoundLoss T) (noMomentumUpdate αVec (lowerBoundLoss T))
          (lowerBoundComp T) T) := by
  have ho := (isLittleO_iff.mp (cor_opt_adam hβ_lt hβ_theta)) (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [ho, eventually_ge_atTop 1] with T h quarter_pos
  have hT_ge1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr quarter_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h
  have hupper : oluObjective (lowerBoundLoss T) (dftrlClipVec 1 1 (β T) (lowerBoundLoss T))
      (lowerBoundComp T) T ≤ -(3 / 4 : ℝ) * (T : ℝ) := by
    linarith [(abs_le.mp h).2]
  refine ⟨fun {α} hα ↦ ?_, fun αVec ↦ ?_⟩
  · linarith [lowerBound_dftrlClip_oluObjective_ge T hα]
  · rw [lowerBound_noMomentum_oluObjective_eq_zero]
    linarith

/-! ### 1D sparse non-stationary gradient model -/

/-- Abstract 1D sparse non-stationary gradient sequence `g_t = (1 - λ) 1_{active(t)}` for `t ≤ τ`
and `g_t = -λ 1_{active(t)}` for `t > τ`. -/
def sparseNonstationaryGrad (lam : ℝ) (active : ℕ → Bool) (τ t : ℕ) : ℝ :=
  if active t then (if t ≤ τ then 1 - lam else -lam) else 0

theorem sparseNonstationaryGrad_def :
    sparseNonstationaryGrad = fun lam active τ t ↦
      if active t then (if t ≤ τ then 1 - lam else -lam) else 0 := by rfl

@[simp, grind =]
theorem sparseNonstationaryGrad_apply (lam : ℝ) (active : ℕ → Bool) (τ t : ℕ) :
    sparseNonstationaryGrad lam active τ t =
      if active t then (if t ≤ τ then 1 - lam else -lam) else 0 := by rfl

/-- Sign-flipping comparator `u_t = -1` for `t < τ` and `u_t = 1` for `t ≥ τ` on `[-1, 1]`. -/
def sparseNonstationaryComp (τ t : ℕ) : ℝ :=
  if t < τ then -1 else 1

theorem sparseNonstationaryComp_def :
    sparseNonstationaryComp = fun τ t ↦ if t < τ then -1 else 1 := by rfl

@[simp, grind =]
theorem sparseNonstationaryComp_apply (τ t : ℕ) :
    sparseNonstationaryComp τ t = if t < τ then -1 else 1 := by rfl

/-- When every round `1 ≤ t ≤ T` (`τ ≤ T`) is active on coordinate `1`, the comparator baseline sum
equals `-(1 - λ) τ - λ (T - τ) = -λ T - (1 - 2 λ) τ`. -/
theorem sum_sparseNonstationaryGrad_mul_comp (lam : ℝ) {τ T : ℕ} (hτ : τ ≤ T) :
    (∑ t ∈ Finset.Icc 1 T,
      sparseNonstationaryGrad lam (fun _ ↦ true) τ t * sparseNonstationaryComp τ (t - 1)) =
      -lam * (T : ℝ) - (1 - 2 * lam) * (τ : ℝ) := by
  have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + 1) T) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
  have hunion : Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) T = Finset.Icc 1 T := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj]
  have hs1 : (∑ t ∈ Finset.Icc 1 τ,
      sparseNonstationaryGrad lam (fun _ ↦ true) τ t * sparseNonstationaryComp τ (t - 1)) =
      -(1 - lam) * (τ : ℝ) := by
    have heq : ∀ t ∈ Finset.Icc 1 τ,
        sparseNonstationaryGrad lam (fun _ ↦ true) τ t * sparseNonstationaryComp τ (t - 1) =
          -(1 - lam) := fun t ht ↦ by
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htτ⟩
      have hlt : t - 1 < τ := by omega
      simp [htτ, hlt]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc,
      show τ + 1 - 1 = τ by omega, nsmul_eq_mul]
    ring
  have hs2 : (∑ t ∈ Finset.Icc (τ + 1) T,
      sparseNonstationaryGrad lam (fun _ ↦ true) τ t * sparseNonstationaryComp τ (t - 1)) =
      -lam * ((T : ℝ) - (τ : ℝ)) := by
    have heq : ∀ t ∈ Finset.Icc (τ + 1) T,
        sparseNonstationaryGrad lam (fun _ ↦ true) τ t * sparseNonstationaryComp τ (t - 1) =
          -lam := fun t ht ↦ by
      rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
      have hnle : ¬ (t ≤ τ) := by omega
      have hnlt : ¬ (t - 1 < τ) := by omega
      simp [hnle, hnlt]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc,
      show T + 1 - (τ + 1) = T - τ by omega, nsmul_eq_mul, Nat.cast_sub hτ]
    ring
  rw [hs1, hs2]
  ring

private lemma pathLength_sparseNonstationaryComp_le_two (τ T : ℕ) :
    Optimization.pathLength (sparseNonstationaryComp τ) T ≤ 2 := by
  rw [Optimization.pathLength_def]
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp [sparseNonstationaryComp_apply]
  · by_cases hτT : τ < T
    · have hmem : τ - 1 ∈ Finset.range (T - 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero : ∑ t ∈ (Finset.range (T - 1)).erase (τ - 1),
          ‖sparseNonstationaryComp τ (t + 1) - sparseNonstationaryComp τ t‖ = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rcases Finset.mem_erase.mp ht with ⟨hne, _⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : t + 1 < τ := by omega
          have h2 : t < τ := by omega
          simp [sparseNonstationaryComp_apply, h1, h2]
        · have h1 : ¬ (t + 1 < τ) := by omega
          have h2 : ¬ (t < τ) := by omega
          simp [sparseNonstationaryComp_apply, h1, h2]
      have hjump : ‖sparseNonstationaryComp τ ((τ - 1) + 1) -
          sparseNonstationaryComp τ (τ - 1)‖ = 2 := by
        have h1 : ¬ ((τ - 1) + 1 < τ) := by omega
        have h2 : τ - 1 < τ := by omega
        rw [sparseNonstationaryComp_apply, sparseNonstationaryComp_apply]
        simp only [h1, h2, ↓reduceIte, Real.norm_eq_abs]
        norm_num
      linarith
    · have hzero : ∑ t ∈ Finset.range (T - 1),
          ‖sparseNonstationaryComp τ (t + 1) - sparseNonstationaryComp τ t‖ = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have ht_lt : t < T - 1 := Finset.mem_range.mp ht
        have h1 : t + 1 < τ := by omega
        have h2 : t < τ := by omega
        simp [sparseNonstationaryComp_apply, h1, h2]
      linarith

/-- On `sparseNonstationaryGrad λ active τ` (`0 ≤ λ ≤ 1`), 1D clipped discounted FTRL with
`β = 1 - c T^{-2/3} > 0` satisfies `oluObjective1D ≤ ∑_{t=1}^T g_t u_{t-1} + O(T^{2/3})` (reducing
to `-λ T - (1 - 2 λ) τ + O(T^{2/3})` when every round is active). -/
theorem oluObjective1D_sparseNonstationary_adam_le {lam c : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hc : 0 < c)
    (active : ℕ → Bool) (τ : ℕ) {T : ℕ} (hT : 1 ≤ T)
    (hβ : 0 < 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ))) :
    let g := sparseNonstationaryGrad lam active τ
    let u := sparseNonstationaryComp τ
    let β := 1 - c * (T : ℝ) ^ (-(2 / 3 : ℝ))
    oluObjective1D g (dftrlClip 1 1 β g) u T ≤
      (∑ t ∈ Finset.Icc 1 T, g t * u (t - 1)) +
        (4 / Real.sqrt c + 2 / c + 4 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
  intro g u β
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hu : ∀ t < T, |u t| ≤ 1 := fun t _ ↦ by
    dsimp [u]; rw [sparseNonstationaryComp_apply]; split_ifs <;> norm_num
  have hG : maxAbsOn g T ≤ 1 := by
    rw [maxAbsOn_le_iff zero_le_one]
    intro t _
    dsimp [g]; rw [sparseNonstationaryGrad_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hP : Optimization.pathLength u T ≤ 2 := pathLength_sparseNonstationaryComp_le_two τ T
  have hexp := cor_discount_bound_explicit hc zero_lt_one hT hβ g u hu
  dsimp only at hexp
  have hrpow_le : (T : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  have hrpow_nn : 0 ≤ (T : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hT_pos.le _
  have hrpow13_nn : 0 ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hT_pos.le _
  have h1 : 4 * (1 * maxAbsOn g T * (T : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt c) ≤
      (4 / Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hm : 1 * maxAbsOn g T * (T : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [one_mul]
      exact (mul_le_mul hG hrpow_le hrpow13_nn zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg c))
      (by norm_num)).trans_eq (by ring)
  have h2 : Optimization.pathLength u T * maxAbsOn g T * (T : ℝ) ^ (2 / 3 : ℝ) / c ≤
      (2 / c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hm : Optimization.pathLength u T * maxAbsOn g T ≤ 2 := by
      nlinarith [Optimization.pathLength_nonneg u T, maxAbsOn_nonneg g T]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hrpow_nn) hc.le).trans_eq
      (by ring)
  have h3 : 4 * (Real.sqrt c * 1 * maxAbsOn g T * (T : ℝ) ^ (2 / 3 : ℝ)) ≤
      (4 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hG
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg (Real.sqrt_nonneg c) hrpow_nn))
    linarith [show 4 * Real.sqrt c * (T : ℝ) ^ (2 / 3 : ℝ) * maxAbsOn g T =
      4 * (Real.sqrt c * 1 * maxAbsOn g T * (T : ℝ) ^ (2 / 3 : ℝ)) by ring,
      show 4 * Real.sqrt c * (T : ℝ) ^ (2 / 3 : ℝ) * 1 =
      (4 * Real.sqrt c) * (T : ℝ) ^ (2 / 3 : ℝ) by ring]
  rw [oluObjective1D_def]
  change (∑ t ∈ Finset.Icc 1 T, g t * u (t - 1)) + dynamicRegret1D g (dftrlClip 1 1 β g) u T ≤ _
  linarith

end Papers.arxiv_2402_01567

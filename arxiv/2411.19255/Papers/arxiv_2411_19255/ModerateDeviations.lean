module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.CatastropheBlock
public import Papers.arxiv_2411_19255.ModelConstruction

/-!
# Section 3.2: Moderate Deviations Principle (Sublinear Regime) and Non-Vacuity Witnesses

This module formalizes Section 3.2 and Theorem 2.6 (`\label{t2.2}`, Moderate Deviations Principle
in the sublinear regime) of Logachov, Logachova, and Yambartsev (`arXiv:2411.19255`,
`cimart.tex:261-273, 295-708`), together with concrete non-vacuity instantiation witnesses on
`canonicalCatastropheModel`.

## Main results

- `limsup_P1_le`: scaled logarithmic upper bound for the stay-above probability `P_1`
  (`cimart.tex:346-563`).
- `limsup_P2_le`: scaled logarithmic upper bound for the hitting-and-growth probability `P_2`
  (`cimart.tex:566-660`).
- `limsup_xiScaled_tail_le_moderateRate`: right-tail upper bound (\ref{02.03.7})
  (`cimart.tex:324-327, 638-660`).
- `liminf_xiScaled_tail_ge_moderateRate`: right-tail lower bound (\ref{23.11.24})
  (`cimart.tex:662-680`).
- `theorem_2_2_moderate_ldp`, `theorem_2_2_moderate_hasLDP`: Theorem 2.6 (`\label{t2.2}`,
  `cimart.tex:261-273, 681-708`) in both `SatisfiesLDP` and `TauCeti.Probability.HasLDP` forms.
- `moderate_regime_nonvacuous`, `linear_regime_scaling_nonvacuous`,
  `superlinear_regime_scaling_nonvacuous`: concrete joint-hypothesis instantiation witnesses on
  `canonicalCatastropheModel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ### Private Analytical and Combinatorial Helpers -/

/-- Elementary bound `Real.log y / y ≤ 2 / Real.sqrt y` for `y > 0`. -/
private theorem log_div_self_le_two_div_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y / y ≤ 2 / Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← hsq, Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
    linarith [Real.log_le_sub_one_of_pos hs]
  rw [hlog, div_le_div_iff₀ hy hs]
  nlinarith [hsq]

/-- Elementary bound `-v * Real.log v ≤ 2 * Real.sqrt v` for `v > 0`. -/
private theorem neg_mul_log_le_two_sqrt {v : ℝ} (hv : 0 < v) :
    -(v * Real.log v) ≤ 2 * Real.sqrt v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hinv_pos : 0 < (Real.sqrt v)⁻¹ := inv_pos.mpr hs
  have hlog : -Real.log v = 2 * Real.log (Real.sqrt v)⁻¹ := by
    rw [Real.log_inv, ← hsq, Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt v)⁻¹ ≤ (Real.sqrt v)⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos hinv_pos]
  calc -(v * Real.log v) = v * (-Real.log v) := by ring
    _ = v * (2 * Real.log (Real.sqrt v)⁻¹) := by rw [hlog]
    _ ≤ v * (2 * (Real.sqrt v)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hv.le
    _ = Real.sqrt v ^ 2 * (2 * (Real.sqrt v)⁻¹) := by rw [hsq]
    _ = 2 * Real.sqrt v := by field_simp [hs.ne']

/-- Existence of `v ∈ (0, 1)` making `C * v - v * Real.log v < ε` for any `C ≥ 0, ε > 0`. -/
private theorem exists_Ioo_mul_sub_mul_log_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ v ∈ Ioo (0 : ℝ) 1, C * v - v * Real.log v < ε := by
  let v : ℝ := min (1 / 2) (min (ε / (2 * (C + 1))) ((ε / 5) ^ 2))
  have hv_pos : 0 < v := by
    dsimp only [v]
    refine lt_min (by norm_num) (lt_min ?_ (by positivity))
    exact div_pos hε (by linarith)
  have hv_lt1 : v < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨v, ⟨hv_pos, hv_lt1⟩, ?_⟩
  have hv1 : v ≤ ε / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hv2 : v ≤ (ε / 5) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hCv : C * v ≤ ε / 2 := by
    have h1 : (C + 1) * v ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hv1 (show (0 : ℝ) ≤ C + 1 by linarith)
      have heq : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
        field_simp [show C + 1 ≠ 0 by linarith]
      linarith
    linarith
  have hsqrt : Real.sqrt v ≤ ε / 5 := by
    have h1 := Real.sqrt_le_sqrt hv2
    rwa [Real.sqrt_sq (by linarith)] at h1
  linarith [neg_mul_log_le_two_sqrt hv_pos]

/-- Under `IsSublinearScaling φ` and `ExistsPowerGrowthScaling φ`, for any `K > 0`,
`Real.log (K * T / φ T) / φ T → 0` as `T → ∞`. -/
private theorem tendsto_log_mul_div_phi_zero {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun T : ℝ ↦ Real.log (K * T / φ T) / φ T) atTop (𝓝 0) := by
  have hsub' : Tendsto (fun T : ℝ ↦ φ T / T) atTop (𝓝 0) := (isSublinearScaling_def φ).mp hsub
  obtain ⟨p, hp_pow⟩ := (existsPowerGrowthScaling_def φ).mp hpow
  obtain ⟨hp, hφp⟩ := (hasPowerGrowthScaling_def φ p).mp hp_pow
  have hφ_top : Tendsto φ atTop atTop := hp_pow.tendsto_atTop
  have hsqrt_top : Tendsto (fun T : ℝ ↦ Real.sqrt (φ T)) atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [hφ_top.eventually_ge_atTop ((max b 0) ^ 2)] with T hT
    calc b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (φ T) := Real.sqrt_le_sqrt hT
  have hupper_tend :
      Tendsto (fun T : ℝ ↦ (2 / p) / Real.sqrt (φ T) + Real.log K / φ T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ (2 / p) / Real.sqrt (φ T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have h2 : Tendsto (fun T : ℝ ↦ Real.log K / φ T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hφ_top
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0,
        (tendsto_order.mp hsub').2 K hK] with T hT hφT hlt
    have hge1 : 1 ≤ K * T / φ T := by
      rw [one_le_div hφT]
      linarith [(div_lt_iff₀ hT).mp hlt]
    exact div_nonneg (Real.log_nonneg hge1) hφT.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hφ_top.eventually_ge_atTop 1,
        hφp.eventually_ge_atTop 1] with T hT1 hφ1 hdiv1
    have hT_pos : 0 < T := zero_lt_one.trans hT1
    have hφ_pos : 0 < φ T := zero_lt_one.trans_le hφ1
    have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT_pos p
    have hTp_le : T ^ p ≤ φ T := by linarith [(one_le_div hTp_pos).mp hdiv1]
    have hlogT : Real.log T ≤ Real.log (φ T) / p := by
      rw [le_div_iff₀ hp.1, mul_comm, ← Real.log_rpow hT_pos]
      exact Real.log_le_log hTp_pos hTp_le
    have hlog_le : Real.log (K * T / φ T) ≤ Real.log (φ T) / p + Real.log K := by
      calc Real.log (K * T / φ T)
          ≤ Real.log (K * T) := Real.log_le_log (by positivity)
              (div_le_self (mul_pos hK hT_pos).le hφ1)
        _ = Real.log K + Real.log T := Real.log_mul hK.ne' hT_pos.ne'
        _ ≤ Real.log (φ T) / p + Real.log K := by linarith
    have hdiv_le : Real.log (K * T / φ T) / φ T ≤
        (1 / p) * (Real.log (φ T) / φ T) + Real.log K / φ T := by
      have h1 := div_le_div_of_nonneg_right hlog_le hφ_pos.le
      have heq : (Real.log (φ T) / p + Real.log K) / φ T =
          (1 / p) * (Real.log (φ T) / φ T) + Real.log K / φ T := by
        field_simp [hp.1.ne', hφ_pos.ne']
      linarith
    have h1 : (1 / p) * (Real.log (φ T) / φ T) ≤ (2 / p) / Real.sqrt (φ T) := by
      calc (1 / p) * (Real.log (φ T) / φ T)
          ≤ (1 / p) * (2 / Real.sqrt (φ T)) :=
              mul_le_mul_of_nonneg_left (log_div_self_le_two_div_sqrt hφ_pos)
                (one_div_nonneg.mpr hp.1.le)
        _ = (2 / p) / Real.sqrt (φ T) := by ring
    linarith

/-- Eventual exponential decay of the catastrophe-block factor
`(1 / ⌊δ * φ T⌋₊) ^ ⌊v * φ T⌋₊ * Real.exp (S * φ T) ≤ Real.exp (-K * φ T)`. -/
private theorem inv_floor_pow_mul_exp_eventually_le {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    {δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) (S K : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      (1 / (⌊δ * φ T⌋₊ : ℝ)) ^ ⌊v * φ T⌋₊ * Real.exp (S * φ T) ≤ Real.exp (-K * φ T) := by
  let B : ℝ := 2 * (|K| + |S| + 1) / v
  have hB_pos : 0 < B := by positivity
  filter_upwards [hφ.eventually_gt_atTop 0, hφ.eventually_ge_atTop (2 / v),
    hφ.eventually_ge_atTop ((Real.exp B + 2) / δ)] with T hφT hφ1 hφ2
  have hvφ : 2 ≤ v * φ T := by
    have := mul_le_mul_of_nonneg_left hφ1 hv.le
    rwa [mul_div_cancel₀ 2 hv.ne'] at this
  have hN_ge : (v / 2) * φ T ≤ (⌊v * φ T⌋₊ : ℝ) := by
    linarith [Nat.sub_one_lt_floor (v * φ T)]
  have hδφ : Real.exp B + 2 ≤ δ * φ T := by
    have := mul_le_mul_of_nonneg_left hφ2 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have hm_ge : Real.exp B ≤ (⌊δ * φ T⌋₊ : ℝ) := by
    linarith [Nat.sub_one_lt_floor (δ * φ T)]
  have hm_pos : (0 : ℝ) < (⌊δ * φ T⌋₊ : ℝ) := (Real.exp_pos B).trans_le hm_ge
  have hlogm : B ≤ Real.log (⌊δ * φ T⌋₊ : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_le_log (Real.exp_pos B) hm_ge
  have hpow_eq : (1 / (⌊δ * φ T⌋₊ : ℝ)) ^ ⌊v * φ T⌋₊ =
      Real.exp (-((⌊v * φ T⌋₊ : ℝ) * Real.log (⌊δ * φ T⌋₊ : ℝ))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos, one_div, inv_pow]
  rw [hpow_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hprod : (|K| + |S| + 1) * φ T ≤ (⌊v * φ T⌋₊ : ℝ) * Real.log (⌊δ * φ T⌋₊ : ℝ) := by
    have hB_eq : (v / 2) * φ T * B = (|K| + |S| + 1) * φ T := by
      dsimp only [B]
      field_simp [hv.ne']
    rw [← hB_eq]
    exact mul_le_mul hN_ge hlogm hB_pos.le (Nat.cast_nonneg _)
  have hKSφ : (K + S) * φ T ≤ (|K| + |S| + 1) * φ T :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K, le_abs_self S]) hφT.le
  linarith

/-- Covering of `[f 0, f n]` by subintervals `[f r, f (r + 1)]` for `r < n`. -/
private theorem exists_mem_Icc_of_mem_Icc_partition {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ}
    {s : ℝ} (hs : s ∈ Icc (f 0) (f n)) :
    ∃ r ∈ Finset.range n, s ∈ Icc (f r) (f (r + 1)) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨0, Finset.mem_range.mpr zero_lt_one, hs⟩
    · rcases le_or_gt s (f k) with hle | hgt
      · obtain ⟨r, hr, hmem⟩ := ih (Nat.pos_of_ne_zero hk) ⟨hs.1, hle⟩
        exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)), hmem⟩
      · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ⟨hgt.le, hs.2⟩⟩

/-- Scaled logarithmic `limsup` bound from an eventual exponential upper bound on `p T`. -/
private theorem limsup_mul_log_le_of_eventually_le_exp {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    {p : ℝ → ℝ≥0∞} {C : ℝ}
    (hle : ∀ᶠ T : ℝ in atTop, p T ≤ ENNReal.ofReal (Real.exp (C * φ T))) :
    limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (p T)) atTop ≤
      (C : EReal) := by
  refine (limsup_le_limsup ?_).trans_eq (limsup_const (C : EReal))
  filter_upwards [hφ.eventually_gt_atTop 0, hle] with T hφT hpT
  have hlog : ENNReal.log (p T) ≤ ((C * φ T : ℝ) : EReal) := by
    refine (ENNReal.log_monotone hpT).trans_eq ?_
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  refine (mul_le_mul_of_nonneg_left hlog
    (by exact_mod_cast (invNormSpeed φ T).coe_nonneg)).trans_eq ?_
  rw [← EReal.coe_mul]
  congr 1
  simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hφT.le]
  field_simp [hφT.ne']

/-- Under `IsSublinearScaling φ`, for any `c > 0`, eventually `c * φ T ≤ T`. -/
private theorem eventually_mul_le_of_isSublinearScaling {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, c * φ T ≤ T := by
  have hsub' : Tendsto (fun T : ℝ ↦ φ T / T) atTop (𝓝 0) := (isSublinearScaling_def φ).mp hsub
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hsub').2 (1 / c) (by positivity)]
    with T hT hlt
  have h1 := (div_lt_iff₀ hT).mp hlt
  have h2 : c * φ T < T := by
    calc c * φ T < c * (1 / c * T) := mul_lt_mul_of_pos_left h1 hc
      _ = T := by field_simp [hc.ne']
  exact h2.le

/-! ### Section 3.2: `P_1` Upper Bound (`cimart.tex:346-563`) -/

/-- Partition grid `s_r` for the `P_1` block decomposition. -/
private def p1Grid (c φT T : ℝ) (uT r : ℕ) : ℝ :=
  if r = 0 then 0
  else if r ≤ uT then 1 - ((uT + 1 - r : ℕ) : ℝ) * (c * φT / T)
  else 1

/-- Deterministic block inclusion for `P_1`: any sample path staying strictly above `δ` on
`[1 - c φ(T) / T, 1]` hits `{0, ..., ⌊δ φ(T)⌋}` on some `[T s_r, T s_{r+1}]` and stays strictly
above `⌊δ φ(T)⌋` on `[T s_{r+1}, T s_{r+2}]`. -/
private theorem p1_partition_cover [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {δ c T : ℝ}
    (hT : 0 < T) (hφT : 0 < φ T) (hδ : 0 < δ) (hc : 0 < c) (h2c : 2 * c * φ T ≤ T) :
    let uT : ℕ := ⌊T / (c * φ T)⌋₊
    let s : ℕ → ℝ := p1Grid c (φ T) T uT
    let m : ℕ := ⌊δ * φ T⌋₊
    {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω} ⊆
      ⋃ r ∈ Finset.range uT,
        {ω | (∃ u ∈ Icc (T * s r) (T * s (r + 1)), M.xi u ω ≤ m) ∧
             (∀ u ∈ Icc (T * s (r + 1)) (T * s (r + 2)), m < M.xi u ω)} := by
  classical
  intro uT s m ω hω
  have huT_ge2 : 2 ≤ uT := Nat.le_floor (by
    rw [Nat.cast_ofNat, le_div_iff₀ (mul_pos hc hφT)]
    linarith)
  have huT_le : (uT : ℝ) ≤ T / (c * φ T) := Nat.floor_le (by positivity)
  have hs0 : s 0 = 0 := by simp [s, p1Grid]
  have hs1_nn : 0 ≤ s 1 := by
    have h1 : 1 ≤ uT := by omega
    simp only [s, p1Grid, one_ne_zero, ↓reduceIte, h1, Nat.add_sub_cancel]
    have hmul : (uT : ℝ) * (c * φ T / T) ≤ 1 := by
      calc (uT : ℝ) * (c * φ T / T)
          ≤ (T / (c * φ T)) * (c * φ T / T) := mul_le_mul_of_nonneg_right huT_le (by positivity)
        _ = 1 := by field_simp [hT.ne', hc.ne', hφT.ne']
    linarith
  have hsuT : s uT = 1 - c * φ T / T := by
    have hne : uT ≠ 0 := by omega
    have hsub1 : uT + 1 - uT = 1 := by omega
    simp [s, p1Grid, hne, hsub1]
  have hsuT1 : s (uT + 1) = 1 := by simp [s, p1Grid]
  let Q : ℕ → Prop := fun k ↦ ∀ t ∈ Icc (s k) (s (k + 1)), m < M.xi (T * t) ω
  have hQ_uT : Q uT := by
    intro t ht
    rw [hsuT, hsuT1] at ht
    have hgt := hω t ht
    rw [M.xiScaled_apply, ← M.xi_eq_xiFrom_zero, lt_div_iff₀ hφT,
      ← Nat.floor_lt (mul_pos hδ hφT).le] at hgt
    exact hgt
  have hQ_not0 : ¬ Q 0 := by
    intro hQ0
    have h0 := hQ0 (s 0) ⟨le_rfl, by linarith [hs0, hs1_nn]⟩
    rw [hs0, mul_zero, M.xi_zero] at h0
    omega
  let k : ℕ := Nat.find ⟨uT, hQ_uT⟩
  have hk_spec : Q k := Nat.find_spec ⟨uT, hQ_uT⟩
  have hk_le : k ≤ uT := Nat.find_min' ⟨uT, hQ_uT⟩ hQ_uT
  have hk_ne0 : k ≠ 0 := fun h0 ↦ hQ_not0 (h0 ▸ hk_spec)
  let r : ℕ := k - 1
  have hr_lt : r < uT := by omega
  have hr1_eq : r + 1 = k := by omega
  have hQ_notr : ¬ Q r := Nat.find_min ⟨uT, hQ_uT⟩ (by omega)
  refine mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_, ?_⟩
  · simp only [Q, not_forall, not_lt] at hQ_notr
    obtain ⟨t, ht, hle⟩ := hQ_notr
    exact ⟨T * t, ⟨mul_le_mul_of_nonneg_left ht.1 hT.le,
      mul_le_mul_of_nonneg_left ht.2 hT.le⟩, hle⟩
  · intro u hu
    have hu' : u / T ∈ Icc (s k) (s (k + 1)) := by
      rw [← hr1_eq]
      exact ⟨(le_div_iff₀' hT).mpr hu.1, (div_le_iff₀' hT).mpr hu.2⟩
    simpa only [mul_div_cancel₀ u hT.ne'] using hk_spec (u / T) hu'

/-- Scaled logarithmic upper bound for the stay-above probability `P_1`: for any sublinear scaling
with power growth, any `δ > 0`, `c > 0`, and `a ≥ (3 * c * alpha * lam / (lam + mu)) * (e - 1)`,
the scaled logarithmic `limsup` of `P(∀ t ∈ [1 - c φ(T) / T, 1], δ < ξ_T(t))` is at most
`-min (alpha * mu * c / (2 * (lam + mu))) a`. -/
theorem limsup_P1_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ)
    {δ c a : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (ha : (3 * c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1) ≤ a) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω})) atTop ≤
      ((-min (alpha * mu * c / (2 * (lam + mu))) a : ℝ) : EReal) := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  have hφ_top : Tendsto φ atTop atTop := hpow.tendsto_atTop
  let v : ℝ := alpha * mu * c / (6 * (lam + mu) * Real.log 3)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hv_pos : 0 < v := by
    have := M.alpha_pos; have := M.mu_pos; dsimp only [v]; positivity
  let m₀ : ℝ := min (alpha * mu * c / (2 * (lam + mu))) a
  have hpoint :
      ∀ᶠ T : ℝ in atTop,
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω}) ≤
          ((Real.log ((3 / c) * T / φ T) / φ T - m₀ : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0,
      hφ_top.eventually_ge_atTop (1 / δ),
      eventually_mul_le_of_isSublinearScaling hsub (show (0 : ℝ) < 2 * c by positivity),
      inv_floor_pow_mul_exp_eventually_le hφ_top hδ hv_pos (2 * a) a] with
        T hT hφT hφδ h2c hcatT
    let uT : ℕ := ⌊T / (c * φ T)⌋₊
    let s : ℕ → ℝ := p1Grid c (φ T) T uT
    let m : ℕ := ⌊δ * φ T⌋₊
    have huT_ge2 : 2 ≤ uT := Nat.le_floor (by
      rw [Nat.cast_ofNat, le_div_iff₀ (mul_pos hc hφT)]
      linarith)
    have huT_le : (uT : ℝ) ≤ T / (c * φ T) := Nat.floor_le (by positivity)
    have hstep_pos : 0 < c * φ T / T := by positivity
    have hs1_nn : 0 ≤ s 1 := by
      have h1 : 1 ≤ uT := by omega
      simp only [s, p1Grid, one_ne_zero, ↓reduceIte, h1, Nat.add_sub_cancel]
      have hmul : (uT : ℝ) * (c * φ T / T) ≤ 1 := by
        calc (uT : ℝ) * (c * φ T / T)
            ≤ (T / (c * φ T)) * (c * φ T / T) := mul_le_mul_of_nonneg_right huT_le hstep_pos.le
          _ = 1 := by field_simp [hT.ne', hc.ne', hφT.ne']
      linarith
    have hs1_le : s 1 ≤ c * φ T / T := by
      have h1 : 1 ≤ uT := by omega
      simp only [s, p1Grid, one_ne_zero, ↓reduceIte, h1, Nat.add_sub_cancel]
      have hlt : T / (c * φ T) < (uT : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : 1 < ((uT : ℝ) + 1) * (c * φ T / T) := by
        calc (1 : ℝ) = (T / (c * φ T)) * (c * φ T / T) := by
              field_simp [hT.ne', hc.ne', hφT.ne']
          _ < ((uT : ℝ) + 1) * (c * φ T / T) := mul_lt_mul_of_pos_right hlt hstep_pos
      linarith
    have hs_step : ∀ r < uT, s (r + 2) - s (r + 1) = c * φ T / T := by
      intro r hr
      have hr1_le : r + 1 ≤ uT := hr
      have hs_r1 : s (r + 1) = 1 - ((uT - r : ℕ) : ℝ) * (c * φ T / T) := by
        have hsub1 : uT + 1 - (r + 1) = uT - r := by omega
        simp [s, p1Grid, hr1_le, hsub1]
      rcases eq_or_lt_of_le hr1_le with heq | hlt
      · have hr2_gt : ¬ (r + 2 ≤ uT) := by omega
        have hs_r2 : s (r + 2) = 1 := by simp [s, p1Grid, hr2_gt]
        have hsub1 : uT - r = 1 := by omega
        rw [hs_r2, hs_r1, hsub1, Nat.cast_one, one_mul]
        ring
      · have hr2_le : r + 2 ≤ uT := hlt
        have hs_r2 : s (r + 2) = 1 - ((uT - r - 1 : ℕ) : ℝ) * (c * φ T / T) := by
          have hsub2 : uT + 1 - (r + 2) = uT - r - 1 := by omega
          simp [s, p1Grid, hr2_le, hsub2]
        rw [hs_r2, hs_r1, Nat.cast_sub (by omega), Nat.cast_one]
        ring
    have hs_prev : ∀ r < uT, 0 ≤ s (r + 1) - s r ∧ s (r + 1) - s r ≤ c * φ T / T := by
      intro r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [zero_add, s, p1Grid, ↓reduceIte, sub_zero]
        exact ⟨hs1_nn, hs1_le⟩
      · have hprev := hs_step (r - 1) (by omega)
        have h1 : r - 1 + 2 = r + 1 := by omega
        have h2 : r - 1 + 1 = r := by omega
        rw [h1, h2] at hprev
        rw [hprev]
        exact ⟨hstep_pos.le, le_rfl⟩
    have hs_nn : ∀ r ≤ uT, 0 ≤ s r := by
      intro r hr
      induction r with
      | zero => simp [s, p1Grid]
      | succ k ih => linarith [(hs_prev k hr).1, ih (Nat.le_of_succ_le hr)]
    have hm1 : 1 ≤ m := Nat.le_floor (by
      have := mul_le_mul_of_nonneg_left hφδ hδ.le
      rw [mul_one_div_cancel hδ.ne'] at this
      simpa using this)
    have hterm_enn : ∀ r ∈ Finset.range uT,
        P {ω | (∃ u ∈ Icc (T * s r) (T * s (r + 1)), M.xi u ω ≤ m) ∧
               (∀ u ∈ Icc (T * s (r + 1)) (T * s (r + 2)), m < M.xi u ω)} ≤
          ENNReal.ofReal (3 * Real.exp (-m₀ * φ T)) := by
      intro r hr
      have hr_lt : r < uT := Finset.mem_range.mp hr
      have hsr_nn : 0 ≤ T * s r := mul_nonneg hT.le (hs_nn r hr_lt.le)
      have hsr01 : T * s r ≤ T * s (r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [(hs_prev r hr_lt).1]) hT.le
      have hsr12 : T * s (r + 1) ≤ T * s (r + 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hs_step r hr_lt, hstep_pos]) hT.le
      have hblk := prob_stay_above_block_le M hsr_nn hsr01 hsr12 hm1 ⌊v * φ T⌋₊ (2 * a * φ T)
        (u := 1 / 3) (by norm_num) (r := 1) zero_lt_one
      have hdiff12 : T * s (r + 2) - T * s (r + 1) = c * φ T := by
        rw [← mul_sub, hs_step r hr_lt]; field_simp [hT.ne']
      have hdiff02 : T * s (r + 2) - T * s r ≤ 3 * c * φ T := by
        have h1 : s (r + 2) - s r ≤ 2 * (c * φ T / T) := by
          linarith [hs_step r hr_lt, (hs_prev r hr_lt).2]
        have h2 := mul_le_mul_of_nonneg_left h1 hT.le
        have h3 : T * (2 * (c * φ T / T)) = 2 * c * φ T := by field_simp [hT.ne']
        linarith
      have h1 : Real.exp ((alpha * lam / (lam + mu) * (T * s (r + 2) - T * s r)) *
          (Real.exp 1 - 1) - 1 * (2 * a * φ T)) ≤ Real.exp (-a * φ T) := by
        refine Real.exp_le_exp.mpr ?_
        have hexp1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hcoef : 0 ≤ alpha * lam / (lam + mu) * (Real.exp 1 - 1) := by
          have := M.alpha_pos; have := M.lam_pos; positivity
        have hbd : (alpha * lam / (lam + mu) * (T * s (r + 2) - T * s r)) * (Real.exp 1 - 1) ≤
            ((3 * c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) * φ T := by
          calc (alpha * lam / (lam + mu) * (T * s (r + 2) - T * s r)) * (Real.exp 1 - 1)
              = (alpha * lam / (lam + mu) * (Real.exp 1 - 1)) * (T * s (r + 2) - T * s r) := by
                  ring
            _ ≤ (alpha * lam / (lam + mu) * (Real.exp 1 - 1)) * (3 * c * φ T) :=
                  mul_le_mul_of_nonneg_left hdiff02 hcoef
            _ = ((3 * c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) * φ T := by ring
        have haφ : ((3 * c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) * φ T ≤ a * φ T :=
          mul_le_mul_of_nonneg_right ha hφT.le
        linarith
      have h2 : Real.exp (-(alpha * mu / (lam + mu) * (T * s (r + 2) - T * s (r + 1))) *
          (1 - 1 / 3) - (⌊v * φ T⌋₊ : ℝ) * Real.log (1 / 3)) ≤
          Real.exp (-(alpha * mu * c / (2 * (lam + mu))) * φ T) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hdiff12, one_div, Real.log_inv]
        have hlogmul : (⌊v * φ T⌋₊ : ℝ) * Real.log 3 ≤
            (alpha * mu * c / (6 * (lam + mu))) * φ T := by
          calc (⌊v * φ T⌋₊ : ℝ) * Real.log 3
              ≤ (v * φ T) * Real.log 3 :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hv_pos hφT).le) hlog3_pos.le
            _ = (alpha * mu * c / (6 * (lam + mu))) * φ T := by
                dsimp only [v]; field_simp [hlm.ne', hlog3_pos.ne']
        have halg : -(alpha * mu / (lam + mu) * (c * φ T)) * (1 - 3⁻¹) +
            (alpha * mu * c / (6 * (lam + mu))) * φ T =
            -(alpha * mu * c / (2 * (lam + mu))) * φ T := by
          field_simp [hlm.ne']; ring
        linarith
      have hm0_a : Real.exp (-a * φ T) ≤ Real.exp (-m₀ * φ T) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right (alpha * mu * c / (2 * (lam + mu))) a])
      have hm0_c : Real.exp (-(alpha * mu * c / (2 * (lam + mu))) * φ T) ≤
          Real.exp (-m₀ * φ T) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left (alpha * mu * c / (2 * (lam + mu))) a])
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (by linarith [hblk, h1, h2, hcatT, hm0_a, hm0_c])
    have hP1_enn :
        P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω} ≤
          ENNReal.ofReal (((3 / c) * T / φ T) * Real.exp (-m₀ * φ T)) := by
      calc P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω}
          ≤ ∑ r ∈ Finset.range uT,
              P {ω | (∃ u ∈ Icc (T * s r) (T * s (r + 1)), M.xi u ω ≤ m) ∧
                     (∀ u ∈ Icc (T * s (r + 1)) (T * s (r + 2)), m < M.xi u ω)} :=
            (measure_mono (p1_partition_cover M hT hφT hδ hc h2c)).trans
              (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _r ∈ Finset.range uT, ENNReal.ofReal (3 * Real.exp (-m₀ * φ T)) :=
            Finset.sum_le_sum hterm_enn
        _ = ENNReal.ofReal ((uT : ℝ) * (3 * Real.exp (-m₀ * φ T))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (((3 / c) * T / φ T) * Real.exp (-m₀ * φ T)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc (uT : ℝ) * (3 * Real.exp (-m₀ * φ T))
                ≤ (T / (c * φ T)) * (3 * Real.exp (-m₀ * φ T)) :=
                    mul_le_mul_of_nonneg_right huT_le (by positivity)
              _ = ((3 / c) * T / φ T) * Real.exp (-m₀ * φ T) := by ring
    have hlog_le :
        ENNReal.log (P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω}) ≤
          ((Real.log ((3 / c) * T / φ T) - m₀ * φ T : ℝ) : EReal) := by
      refine (ENNReal.log_monotone hP1_enn).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring_nf
    refine (mul_le_mul_of_nonneg_left hlog_le
      (by exact_mod_cast (invNormSpeed φ T).coe_nonneg)).trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hφT.le]
    field_simp [hφT.ne']
  have hrhs_tend :
      Tendsto (fun T : ℝ ↦ ((Real.log ((3 / c) * T / φ T) / φ T - m₀ : ℝ) : EReal))
        atTop (𝓝 ((-m₀ : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    simpa using (tendsto_log_mul_div_phi_zero hsub hpow (show (0 : ℝ) < 3 / c by positivity)).sub
      tendsto_const_nhds
  exact (limsup_le_limsup hpoint).trans_eq hrhs_tend.limsup_eq

/-! ### Section 3.2: `P_2` Upper Bound (`cimart.tex:566-660`) -/

/-- Uniform partition grid `t_r = 1 - (c φ(T) / T) (1 - r / n)` for `P_2`. -/
private def p2Grid (c : ℝ) (n : ℕ) (φ : ℝ → ℝ) (r : ℕ) (T : ℝ) : ℝ :=
  1 - (c * φ T / T) * (1 - (r : ℝ) / (n : ℝ))

/-- Deterministic 4-branch covering of the `P_2` event for a fixed `T`. -/
private theorem p2_partition_cover [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    {x δ c a v T : ℝ} {n : ℕ} (hn : 0 < n) (hT : 0 < T) (hφT : 0 < φ T)
    (hδ : 0 < δ) (h2δ : 2 * δ < x) (hc : 0 < c) (hv : 0 < v)
    (hcφ : c * φ T ≤ T) (h1leδ : 1 ≤ δ * φ T) :
    let tp : ℕ → ℝ := fun r ↦ p2Grid c n φ r T
    {ω | x ≤ M.xiScaled φ T 1 ω} ∩
      {ω | ∃ t ∈ Icc (1 - c * φ T / T) 1, M.xiScaled φ T t ω ≤ δ} ⊆
      ⋃ r ∈ Finset.range n,
        ({ω | 2 * a * φ T ≤ ((M.ν₁ T ω - M.ν₁ (T * tp r) ω : ℕ) : ℝ)} ∪
         {ω | (∀ u ∈ Icc (T * tp (r + 1)) T, ⌊δ * φ T⌋₊ < M.xi u ω) ∧
              ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω ∧
              (∑ k ∈ Finset.Ioc (M.ν₂ (T * tp (r + 1)) ω) (M.ν₂ T ω),
                 M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ 2 * a * φ T} ∪
         {ω | δ * φ T ≤ ((M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * tp r) ω : ℕ) : ℝ)} ∪
         (if r + 1 < n then
            {ω | (x - 2 * δ) * φ T ≤ (M.ν₁ T ω - M.ν₁ (T * tp (r + 1)) ω : ℝ)} ∩
              {ω | (M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω : ℝ) ≤ v * φ T}
          else ∅)) := by
  classical
  intro tp ω ⟨hxω, s₀, hs₀_mem, hs₀_le⟩
  have hm1 : 1 ≤ ⌊δ * φ T⌋₊ := Nat.le_floor (by simpa using h1leδ)
  have htp0 : tp 0 = 1 - c * φ T / T := by simp [tp, p2Grid]
  have htpn : tp n = 1 := by simp [tp, p2Grid, hn.ne']
  have htp_mono : ∀ r ≤ n, 0 ≤ tp r ∧ tp r ≤ 1 := by
    intro r hr
    have hrn : (r : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr)
    have hrn0 : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
    have hfrac_le : c * φ T / T ≤ 1 := (div_le_one hT).mpr hcφ
    have hfrac_nn : 0 ≤ c * φ T / T := by positivity
    dsimp only [tp, p2Grid]
    exact ⟨by nlinarith, by nlinarith⟩
  have htp_step : ∀ r, tp r ≤ tp (r + 1) := by
    intro r
    dsimp only [tp, p2Grid]
    have hfrac_nn : 0 ≤ c * φ T / T := by positivity
    have hdiv : (r : ℝ) / (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (Nat.cast_nonneg n)
    nlinarith
  let S : Finset ℕ := (Finset.range n).filter
    fun r ↦ ∃ t ∈ Icc (tp r) (tp (r + 1)), M.xiScaled φ T t ω ≤ δ
  have hS_ne : S.Nonempty := by
    rw [← htp0, ← htpn] at hs₀_mem
    obtain ⟨r, hr, hmem⟩ := exists_mem_Icc_of_mem_Icc_partition hn (f := tp) hs₀_mem
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, s₀, hmem, hs₀_le⟩⟩
  let r : ℕ := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  obtain ⟨s, hs_mem, hs_le⟩ := (Finset.mem_filter.mp hr_mem).2
  have hxω' : x ≤ M.xiScaled φ T 1 ω := hxω
  have hhi : ∀ t ∈ Icc (tp (r + 1)) 1, δ < M.xiScaled φ T t ω := by
    intro t ht
    rcases (show r + 1 = n ∨ r + 1 < n by omega) with heq | hlt_r1
    · rw [heq, htpn] at ht
      rw [le_antisymm ht.2 ht.1]
      linarith
    · have hm_pos : 0 < n - (r + 1) := by omega
      have ht_shift : t ∈ Icc (tp (r + 1 + 0)) (tp (r + 1 + (n - (r + 1)))) := by
        have heq' : r + 1 + (n - (r + 1)) = n := by omega
        rw [add_zero, heq', htpn]
        exact ht
      obtain ⟨k, hk, htk⟩ :=
        exists_mem_Icc_of_mem_Icc_partition hm_pos (f := fun i ↦ tp (r + 1 + i)) ht_shift
      by_contra hnot
      have hj_lt : r + 1 + k < n := by
        have := Finset.mem_range.mp hk
        omega
      have hj_mem : r + 1 + k ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, t, ?_, not_lt.mp hnot⟩
        simpa [Nat.add_assoc] using htk
      have hj_le : r + 1 + k ≤ r := Finset.le_max' S _ hj_mem
      omega
  refine mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
  by_cases h1 : 2 * a * φ T ≤ ((M.ν₁ T ω - M.ν₁ (T * tp r) ω : ℕ) : ℝ)
  · exact Or.inl (Or.inl (Or.inl h1))
  · by_cases h3 : δ * φ T ≤ ((M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * tp r) ω : ℕ) : ℝ)
    · exact Or.inl (Or.inr h3)
    · have hs0_nn : 0 ≤ T * tp r := mul_nonneg hT.le (htp_mono r hr_lt.le).1
      have hs01 : T * tp r ≤ T * tp (r + 1) := mul_le_mul_of_nonneg_left (htp_step r) hT.le
      have hs12 : T * tp (r + 1) ≤ T := by nlinarith [(htp_mono (r + 1) hr_lt).2]
      have hhi_u : ∀ u ∈ Icc (T * tp (r + 1)) T, ⌊δ * φ T⌋₊ < M.xi u ω := by
        intro u hu
        have hu' : u / T ∈ Icc (tp (r + 1)) 1 :=
          ⟨(le_div_iff₀' hT).mpr hu.1, (div_le_one hT).mpr hu.2⟩
        have hgt := hhi (u / T) hu'
        rw [M.xiScaled_apply, mul_div_cancel₀ u hT.ne', ← M.xi_eq_xiFrom_zero,
          lt_div_iff₀ hφT, ← Nat.floor_lt (mul_pos hδ hφT).le] at hgt
        exact hgt
      by_cases h2 : ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω
      · refine Or.inl (Or.inl (Or.inr ⟨hhi_u, h2, ?_⟩))
        have hlo_u : ∃ u ∈ Icc (T * tp r) (T * tp (r + 1)), M.xi u ω ≤ ⌊δ * φ T⌋₊ := by
          refine ⟨T * s, ⟨mul_le_mul_of_nonneg_left hs_mem.1 hT.le,
            mul_le_mul_of_nonneg_left hs_mem.2 hT.le⟩, ?_⟩
          rw [M.xiScaled_apply, ← M.xi_eq_xiFrom_zero, div_le_iff₀ hφT] at hs_le
          exact Nat.le_floor hs_le
        have hlt_real :
            (∑ k ∈ Finset.Ioc (M.ν₂ (T * tp (r + 1)) ω) (M.ν₂ T ω),
                M.ζ k (M.preState 0 k ω) ω : ℝ) <
              ((M.ν₁ T ω - M.ν₁ (T * tp r) ω : ℕ) : ℝ) := by
          exact_mod_cast
            sum_zeta_Ioc_lt_of_exists_le_and_forall_gt M hs0_nn hs01 hs12 hm1 hlo_u hhi_u
        linarith [not_le.mp h1]
      · refine Or.inr ?_
        have hu_pos : 0 ≤ T * s :=
          mul_nonneg hT.le (by linarith [(htp_mono r hr_lt.le).1, hs_mem.1])
        have hu_le : T * s ≤ T * tp (r + 1) := mul_le_mul_of_nonneg_left hs_mem.2 hT.le
        have hxi_tp : M.xi (T * tp (r + 1)) ω ≤
            max (M.xi (T * s) ω) 1 + (M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * s) ω) := by
          simpa only [M.xi_eq_xiFrom_zero] using M.xiFrom_le_max_add_nu1_sub 0 hu_pos hu_le ω
        have hν₁_le : M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * s) ω ≤
            M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * tp r) ω :=
          Nat.sub_le_sub_left (M.ν₁_mono ω (mul_le_mul_of_nonneg_left hs_mem.1 hT.le)) _
        have hxi_s_le : (M.xi (T * s) ω : ℝ) ≤ δ * φ T := by
          rw [M.xiScaled_apply, ← M.xi_eq_xiFrom_zero, div_le_iff₀ hφT] at hs_le
          exact hs_le
        have hmax1 : ((max (M.xi (T * s) ω) 1 : ℕ) : ℝ) ≤ δ * φ T := by
          rw [Nat.cast_max, Nat.cast_one]
          exact max_le hxi_s_le h1leδ
        have hxi_tp_le : (M.xi (T * tp (r + 1)) ω : ℝ) ≤ 2 * δ * φ T := by
          have hcast1 : (M.xi (T * tp (r + 1)) ω : ℝ) ≤
              ((max (M.xi (T * s) ω) 1 : ℕ) : ℝ) +
                ((M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * s) ω : ℕ) : ℝ) := by
            exact_mod_cast hxi_tp
          have hcast2 : ((M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * s) ω : ℕ) : ℝ) ≤
              ((M.ν₁ (T * tp (r + 1)) ω - M.ν₁ (T * tp r) ω : ℕ) : ℝ) := by
            exact_mod_cast hν₁_le
          linarith [not_le.mp h3]
        have hxi_T_ge : x * φ T ≤ (M.xi T ω : ℝ) := by
          rw [M.xiScaled_one, ← M.xi_eq_xiFrom_zero, le_div_iff₀ hφT] at hxω'
          exact hxω'
        have hr1_lt : r + 1 < n := by
          by_contra hge
          have heq : r + 1 = n := by omega
          rw [heq, htpn, mul_one] at hxi_tp_le
          nlinarith
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr1_lt h)]
        refine ⟨?_, ?_⟩
        · have hxi_T : M.xi T ω ≤
              max (M.xi (T * tp (r + 1)) ω) 1 + (M.ν₁ T ω - M.ν₁ (T * tp (r + 1)) ω) := by
            simpa only [M.xi_eq_xiFrom_zero] using
              M.xiFrom_le_max_add_nu1_sub 0 (hs0_nn.trans hs01) hs12 ω
          have hcastT : (M.xi T ω : ℝ) ≤
              ((max (M.xi (T * tp (r + 1)) ω) 1 : ℕ) : ℝ) +
                ((M.ν₁ T ω - M.ν₁ (T * tp (r + 1)) ω : ℕ) : ℝ) := by
            exact_mod_cast hxi_T
          have hmax2 : ((max (M.xi (T * tp (r + 1)) ω) 1 : ℕ) : ℝ) ≤ 2 * δ * φ T := by
            rw [Nat.cast_max, Nat.cast_one]
            exact max_le hxi_tp_le (by linarith)
          have hsub_cast : ((M.ν₁ T ω - M.ν₁ (T * tp (r + 1)) ω : ℕ) : ℝ) =
              (M.ν₁ T ω : ℝ) - (M.ν₁ (T * tp (r + 1)) ω : ℝ) :=
            Nat.cast_sub (M.ν₁_mono ω hs12)
          change (x - 2 * δ) * φ T ≤ (M.ν₁ T ω : ℝ) - (M.ν₁ (T * tp (r + 1)) ω : ℝ)
          linarith
        · have hlt2 : M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω < ⌊v * φ T⌋₊ := not_le.mp h2
          have hle2 : ((M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω : ℕ) : ℝ) ≤ v * φ T :=
            (by exact_mod_cast hlt2.le : ((M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω : ℕ) : ℝ) ≤
              (⌊v * φ T⌋₊ : ℝ)).trans (Nat.floor_le (mul_pos hv hφT).le)
          have hsub_cast : ((M.ν₂ T ω - M.ν₂ (T * tp (r + 1)) ω : ℕ) : ℝ) =
              (M.ν₂ T ω : ℝ) - (M.ν₂ (T * tp (r + 1)) ω : ℝ) :=
            Nat.cast_sub (M.ν₂_mono ω hs12)
          change (M.ν₂ T ω : ℝ) - (M.ν₂ (T * tp (r + 1)) ω : ℝ) ≤ v * φ T
          linarith

/-- Eventual bounds `0 ≤ T * p2Grid c n φ r T ≤ T` for `r ≤ n`. -/
private theorem eventually_p2Grid_bounds {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hφ_top : Tendsto φ atTop atTop)
    {c : ℝ} (hc : 0 < c) {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ T * p2Grid c n φ r T ∧ T * p2Grid c n φ r T ≤ T := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0,
    eventually_mul_le_of_isSublinearScaling hsub hc] with T hT hφT hcφ
  have hrn : (r : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr)
  have hrn0 : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
  have hfrac_le : c * φ T / T ≤ 1 := (div_le_one hT).mpr hcφ
  have hfrac_nn : 0 ≤ c * φ T / T := by positivity
  have hp0 : 0 ≤ p2Grid c n φ r T := by dsimp only [p2Grid]; nlinarith
  have hp1 : p2Grid c n φ r T ≤ 1 := by dsimp only [p2Grid]; nlinarith
  exact ⟨mul_nonneg hT.le hp0, by nlinarith⟩

/-- Per-subinterval logarithmic upper bound for the 4-branch `P_2` decomposition. -/
private theorem limsup_p2_branch_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hφ_top : Tendsto φ atTop atTop)
    {x δ c a v ε : ℝ} {n r : ℕ} (hδ : 0 < δ) (h2δ : 2 * δ < x) (hc : 0 < c)
    (ha_pos : 0 < a) (hv : v ∈ Ioo (0 : ℝ) 1) (hn : 0 < n) (hr : r < n)
    (ha_L : (x - 2 * δ) * Real.log ((lam + mu) / lam) ≤ a)
    (ha_c : (c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1) ≤ a)
    (hn_a : (c * alpha * lam / ((n : ℝ) * (lam + mu))) * (Real.exp (2 * a / δ) - 1) ≤ a)
    (hv_eps : (alpha * mu * c / (lam + mu)) * v - v * Real.log v < ε)
    (hε : 0 < ε) :
    let tp : ℕ → ℝ → ℝ := p2Grid c n φ
    limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (
      P {ω | 2 * a * φ T ≤ ((M.ν₁ T ω - M.ν₁ (T * tp r T) ω : ℕ) : ℝ)} +
      P {ω | (∀ u ∈ Icc (T * tp (r + 1) T) T, ⌊δ * φ T⌋₊ < M.xi u ω) ∧
             ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * tp (r + 1) T) ω ∧
             (∑ k ∈ Finset.Ioc (M.ν₂ (T * tp (r + 1) T) ω) (M.ν₂ T ω),
                M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ 2 * a * φ T} +
      P {ω | δ * φ T ≤ ((M.ν₁ (T * tp (r + 1) T) ω - M.ν₁ (T * tp r T) ω : ℕ) : ℝ)} +
      P (if r + 1 < n then
           {ω | (x - 2 * δ) * φ T ≤ (M.ν₁ T ω - M.ν₁ (T * tp (r + 1) T) ω : ℝ)} ∩
             {ω | (M.ν₂ T ω - M.ν₂ (T * tp (r + 1) T) ω : ℝ) ≤ v * φ T}
         else ∅))) atTop ≤
      ((-(x - 2 * δ) * Real.log ((lam + mu) / lam) + ε : ℝ) : EReal) := by
  intro tp
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  let y : ℝ := x - 2 * δ
  have hy : 0 < y := sub_pos.mpr h2δ
  let L : ℝ := y * Real.log ((lam + mu) / lam)
  have hF1 : limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) *
      ENNReal.log (P {ω | 2 * a * φ T ≤ ((M.ν₁ T ω - M.ν₁ (T * tp r T) ω : ℕ) : ℝ)}))
      atTop ≤ ((-a : ℝ) : EReal) := by
    refine limsup_mul_log_le_of_eventually_le_exp hφ_top ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0,
      eventually_p2Grid_bounds hsub hφ_top hc hn hr.le] with T hT hφT ⟨hs0, hst⟩
    have h := poisson_upper_tail_le_exp_ennreal (M.hasLaw_ν₁_sub hs0 hst) zero_lt_one (2 * a * φ T)
    have hnn : 0 ≤ alpha * lam / (lam + mu) * (T - T * tp r T) :=
      mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.lam_pos).le hlm.le) (sub_nonneg.mpr hst)
    rw [Real.coe_toNNReal _ hnn] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hdiff_le : T - T * tp r T ≤ c * φ T := by
      have heq : T - T * tp r T = c * φ T * (1 - (r : ℝ) / (n : ℝ)) := by
        dsimp only [tp, p2Grid]; field_simp [hT.ne']; ring
      rw [heq]
      have hrn0 : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
      nlinarith [mul_pos hc hφT]
    have hexp1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcoef : 0 ≤ alpha * lam / (lam + mu) * (Real.exp 1 - 1) := by
      have := M.alpha_pos; have := M.lam_pos; positivity
    have h1 : (alpha * lam / (lam + mu) * (T - T * tp r T)) * (Real.exp 1 - 1) ≤
        ((c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) * φ T := by
      calc (alpha * lam / (lam + mu) * (T - T * tp r T)) * (Real.exp 1 - 1)
          = (alpha * lam / (lam + mu) * (Real.exp 1 - 1)) * (T - T * tp r T) := by ring
        _ ≤ (alpha * lam / (lam + mu) * (Real.exp 1 - 1)) * (c * φ T) :=
              mul_le_mul_of_nonneg_left hdiff_le hcoef
        _ = ((c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) * φ T := by ring
    have h2 : ((c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) * φ T ≤ a * φ T :=
      mul_le_mul_of_nonneg_right ha_c hφT.le
    linarith
  have hF2 : limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log
      (P {ω | (∀ u ∈ Icc (T * tp (r + 1) T) T, ⌊δ * φ T⌋₊ < M.xi u ω) ∧
              ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * tp (r + 1) T) ω ∧
              (∑ k ∈ Finset.Ioc (M.ν₂ (T * tp (r + 1) T) ω) (M.ν₂ T ω),
                 M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ 2 * a * φ T}))
      atTop ≤ ((-a : ℝ) : EReal) := by
    refine limsup_mul_log_le_of_eventually_le_exp hφ_top ?_
    filter_upwards [hφ_top.eventually_ge_atTop (1 / δ),
      eventually_p2Grid_bounds hsub hφ_top hc hn hr,
      inv_floor_pow_mul_exp_eventually_le hφ_top hδ hv.1 (2 * a) a] with T hφδ ⟨hs0, _⟩ hcat
    have hm1 : 1 ≤ ⌊δ * φ T⌋₊ := Nat.le_floor (by
      have := mul_le_mul_of_nonneg_left hφδ hδ.le
      rw [mul_one_div_cancel hδ.ne'] at this
      simpa using this)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      ((prob_catastrophe_block_le M hs0 hm1 ⌊v * φ T⌋₊ (2 * a * φ T)).trans hcat)
  have hF3 : limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) *
      ENNReal.log (P {ω | δ * φ T ≤ ((M.ν₁ (T * tp (r + 1) T) ω - M.ν₁ (T * tp r T) ω : ℕ) : ℝ)}))
      atTop ≤ ((-a : ℝ) : EReal) := by
    refine limsup_mul_log_le_of_eventually_le_exp hφ_top ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0,
      eventually_p2Grid_bounds hsub hφ_top hc hn hr.le] with T hT hφT ⟨hs0, _⟩
    have hst : T * tp r T ≤ T * tp (r + 1) T := by
      refine mul_le_mul_of_nonneg_left ?_ hT.le
      dsimp only [tp, p2Grid]
      have hfrac_nn : 0 ≤ c * φ T / T := by positivity
      have hdiv : (r : ℝ) / (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (Nat.cast_nonneg n)
      nlinarith
    have h := poisson_upper_tail_le_exp_ennreal (M.hasLaw_ν₁_sub hs0 hst)
      (div_pos (mul_pos zero_lt_two ha_pos) hδ) (δ * φ T)
    have hnn : 0 ≤ alpha * lam / (lam + mu) * (T * tp (r + 1) T - T * tp r T) :=
      mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.lam_pos).le hlm.le) (sub_nonneg.mpr hst)
    rw [Real.coe_toNNReal _ hnn] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hdiff : T * tp (r + 1) T - T * tp r T = c * φ T / (n : ℝ) := by
      dsimp only [tp, p2Grid]
      push_cast
      field_simp [hT.ne', (Nat.cast_pos.mpr hn).ne']
      ring
    have hcancel : 2 * a / δ * (δ * φ T) = 2 * a * φ T := by field_simp [hδ.ne']
    have hmul : (alpha * lam / (lam + mu) * (c * φ T / (n : ℝ))) *
        (Real.exp (2 * a / δ) - 1) =
        ((c * alpha * lam / ((n : ℝ) * (lam + mu))) * (Real.exp (2 * a / δ) - 1)) * φ T := by
      field_simp [(Nat.cast_pos.mpr hn).ne', hlm.ne']
    rw [hdiff, hcancel, hmul]
    nlinarith [hφT, hn_a]
  have hF4 : limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log
      (P (if r + 1 < n then
            {ω | y * φ T ≤ (M.ν₁ T ω - M.ν₁ (T * tp (r + 1) T) ω : ℝ)} ∩
              {ω | (M.ν₂ T ω - M.ν₂ (T * tp (r + 1) T) ω : ℝ) ≤ v * φ T}
          else ∅))) atTop ≤ ((-L + ε : ℝ) : EReal) := by
    by_cases hr1 : r + 1 < n
    · let cr : ℝ := c * (1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ))
      have hcr_pos : 0 < cr :=
        mul_pos hc (sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr1)))
      have hcr_le : cr ≤ c := by
        dsimp only [cr]
        have h0 : 0 ≤ ((r + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
        nlinarith
      have hsc : Tendsto (fun T : ℝ ↦ (T - T * tp (r + 1) T) / φ T) atTop (𝓝 cr) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0] with T hT hφT
        dsimp only [cr, tp, p2Grid]
        field_simp [hT.ne', hφT.ne']
        ring
      simp only [hr1, ↓reduceIte]
      refine (limsup_poisson_upper_and_lower_tail_le M hcr_pos y hφ_top
        (eventually_p2Grid_bounds hsub hφ_top hc hn hr) hsc v hv).trans ?_
      rw [EReal.coe_le_coe_iff]
      have hrate : L ≤ linearRateReal alpha lam mu (1 / cr) y :=
        mul_log_le_linearRateReal M.alpha_pos M.lam_pos M.mu_pos (one_div_pos.mpr hcr_pos) hy.le
      have hcr_mul : (alpha * mu * cr / (lam + mu)) * v ≤ (alpha * mu * c / (lam + mu)) * v := by
        have hcoef : 0 ≤ alpha * mu / (lam + mu) * v := by
          have := M.alpha_pos; have := M.mu_pos; have := hv.1; positivity
        calc (alpha * mu * cr / (lam + mu)) * v
            = (alpha * mu / (lam + mu) * v) * cr := by ring
          _ ≤ (alpha * mu / (lam + mu) * v) * c := mul_le_mul_of_nonneg_left hcr_le hcoef
          _ = (alpha * mu * c / (lam + mu)) * v := by ring
      linarith
    · simp only [hr1, ↓reduceIte, measure_empty, ENNReal.log_zero]
      have hbot : ∀ᶠ T : ℝ in atTop, ((invNormSpeed φ T : ℝ) : EReal) * ⊥ = ⊥ := by
        filter_upwards [eventually_invNormSpeed_pos hφ_top] with T hpos
        exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hpos))
      rw [limsup_congr hbot, limsup_const_bot]
      exact bot_le
  have hL_eq : -(x - 2 * δ) * Real.log ((lam + mu) / lam) + ε = -L + ε := by
    dsimp only [L, y]; ring
  rw [hL_eq]
  have hε_add : ((-a : ℝ) : EReal) ≤ ((-L + ε : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  have hinv0 := tendsto_invNormSpeed_zero hφ_top
  rw [TauCeti.Probability.limsup_mul_log_add hinv0,
    TauCeti.Probability.limsup_mul_log_add hinv0,
    TauCeti.Probability.limsup_mul_log_add hinv0]
  exact max_le (max_le (max_le (hF1.trans hε_add) (hF2.trans hε_add)) (hF3.trans hε_add)) hF4

/-- Scaled logarithmic upper bound for the hitting-and-growth probability `P_2`: for any sublinear
scaling with power growth, any `x > 0`, `δ ∈ (0, x / 2)`, `c > 0`, and `ε > 0`, the scaled
logarithmic `limsup` of
`P(x ≤ ξ_T(1), ∃ t ∈ [1 - c φ(T) / T, 1], ξ_T(t) ≤ δ)` is at most
`-(x - 2 * δ) * Real.log ((lam + mu) / lam) + ε`. -/
theorem limsup_P2_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ)
    {x δ c ε : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < x) (hc : 0 < c) (hε : 0 < ε) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P ({ω | x ≤ M.xiScaled φ T 1 ω} ∩
          {ω | ∃ t ∈ Icc (1 - c * φ T / T) 1, M.xiScaled φ T t ω ≤ δ}))) atTop ≤
      ((-(x - 2 * δ) * Real.log ((lam + mu) / lam) + ε : ℝ) : EReal) := by
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  have hφ_top : Tendsto φ atTop atTop := hpow.tendsto_atTop
  let L : ℝ := (x - 2 * δ) * Real.log ((lam + mu) / lam)
  let a : ℝ := max L ((c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1)) + 1
  have ha_ge_L : L ≤ a := le_trans (le_max_left _ _) (by linarith)
  have ha_ge_c : (c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1) ≤ a :=
    le_trans (le_max_right _ _) (by linarith)
  have ha_pos : 0 < a := by
    have hexp1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : 0 < (c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1) := by
      have := M.alpha_pos; have := M.lam_pos; positivity
    linarith
  obtain ⟨v, hv, hv_eps⟩ :=
    exists_Ioo_mul_sub_mul_log_lt
      (C := alpha * mu * c / (lam + mu))
      (div_nonneg (mul_nonneg (mul_nonneg M.alpha_pos.le M.mu_pos.le) hc.le) hlm.le) hε
  let n : ℕ := ⌈(c * alpha * lam / (a * (lam + mu))) * (Real.exp (2 * a / δ) - 1)⌉₊ + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_a : (c * alpha * lam / ((n : ℝ) * (lam + mu))) * (Real.exp (2 * a / δ) - 1) ≤ a := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ge : (c * alpha * lam / (a * (lam + mu))) * (Real.exp (2 * a / δ) - 1) ≤ (n : ℝ) := by
      dsimp only [n]; push_cast
      linarith [Nat.le_ceil ((c * alpha * lam / (a * (lam + mu))) * (Real.exp (2 * a / δ) - 1))]
    have h1 := mul_le_mul_of_nonneg_left hn_ge ha_pos.le
    have h2 : a * ((c * alpha * lam / (a * (lam + mu))) * (Real.exp (2 * a / δ) - 1)) =
        (c * alpha * lam / (lam + mu)) * (Real.exp (2 * a / δ) - 1) := by
      field_simp [ha_pos.ne', hlm.ne']
    rw [h2] at h1
    have h3 := (div_le_iff₀ hnR).mpr h1
    have h4 : (c * alpha * lam / (lam + mu)) * (Real.exp (2 * a / δ) - 1) / (n : ℝ) =
        (c * alpha * lam / ((n : ℝ) * (lam + mu))) * (Real.exp (2 * a / δ) - 1) := by
      field_simp [hnR.ne', hlm.ne']
    rwa [h4] at h3
  let tp : ℕ → ℝ → ℝ := p2Grid c n φ
  have hev_cover :
      ∀ᶠ T : ℝ in atTop,
        P ({ω | x ≤ M.xiScaled φ T 1 ω} ∩
          {ω | ∃ t ∈ Icc (1 - c * φ T / T) 1, M.xiScaled φ T t ω ≤ δ}) ≤
          ∑ r ∈ Finset.range n, (
            P {ω | 2 * a * φ T ≤ ((M.ν₁ T ω - M.ν₁ (T * tp r T) ω : ℕ) : ℝ)} +
            P {ω | (∀ u ∈ Icc (T * tp (r + 1) T) T, ⌊δ * φ T⌋₊ < M.xi u ω) ∧
                   ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * tp (r + 1) T) ω ∧
                   (∑ k ∈ Finset.Ioc (M.ν₂ (T * tp (r + 1) T) ω) (M.ν₂ T ω),
                      M.ζ k (M.preState 0 k ω) ω : ℝ) ≤ 2 * a * φ T} +
            P {ω | δ * φ T ≤ ((M.ν₁ (T * tp (r + 1) T) ω - M.ν₁ (T * tp r T) ω : ℕ) : ℝ)} +
            P (if r + 1 < n then
                 {ω | (x - 2 * δ) * φ T ≤ (M.ν₁ T ω - M.ν₁ (T * tp (r + 1) T) ω : ℝ)} ∩
                   {ω | (M.ν₂ T ω - M.ν₂ (T * tp (r + 1) T) ω : ℝ) ≤ v * φ T}
               else ∅)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_top.eventually_gt_atTop 0,
      hφ_top.eventually_ge_atTop (1 / δ), eventually_mul_le_of_isSublinearScaling hsub hc] with
        T hT hφT hφδ hcφ
    have h1leδ : 1 ≤ δ * φ T := by
      have := mul_le_mul_of_nonneg_left hφδ hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    refine (measure_mono
      (p2_partition_cover M (a := a) hn_pos hT hφT hδ h2δ hc hv.1 hcφ h1leδ)).trans
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
    exact (measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
  have hle_sup := limsup_le_limsup (hev_cover.mono fun T hT ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone hT)
      (show (0 : EReal) ≤ ((invNormSpeed φ T : ℝ) : EReal) by
        exact_mod_cast (invNormSpeed φ T).coe_nonneg))
  refine hle_sup.trans ?_
  rw [TauCeti.Probability.limsup_mul_log_finset_sum (tendsto_invNormSpeed_zero hφ_top)
    (eventually_invNormSpeed_pos hφ_top)]
  refine Finset.sup_le fun r hr ↦ ?_
  exact limsup_p2_branch_le M hsub hφ_top hδ h2δ hc ha_pos hv hn_pos (Finset.mem_range.mp hr)
    ha_ge_L ha_ge_c hn_a hv_eps hε

/-! ### Section 3.2: Right-Tail Bounds and Theorem 2.6 -/

/-- Right-tail scaled logarithmic upper bound (\ref{02.03.7}) in the sublinear regime:
under `IsSublinearScaling φ` and `ExistsPowerGrowthScaling φ`, for every `x > 0`,
`limsup_{T → ∞} (1 / φ(T)) ln P(ξ_T(1) ≥ x) ≤ -moderateRate lam mu x`. -/
theorem limsup_xiScaled_tail_le_moderateRate [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ) {x : ℝ} (hx : 0 < x) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
      -(moderateRate lam mu x : EReal) := by
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  have hlog_pos : 0 < Real.log ((lam + mu) / lam) :=
    Real.log_pos ((one_lt_div M.lam_pos).mpr (by linarith [M.mu_pos]))
  have hφ_top : Tendsto φ atTop atTop := hpow.tendsto_atTop
  have hstep : ∀ δ ε : ℝ, 0 < δ → 2 * δ < x → 0 < ε →
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
        ((-(x - 2 * δ) * Real.log ((lam + mu) / lam) + ε : ℝ) : EReal) := by
    intro δ ε hδ h2δ hε
    let L : ℝ := (x - 2 * δ) * Real.log ((lam + mu) / lam)
    have hL_pos : 0 < L := mul_pos (sub_pos.mpr h2δ) hlog_pos
    let c : ℝ := 2 * (lam + mu) * L / (alpha * mu)
    have hc : 0 < c := by have := M.alpha_pos; have := M.mu_pos; positivity
    let a : ℝ := max L ((3 * c * alpha * lam / (lam + mu)) * (Real.exp 1 - 1))
    have h1_eq : alpha * mu * c / (2 * (lam + mu)) = L := by
      dsimp only [c]; field_simp [M.alpha_pos.ne', M.mu_pos.ne', hlm.ne']
    have hP1 := limsup_P1_le M hsub hpow hδ hc (a := a) (le_max_right _ _)
    have hP2 := limsup_P2_le M hsub hpow hδ h2δ hc hε
    have hP1_le :
        limsup (fun T : ℝ ↦ ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω})) atTop ≤
          ((-(x - 2 * δ) * Real.log ((lam + mu) / lam) + ε : ℝ) : EReal) := by
      refine hP1.trans ?_
      rw [EReal.coe_le_coe_iff, h1_eq]
      have hmin : L ≤ min L a := le_min le_rfl (le_max_left _ _)
      dsimp only [L] at hmin ⊢
      linarith
    have hsplit : ∀ T : ℝ,
        P {ω | x ≤ M.xiScaled φ T 1 ω} ≤
          P {ω | ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω} +
            P ({ω | x ≤ M.xiScaled φ T 1 ω} ∩
              {ω | ∃ t ∈ Icc (1 - c * φ T / T) 1, M.xiScaled φ T t ω ≤ δ}) := by
      intro T
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hall : ∀ t ∈ Icc (1 - c * φ T / T) 1, δ < M.xiScaled φ T t ω
      · exact Or.inl hall
      · push Not at hall
        exact Or.inr ⟨hω, hall⟩
    refine (limsup_le_limsup (Eventually.of_forall fun T ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsplit T))
        (by exact_mod_cast (invNormSpeed φ T).coe_nonneg))).trans ?_
    rw [TauCeti.Probability.limsup_mul_log_add (tendsto_invNormSpeed_zero hφ_top)]
    exact max_le hP1_le hP2
  have hmod_eq : -(moderateRate lam mu x : EReal) =
      ((-(x * Real.log ((lam + mu) / lam)) : ℝ) : EReal) := by
    rw [moderateRate_of_nonneg lam mu hx.le, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_pos hx hlog_pos).le, EReal.coe_neg]
  rw [hmod_eq]
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  have hr' : -(x * Real.log ((lam + mu) / lam)) < r := EReal.coe_lt_coe_iff.mp hr
  let η : ℝ := r + x * Real.log ((lam + mu) / lam)
  have hη : 0 < η := by dsimp only [η]; linarith
  let δ : ℝ := min (x / 4) (η / (4 * Real.log ((lam + mu) / lam)))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hη (by positivity))
  have h2δ : 2 * δ < x := by linarith [min_le_left (x / 4) (η / (4 * Real.log ((lam + mu) / lam)))]
  have hδ_eta : 2 * δ * Real.log ((lam + mu) / lam) ≤ η / 2 := by
    have h2 := mul_le_mul_of_nonneg_right
      (min_le_right (x / 4) (η / (4 * Real.log ((lam + mu) / lam)))) hlog_pos.le
    have h3 : η / (4 * Real.log ((lam + mu) / lam)) * Real.log ((lam + mu) / lam) = η / 4 := by
      field_simp [hlog_pos.ne']
    linarith
  refine (hstep δ (η / 2) hδ h2δ (half_pos hη)).trans ?_
  rw [EReal.coe_le_coe_iff]
  dsimp only [η] at hδ_eta ⊢
  linarith

/-- Right-tail scaled logarithmic lower bound (\ref{23.11.24}) in the sublinear regime:
under `IsSublinearScaling φ` and `ExistsPowerGrowthScaling φ`, for every `x > 0`,
`-moderateRate lam mu x ≤ liminf_{T → ∞} (1 / φ(T)) ln P(ξ_T(1) ≥ x)`. -/
theorem liminf_xiScaled_tail_ge_moderateRate [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ) {x : ℝ} (hx : 0 < x) :
    -(moderateRate lam mu x : EReal) ≤
      liminf (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
  let c : ℝ := x / alpha
  have hc : 0 < c := div_pos hx M.alpha_pos
  have hcφ := eventually_mul_le_of_isSublinearScaling hsub hc
  have hlow := liminf_xi_tail_ge_variational M hc hpow.tendsto_atTop hcφ hx
  rwa [linearRate_variational_eq_of_le M.alpha_pos hx,
    ← moderateRate_of_nonneg lam mu hx.le] at hlow

/-- **Theorem 2.6 (Moderate Deviations Principle, sublinear regime)**: Under sublinear scaling
`IsSublinearScaling φ` and power-growth lower bound `ExistsPowerGrowthScaling φ`, the family
`ξ_T(1)` satisfies the large deviation principle with normalizing function `φ` and good rate
function `moderateRate lam mu`. -/
theorem theorem_2_2_moderate_ldp [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ) :
    SatisfiesLDP P (fun T ω ↦ M.xiScaled φ T 1 ω) φ (moderateRate lam mu) := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  refine satisfiesLDP_moderateRate_of_tail_bounds M.lam_pos M.mu_pos
    (fun T ↦ M.measurable_xiScaled φ T 1) hpow.tendsto_atTop ?_
    (fun _ hx ↦ limsup_xiScaled_tail_le_moderateRate M hsub hpow hx)
    (fun _ hx ↦ liminf_xiScaled_tail_ge_moderateRate M hsub hpow hx)
  filter_upwards [hpow.tendsto_atTop.eventually_ge_atTop 0] with T hT ω
  exact M.xiScaled_nonneg hT 1 ω

/-- Canonical `TauCeti.Probability.HasLDP` form of Theorem 2.6 (Moderate Deviations Principle). -/
theorem theorem_2_2_moderate_hasLDP [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hsub : IsSublinearScaling φ) (hpow : ExistsPowerGrowthScaling φ) :
    TauCeti.Probability.HasLDP atTop (invNormSpeed φ)
      (fun T : ℝ ↦ P.map (fun ω ↦ M.xiScaled φ T 1 ω)) (moderateRate lam mu) :=
  (theorem_2_2_moderate_ldp M hsub hpow).hasLDP (fun T ↦ M.measurable_xiScaled φ T 1)

/-! ### Non-Vacuity / Joint-Hypothesis Instantiation Witnesses -/

/-- Non-vacuity witness for the moderate (sublinear) regime: for any `alpha, lam, mu > 0`, the
square-root scaling `φ(T) = √T` satisfies both `IsSublinearScaling` and `ExistsPowerGrowthScaling`,
and `canonicalCatastropheModel` satisfies `SatisfiesLDP` with rate `moderateRate lam mu`. -/
theorem moderate_regime_nonvacuous {alpha lam mu : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) :
    IsSublinearScaling Real.sqrt ∧
      ExistsPowerGrowthScaling Real.sqrt ∧
      SatisfiesLDP (catastropheMeasure alpha lam mu)
        (fun T ω ↦ (canonicalCatastropheModel halpha hlam hmu).xiScaled Real.sqrt T 1 ω)
        Real.sqrt (moderateRate lam mu) := by
  have hsub : IsSublinearScaling Real.sqrt := by
    rw [isSublinearScaling_def]
    have hsqrt_top : Tendsto (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    refine (tendsto_inv_atTop_zero.comp hsqrt_top).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_eq_rpow]
    have h1 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hT]; norm_num
    have hpos : (T ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hT (1 / 2 : ℝ)).ne'
    calc (T ^ (1 / 2 : ℝ))⁻¹ = T ^ (1 / 2 : ℝ) / (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) := by
          field_simp [hpos]
      _ = T ^ (1 / 2 : ℝ) / T := by rw [h1]
  have hpow : ExistsPowerGrowthScaling Real.sqrt := by
    rw [existsPowerGrowthScaling_def]
    refine ⟨1 / 4, (hasPowerGrowthScaling_def _ _).mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
    refine (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT]
    norm_num
  exact ⟨hsub, hpow, theorem_2_2_moderate_ldp (canonicalCatastropheModel halpha hlam hmu) hsub hpow⟩

/-- Non-vacuity witness for linear-regime scaling: for any `k > 0`, `φ(T) = k * T` satisfies both
`IsLinearScaling` and `ExistsPowerGrowthScaling`. -/
theorem linear_regime_scaling_nonvacuous {k : ℝ} (hk : 0 < k) :
    IsLinearScaling (fun T : ℝ ↦ k * T) k ∧
      ExistsPowerGrowthScaling (fun T : ℝ ↦ k * T) := by
  rw [isLinearScaling_def, existsPowerGrowthScaling_def]
  refine ⟨⟨hk, ?_⟩, ⟨1 / 2, (hasPowerGrowthScaling_def _ _).mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (mul_div_cancel_right₀ k hT.ne').symm
  · have h1 : Tendsto (fun T : ℝ ↦ k * T ^ (1 / 2 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hk (tendsto_rpow_atTop (by norm_num))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h2 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hT]; norm_num
    field_simp [(Real.rpow_pos_of_pos hT (1 / 2 : ℝ)).ne']
    nlinarith

/-- Non-vacuity witness for superlinear-regime scaling: `φ(T) = T ^ 2` satisfies both
`IsSuperlinearScaling` and `ExistsPowerGrowthScaling`. -/
theorem superlinear_regime_scaling_nonvacuous :
    IsSuperlinearScaling (fun T : ℝ ↦ T ^ 2) ∧
      ExistsPowerGrowthScaling (fun T : ℝ ↦ T ^ 2) := by
  rw [isSuperlinearScaling_def, existsPowerGrowthScaling_def]
  refine ⟨?_, ⟨1 / 2, (hasPowerGrowthScaling_def _ _).mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [id_eq]
    field_simp [hT.ne']
  · refine (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hsq : T ^ (2 : ℕ) = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
    rw [hsq, ← Real.rpow_sub hT]
    norm_num

end Papers.arxiv_2411_19255

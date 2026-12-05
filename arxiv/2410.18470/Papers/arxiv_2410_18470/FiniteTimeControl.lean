module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.QuasiFejer
public import Papers.arxiv_2410_18470.SingleIntegratorStationary

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Time Bearing-Only Control Law (Section 3.1.3, Theorem 3)

This module formalizes Section 3.1.3 of Le-Phan, Nguyen, Ahn, and Trinh (`arXiv:2410.18470v1`,
`lines 399-531`, Eq. `(19)` and ):

1. **Signed power control (`sigPow`, `BeaconConfig.finiteTimeControl`)**:
   `u(p) = sig^a(∑ i, ω_i • g_i(p))` (`Eq. (19)`) for `a ∈ (0, 1)`, and
   `norm_rpow_add_one_le_sum_abs_rpow`: `‖x‖^(a + 1) ≤ ∑ k, |x_k|^(a + 1)` for `a ∈ [0, 1]`.
2. **Global asymptotic convergence and safe-ball coercivity**:
   - `BeaconConfig.tendsto_of_finiteTimeControl`: global asymptotic convergence `p(t) → p*` for
     every collision-free trajectory.
   - `BeaconConfig.lyapDissipationChi` and `BeaconConfig.distRatioLowerBound`:
     spectral ratio `χ = λ_min(M*)² / (4 λ_max(M*))` and distance ratio
     `h(r) = (min_i d_i* - r) / (r + max_i d_i*)²`.
   - `BeaconConfig.norm_gradControl_sq_ge_of_mem_safeBall`: `χ * h(R) * V₀(q) ≤ ‖gradControl q‖²`
     inside `B_R`.
3. **Finite-time convergence (Theorem 3)**:
   - `BeaconConfig.finiteTime_of_finiteTimeControl_mem_safeBall`,
     `BeaconConfig.finiteTime_of_finiteTimeControl_sublevel`, and
     `BeaconConfig.exists_eq_of_finiteTimeControl`: finite-time convergence `p(t) = p*` for
     `t ≥ T`, with explicit settling-time bound `T₀ = 2 V₀(p(0))^((1 - a)/2) / (κ (1 - a))`
     inside `B_R`, where `κ = (χ h(R))^((a + 1)/2)`.
4. **Refuted printed details in Theorem 3 (`ErrataWitnesses`)**:
   - `not_dim_rpow_mul_norm_le_sum_abs_rpow`: refutes the reversed Hölder inequality
     `-∑ k, (w_k²)^((a+1)/2) ≤ -d^((1-a)/2) (∑ k, w_k²)^((a+1)/2)` at `w = (1, 0, ..., 0)`.
   - `not_eq_zero_at_printed_settling_time`: refutes the denominator exponent `κ^((a+1)/2)` in
     the printed settling time `T_printed = 2 V(0)^((1-a)/2) / (κ^((a+1)/2) (1 - a))` by
     exhibiting the exact solution of `V'(t) = -κ V(t)^((a+1)/2)` with `V(T_printed) > 0`.

## Main declarations

- `Papers.arxiv_2410_18470.sigPow`
- `Papers.arxiv_2410_18470.BeaconConfig.finiteTimeControl`
- `Papers.arxiv_2410_18470.BeaconConfig.lyapDissipationChi`
- `Papers.arxiv_2410_18470.BeaconConfig.distRatioLowerBound`
- `Papers.arxiv_2410_18470.BeaconConfig.finiteTimeDecayRate`
- `Papers.arxiv_2410_18470.BeaconConfig.norm_gradControl_sq_ge_of_mem_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_finiteTimeControl`
- `Papers.arxiv_2410_18470.BeaconConfig.finiteTime_of_finiteTimeControl_mem_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.finiteTime_of_finiteTimeControl_sublevel`
- `Papers.arxiv_2410_18470.BeaconConfig.exists_eq_of_finiteTimeControl`
- `Papers.arxiv_2410_18470.not_dim_rpow_mul_norm_le_sum_abs_rpow`
- `Papers.arxiv_2410_18470.not_eq_zero_at_printed_settling_time`

## Source correspondence

- `autosam.tex`:
  - Section 3.1.3 & Theorem 3 (`lines 399-531`, Eq. `(19)`, ):
    `sigPow`, `BeaconConfig.finiteTimeControl`, `norm_rpow_add_one_le_sum_abs_rpow`,
    `BeaconConfig.lyapDissipationChi`, `BeaconConfig.distRatioLowerBound`,
    `BeaconConfig.norm_gradControl_sq_ge_of_mem_safeBall`,
    `BeaconConfig.tendsto_of_finiteTimeControl`,
    `BeaconConfig.finiteTime_of_finiteTimeControl_mem_safeBall`,
    `BeaconConfig.finiteTime_of_finiteTimeControl_sublevel`,
    `BeaconConfig.exists_eq_of_finiteTimeControl`.

## Formalization Notes

- In Theorem 3 (`autosam.tex:473-476, 509`), the proof asserts
  `-∑ k, (w_k²)^((a+1)/2) ≤ -d^((1-a)/2) (∑ k, w_k²)^((a+1)/2)` for `a ∈ (0, 1)`. For `d ≥ 2`
  and `a < 1`, this reverses Hölder's inequality (`not_dim_rpow_mul_norm_le_sum_abs_rpow` shows
  `∑ k, |w_k|^(a+1) < d^((1-a)/2) ‖w‖^(a+1)` at `w = (1, 0, ..., 0)`). The valid lower bound is
  `‖w‖^(a+1) ≤ ∑ k, |w_k|^(a+1)` (`norm_rpow_add_one_le_sum_abs_rpow`), giving unit leading
  factor `κ = (χ h(R))^((a+1)/2)` rather than `d^((1-a)/2) (χ h(R))^((a+1)/2)`.
- In Theorem 3 (`autosam.tex:511`), the settling-time bound is printed as
  `T ≤ 2 V(0)^((1-a)/2) / (κ^((a+1)/2) (1 - a))`; integrating `V' ≤ -κ V^((a+1)/2)` yields
  denominator `κ (1 - a)` rather than `κ^((a+1)/2) (1 - a)`
  (`not_eq_zero_at_printed_settling_time` exhibits an explicit solution with `V(T_printed) > 0`).
-/

public section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_18470

section FiniteTimeControl

/-- Componentwise signed power `sig^a(x)_k = sgn(x_k) |x_k|^a` (`autosam.tex`, line 404). -/
@[expose] noncomputable def sigPow {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ ODE.scalarSgn (x.ofLp k) * |x.ofLp k| ^ a

theorem sigPow_def {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sigPow a x = WithLp.toLp 2 fun k : Fin d ↦ ODE.scalarSgn (x.ofLp k) * |x.ofLp k| ^ a := rfl

@[simp]
theorem sigPow_apply {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (sigPow a x).ofLp k = ODE.scalarSgn (x.ofLp k) * |x.ofLp k| ^ a := rfl

/-- Exact pairing identity `⟪x, sig^a(x)⟫ = ∑ k, |x_k|^(a + 1)` for `a > 0`. -/
theorem inner_sigPow_self {d : ℕ} {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, sigPow a x⟫_ℝ = ∑ k : Fin d, |x.ofLp k| ^ (a + 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sigPow_apply,
    show ODE.scalarSgn (x.ofLp k) * |x.ofLp k| ^ a * x.ofLp k =
      (x.ofLp k * ODE.scalarSgn (x.ofLp k)) * |x.ofLp k| ^ a by ring,
    ODE.mul_scalarSgn_eq_abs]
  by_cases hk : x.ofLp k = 0
  · simp [hk, Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  · rw [mul_comm, ← Real.rpow_add_one (abs_ne_zero.mpr hk)]

/-- `ℓ^{a+1}`–`ℓ^2` norm inequality (`autosam.tex`, Theorem 3): for `a ∈ [0, 1]`,
`‖x‖^(a + 1) ≤ ∑ k, |x_k|^(a + 1)`. -/
theorem norm_rpow_add_one_le_sum_abs_rpow {d : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ (a + 1) ≤ ∑ k : Fin d, |x.ofLp k| ^ (a + 1) := by
  have ha1_pos : 0 < a + 1 := by linarith [ha.1]
  by_cases hx : x = 0
  · subst hx; simp [Real.zero_rpow ha1_pos.ne']
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hterm : ∀ k : Fin d, (|x.ofLp k| / ‖x‖) ^ (2 : ℝ) ≤ (|x.ofLp k| / ‖x‖) ^ (a + 1) := by
      intro k
      have hk_le : |x.ofLp k| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k
      rcases (div_nonneg (abs_nonneg (x.ofLp k)) hnx_pos.le).eq_or_lt with hr0 | hr_pos
      · rw [← hr0, Real.zero_rpow (by norm_num), Real.zero_rpow ha1_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hr_pos ((div_le_one hnx_pos).mpr hk_le)
          (by linarith [ha.2])
    have hsum_sq : ∑ k : Fin d, (|x.ofLp k| / ‖x‖) ^ (2 : ℝ) = 1 := by
      have hsq_norm : ∑ k : Fin d, |x.ofLp k| ^ 2 = ‖x‖ ^ 2 := by
        have h1 : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h1
        convert h1 using 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [sq_abs, sq]
      calc
        ∑ k : Fin d, (|x.ofLp k| / ‖x‖) ^ (2 : ℝ)
            = (∑ k : Fin d, |x.ofLp k| ^ 2) / ‖x‖ ^ 2 := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
        _ = 1 := by rw [hsq_norm, div_self (pow_ne_zero 2 hnx_pos.ne')]
    have hmul := mul_le_mul_of_nonneg_left (hsum_sq ▸ Finset.sum_le_sum fun k _ ↦ hterm k)
      (Real.rpow_pos_of_pos hnx_pos (a + 1)).le
    rw [mul_one, Finset.mul_sum] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.div_rpow (abs_nonneg _) hnx_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hnx_pos (a + 1)).ne']

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Finite-time bearing-only control law `u(p) = sig^a(∑ i, ω_i g_i(p))` (`Eq. (19)`). -/
@[expose] noncomputable def finiteTimeControl (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  sigPow a (cfg.gradControl p)

theorem finiteTimeControl_def (a : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    cfg.finiteTimeControl a p = sigPow a (cfg.gradControl p) := rfl

/-- Spectral dissipation constant `χ = λ_min(M*)² / (4 λ_max(M*))`
(`autosam.tex`, line 498). -/
@[expose] noncomputable def lyapDissipationChi [NeZero d] (pStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let hH := cfg.eqProjMatrix_isHermitian pStar
  hH.minEigenvalue ^ 2 / (4 * hH.maxEigenvalue)

theorem lyapDissipationChi_def [NeZero d] (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.lyapDissipationChi pStar =
      let hH := cfg.eqProjMatrix_isHermitian pStar
      hH.minEigenvalue ^ 2 / (4 * hH.maxEigenvalue) := rfl

theorem lyapDissipationChi_pos [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) : 0 < cfg.lyapDissipationChi pStar := by
  rw [lyapDissipationChi_def]; dsimp only
  have hl_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue :=
    (cfg.posDef_eqProjMatrix hne).minEigenvalue_pos
  have hu_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).maxEigenvalue :=
    lt_of_lt_of_le hl_pos (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue_le_maxEigenvalue
  positivity

/-- Distance-ratio lower-bound function `h(r) = (min_i d_i* - r) / (r + max_i d_i*)²`
(`autosam.tex`, line 503). -/
@[expose] noncomputable def distRatioLowerBound (pStar : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  (cfg.minEqDist pStar - r) / (r + cfg.maxEqDist pStar) ^ 2

theorem distRatioLowerBound_def (pStar : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    cfg.distRatioLowerBound pStar r =
      (cfg.minEqDist pStar - r) / (r + cfg.maxEqDist pStar) ^ 2 := rfl

theorem distRatioLowerBound_pos_of_lt {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < cfg.minEqDist pStar) :
    0 < cfg.distRatioLowerBound pStar r := by
  rw [distRatioLowerBound_def]
  have hd_pos : 0 < cfg.maxEqDist pStar :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne) (cfg.minEqDist_le_maxEqDist pStar)
  exact div_pos (sub_pos.mpr hr) (sq_pos_of_pos (by linarith))

/-- Finite-time decay factor `κ = (χ h(R))^((a + 1)/2)` on `B_R` (`autosam.tex`, line 509). -/
@[expose] noncomputable def finiteTimeDecayRate [NeZero d] (pStar : EuclideanSpace ℝ (Fin d))
    (ε a : ℝ) : ℝ :=
  (cfg.lyapDissipationChi pStar *
    cfg.distRatioLowerBound pStar (cfg.safeRadius pStar ε)) ^ ((a + 1) / 2)

theorem finiteTimeDecayRate_def [NeZero d] (pStar : EuclideanSpace ℝ (Fin d)) (ε a : ℝ) :
    cfg.finiteTimeDecayRate pStar ε a =
      (cfg.lyapDissipationChi pStar *
        cfg.distRatioLowerBound pStar (cfg.safeRadius pStar ε)) ^ ((a + 1) / 2) := rfl

theorem finiteTimeDecayRate_pos [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {ε a : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) :
    0 < cfg.finiteTimeDecayRate pStar ε a := by
  rw [finiteTimeDecayRate_def]
  have hchi := cfg.lyapDissipationChi_pos hne
  have hh := cfg.distRatioLowerBound_pos_of_lt hne (cfg.safeRadius_pos hεR).le
    (cfg.safeRadius_lt_minEqDist hε0)
  exact Real.rpow_pos_of_pos (mul_pos hchi hh) _

/-- Time derivative of `V₀(p(t))` along Eq. `(19)` (`autosam.tex:467-477`):
`V₀'(t) = -∑ k, |[gradControl (p t)]_k|^(a + 1) ≤ -‖gradControl (p t)‖^(a + 1) ≤ 0`. -/
theorem hasDerivAt_bearingLyap_finiteTimeControl {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ i, p t ≠ cfg.pos i) :
    HasDerivAt (fun s ↦ cfg.bearingLyap pStar (p s))
      (-∑ k : Fin d, |(cfg.gradControl (p t)).ofLp k| ^ (a + 1)) t ∧
      -∑ k : Fin d, |(cfg.gradControl (p t)).ofLp k| ^ (a + 1) ≤
        -‖cfg.gradControl (p t)‖ ^ (a + 1) := by
  have hd0 := cfg.hasDerivAt_bearingLyap heq hp (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin d)))
    (by simpa using hne)
  simp only [sub_zero, zero_sub, inner_neg_right] at hd0
  rw [← gradControl_def, finiteTimeControl_def, inner_sigPow_self ha.1] at hd0
  exact ⟨hd0, neg_le_neg (norm_rpow_add_one_le_sum_abs_rpow ⟨ha.1.le, ha.2.le⟩ _)⟩

private lemma ac_bearingLyap_finiteTimeControl {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i)
    {a' b' : ℝ} (ha' : 0 ≤ a') (hab' : a' ≤ b') :
    AbsolutelyContinuousOnInterval (fun s ↦ cfg.bearingLyap pStar (p s)) a' b' := by
  let V : ℝ → ℝ := fun s ↦ cfg.bearingLyap pStar (p s)
  let V' : ℝ → ℝ := fun s ↦ -∑ k : Fin d, |(cfg.gradControl (p s)).ofLp k| ^ (a + 1)
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' s) s :=
    fun s hs ↦ (cfg.hasDerivAt_bearingLyap_finiteTimeControl heq ha (hp s hs) (hne s hs)).1
  have hV'_cont : ContinuousOn V' (Set.Ici (0 : ℝ)) := by
    have hfn : V' = -∑ k : Fin d, fun s ↦ |(cfg.gradControl (p s)).ofLp k| ^ (a + 1) := by
      ext s; simp [V']
    rw [hfn]
    refine (Finset.sum_induction _ (fun f ↦ ContinuousOn f (Set.Ici (0 : ℝ)))
      (fun _ _ hf hg ↦ hf.add hg)
      (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) fun k _ ↦ ?_).neg
    have hgrad_cont : ContinuousOn (fun s ↦ cfg.gradControl (p s)) (Set.Ici (0 : ℝ)) :=
      fun s hs ↦ ((cfg.continuousAt_gradControl_of_ne (hne s hs)).comp
        (hp s hs).continuousAt).continuousWithinAt
    exact (continuous_abs.comp_continuousOn
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp_continuousOn hgrad_cont)).rpow_const
      fun _ _ ↦ Or.inr (by linarith [ha.1])
  exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (fun s hs ↦ (hVd s (ha'.trans (Set.uIcc_of_le hab' ▸ hs).1)).continuousAt.continuousWithinAt)
    countable_empty
    (fun s hs ↦ hVd s (ha'.trans ((le_min le_rfl hab').trans hs.1.1.le)))
    ((hV'_cont.mono fun _ hs ↦ ha'.trans (Set.uIcc_of_le hab' ▸ hs).1).intervalIntegrable)

/-- Nonincrease `V₀(p(t)) ≤ V₀(p(0))` along collision-free trajectories of Eq. `(19)`. -/
theorem bearingLyap_le_initial_of_finiteTimeControl {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i)
    {t : ℝ} (ht : 0 ≤ t) :
    cfg.bearingLyap pStar (p t) ≤ cfg.bearingLyap pStar (p 0) := by
  have hVd := fun s hs ↦ cfg.hasDerivAt_bearingLyap_finiteTimeControl heq ha (hp s hs) (hne s hs)
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (fun s hs ↦ (hVd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).1.hasDerivWithinAt)
    (fun s hs ↦ by
      have h2 := (hVd s hs).2
      have h3 : 0 ≤ ‖cfg.gradControl (p s)‖ ^ (a + 1) := Real.rpow_nonneg (norm_nonneg _) _
      rw [neg_zero, zero_mul]
      linarith) ht

/-- **Theorem 3 (Global asymptotic convergence)** (`autosam.tex:458-478`): for any collision-free
trajectory of Eq. `(19)` with `a ∈ (0, 1)`, `p(t) → p*` as `t → ∞`. -/
theorem tendsto_of_finiteTimeControl [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hneStar : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i) :
    Tendsto p atTop (𝓝 pStar) := by
  let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  let dMax := cfg.maxEqDist pStar
  have hl_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hneStar).minEigenvalue_pos
  have hd_pos : 0 < dMax :=
    lt_of_lt_of_le (cfg.minEqDist_pos hneStar) (cfg.minEqDist_le_maxEqDist pStar)
  let V : ℝ → ℝ := fun s ↦ cfg.bearingLyap pStar (p s)
  have hV_nn : ∀ t ≥ 0, 0 ≤ V t := fun t _ ↦ cfg.bearingLyap_nonneg pStar (p t)
  let M_δ := quadBoundRoot lMin dMax (V 0)
  have hM_nn : 0 ≤ M_δ := quadBoundRoot_nonneg hl_pos hd_pos.le (hV_nn 0 le_rfl)
  have hnorm_le : ∀ t ≥ 0, ‖p t - pStar‖ ≤ M_δ := fun t ht ↦
    cfg.norm_sub_le_quadBoundRoot hneStar (hV_nn 0 le_rfl)
      (cfg.bearingLyap_le_initial_of_finiteTimeControl heq ha hp hne ht)
  let α_glob := (M_δ + 1) ^ (-(a + 1))
  have hα_pos : 0 < α_glob := Real.rpow_pos_of_pos (by linarith) _
  have hderiv_le :
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), deriv V t ≤ -α_glob * (V t) ^ (a + 1) := by
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    have hstep := cfg.hasDerivAt_bearingLyap_finiteTimeControl heq ha (hp t ht) (hne t ht)
    rw [hstep.1.deriv]
    have hV_u : V t ≤ (M_δ + 1) * ‖cfg.gradControl (p t)‖ := by
      have hinner := cfg.inner_sub_gradControl_le_neg_bearingLyap heq (p t)
      have hcs :
          -⟪p t - pStar, cfg.gradControl (p t)⟫_ℝ ≤ ‖p t - pStar‖ * ‖cfg.gradControl (p t)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hmul :
          ‖p t - pStar‖ * ‖cfg.gradControl (p t)‖ ≤ (M_δ + 1) * ‖cfg.gradControl (p t)‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hnorm_le t ht]) (norm_nonneg _)
      linarith
    have hrpow_le := Real.rpow_le_rpow (div_nonneg (hV_nn t ht) (by linarith))
      ((div_le_iff₀ (by linarith : 0 < M_δ + 1)).mpr (by linarith))
      (by linarith [ha.1] : 0 ≤ a + 1)
    rw [Real.div_rpow (hV_nn t ht) (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith), mul_comm] at hrpow_le
    dsimp only [α_glob]; linarith [hstep.2]
  obtain ⟨c, d₀, hc, hd₀, hpoly⟩ := ODE.exists_polynomial_bound_of_ae_deriv_le_neg_mul_rpow_gt_one
    (fun a' b' ha' hab' ↦ cfg.ac_bearingLyap_finiteTimeControl heq ha hp hne ha' hab')
    hV_nn hα_pos (by linarith [ha.1]) hderiv_le
  have hV_tendsto : Tendsto V atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.mpr ⟨0, hV_nn⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hpoly t ht).2⟩) ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp_pos : 0 < 1 / (a + 1 - 1) := div_pos zero_lt_one (by linarith [ha.1])
    refine ⟨max 0 (((ε / 2) ^ (-(a + 1 - 1)) - d₀) / c + 1), fun t ht ↦ ?_⟩
    have hbase_pos : 0 < c * t + d₀ := (hpoly t ((le_max_left 0 _).trans ht)).1
    have hbase_ge : (ε / 2) ^ (-(a + 1 - 1)) ≤ c * t + d₀ := by
      have h1 : ((ε / 2) ^ (-(a + 1 - 1)) - d₀) / c ≤ t := by
        linarith [(le_max_right 0 _).trans ht]
      have h2 := (div_le_iff₀ hc).mp h1
      linarith [show t * c = c * t by ring]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hbase_pos.le _)]
    have hle_half : (c * t + d₀) ^ (-(1 / (a + 1 - 1))) ≤ ε / 2 := by
      calc
        (c * t + d₀) ^ (-(1 / (a + 1 - 1)))
            ≤ ((ε / 2) ^ (-(a + 1 - 1))) ^ (-(1 / (a + 1 - 1))) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (half_pos hε) _) hbase_ge
                (neg_nonpos.mpr hexp_pos.le)
        _ = ε / 2 := by
              rw [← Real.rpow_mul (half_pos hε).le, show -(a + 1 - 1) * -(1 / (a + 1 - 1)) = 1 by
                have : a + 1 - 1 ≠ 0 := by linarith [ha.1]
                field_simp [this], Real.rpow_one]
    linarith
  have hquad_cont : Continuous (quadBoundRoot lMin dMax) := by
    have hfn : quadBoundRoot lMin dMax =
        fun x ↦ (2 * x / lMin + Real.sqrt ((2 * x / lMin) ^ 2 + 4 * (2 * x / lMin) * dMax)) / 2 :=
      funext fun x ↦ quadBoundRoot_def lMin dMax x
    rw [hfn]
    fun_prop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨0, fun t ht ↦
      cfg.norm_sub_le_quadBoundRoot hneStar (hV_nn t ht) (le_refl (V t))⟩) ?_
  exact (show quadBoundRoot lMin dMax 0 = 0 by rw [quadBoundRoot_def]; simp) ▸
    hquad_cont.continuousAt.tendsto.comp hV_tendsto

private lemma safeBall_spectral_pos [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i) {ε : ℝ} (hεR : ε < cfg.minEqDist pStar) :
    0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue ∧
      0 < (cfg.eqProjMatrix_isHermitian pStar).maxEigenvalue ∧
      0 < cfg.maxEqDist pStar ∧
      0 < cfg.safeRadius pStar ε := by
  have hlMin_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue :=
    (cfg.posDef_eqProjMatrix hne).minEigenvalue_pos
  have hlMax_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).maxEigenvalue :=
    lt_of_lt_of_le hlMin_pos (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue_le_maxEigenvalue
  have hdMax_pos : 0 < cfg.maxEqDist pStar :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne) (cfg.minEqDist_le_maxEqDist pStar)
  exact ⟨hlMin_pos, hlMax_pos, hdMax_pos, cfg.safeRadius_pos hεR⟩

/-- Quadratic lower bound `‖gradControl q‖² ≥ χ h(R) V₀(q)` inside `B_R`
(`autosam.tex:480-507`). -/
theorem norm_gradControl_sq_ge_of_mem_safeBall [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ cfg.safeBall pStar ε) :
    cfg.lyapDissipationChi pStar * cfg.distRatioLowerBound pStar (cfg.safeRadius pStar ε) *
        cfg.bearingLyap pStar q ≤
      ‖cfg.gradControl q‖ ^ 2 := by
  obtain ⟨hlMin_pos, hlMax_pos, hdMax_pos, hR_pos⟩ := cfg.safeBall_spectral_pos hne hεR
  let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  let lMax := (cfg.eqProjMatrix_isHermitian pStar).maxEigenvalue
  let R := cfg.safeRadius pStar ε
  have hV_nn : 0 ≤ cfg.bearingLyap pStar q := cfg.bearingLyap_nonneg pStar q
  by_cases hqp : q = pStar
  · rw [hqp, cfg.bearingLyap_self pStar hne, mul_zero]; exact sq_nonneg _
  · have hnorm_sq_pos : 0 < ‖q - pStar‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqp))
    let idx0 : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
    let dMinQ := Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ (cfg.distTo q)
    let dMaxQ := Finset.univ.sup' ⟨idx0, Finset.mem_univ _⟩ (cfg.distTo q)
    have hdMinQ_gt : ε < dMinQ :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ cfg.lt_distTo_of_mem_safeBall hq i
    have hdMinQ_pos : 0 < dMinQ := lt_trans hε0 hdMinQ_gt
    have hq_ball : ‖q - pStar‖ < R := by
      rw [safeBall_def, Metric.mem_ball, dist_eq_norm] at hq; exact hq
    have hdMaxQ_lt : dMaxQ < R + cfg.maxEqDist pStar :=
      (Finset.sup'_lt_iff _).mpr fun i _ ↦
        by linarith [cfg.distTo_le_norm_sub_add_maxEqDist pStar q i]
    have hdMaxQ_pos : 0 < dMaxQ := lt_of_lt_of_le hdMinQ_pos
      ((Finset.inf'_le (cfg.distTo q) (Finset.mem_univ idx0)).trans
        (Finset.le_sup' (cfg.distTo q) (Finset.mem_univ idx0)))
    have hcs : cfg.bearingLyap pStar q ^ 2 ≤ ‖q - pStar‖ ^ 2 * ‖cfg.gradControl q‖ ^ 2 := by
      have h1 := cfg.inner_sub_gradControl_le_neg_bearingLyap heq q
      have h2 : cfg.bearingLyap pStar q ≤ ‖q - pStar‖ * ‖cfg.gradControl q‖ :=
        le_trans (by linarith) ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))
      nlinarith
    have hcor1' : lMin * ‖q - pStar‖ ^ 2 ≤ 2 * dMaxQ * cfg.bearingLyap pStar q := by
      have hmin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue_mul_dotProduct_le
        (q - pStar).ofLp
      have hdot : (q - pStar).ofLp ⬝ᵥ (q - pStar).ofLp = ‖q - pStar‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hdot] at hmin
      exact hmin.trans (cfg.quad_eqProjMatrix_le_two_mul_sup_distTo_mul_bearingLyap hne q)
    have hcor2' : dMinQ * cfg.bearingLyap pStar q ≤ lMax * ‖q - pStar‖ ^ 2 := by
      have h1 := (le_div_iff₀ hdMinQ_pos).mp (cfg.co2_bearingLyap_le hne hε0 hq); linarith
    have hprod_chain :
        (lMin ^ 2 * dMinQ) * cfg.bearingLyap pStar q * ‖q - pStar‖ ^ 2 ≤
          (4 * lMax * dMaxQ ^ 2) * ‖cfg.gradControl q‖ ^ 2 * ‖q - pStar‖ ^ 2 := by
      calc
        (lMin ^ 2 * dMinQ) * cfg.bearingLyap pStar q * ‖q - pStar‖ ^ 2
            = (lMin * ‖q - pStar‖ ^ 2) * lMin * (dMinQ * cfg.bearingLyap pStar q) := by ring
        _ ≤ (2 * dMaxQ * cfg.bearingLyap pStar q) * lMin * (lMax * ‖q - pStar‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcor1' hlMin_pos.le) hcor2'
              (mul_nonneg hdMinQ_pos.le hV_nn) (by positivity)
        _ = (lMin * ‖q - pStar‖ ^ 2) * (2 * dMaxQ * lMax * cfg.bearingLyap pStar q) := by ring
        _ ≤ (2 * dMaxQ * cfg.bearingLyap pStar q) * (2 * dMaxQ * lMax * cfg.bearingLyap pStar q) :=
            mul_le_mul_of_nonneg_right hcor1' (by positivity)
        _ = (4 * lMax * dMaxQ ^ 2) * cfg.bearingLyap pStar q ^ 2 := by ring
        _ ≤ (4 * lMax * dMaxQ ^ 2) * (‖q - pStar‖ ^ 2 * ‖cfg.gradControl q‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (4 * lMax * dMaxQ ^ 2) * ‖cfg.gradControl q‖ ^ 2 * ‖q - pStar‖ ^ 2 := by ring
    have hcancel := le_of_mul_le_mul_right hprod_chain hnorm_sq_pos
    have hhR_eq : cfg.distRatioLowerBound pStar R = ε / (R + cfg.maxEqDist pStar) ^ 2 := by
      rw [distRatioLowerBound_def]; dsimp only [R]; rw [safeRadius_def]; ring
    have hhR_le : cfg.distRatioLowerBound pStar R ≤ dMinQ / dMaxQ ^ 2 := by
      rw [hhR_eq, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hdMaxQ_pos)]
      have hsq_le : dMaxQ ^ 2 ≤ (R + cfg.maxEqDist pStar) ^ 2 := by nlinarith
      nlinarith
    have hdiv_bound :
        cfg.lyapDissipationChi pStar * (dMinQ / dMaxQ ^ 2) * cfg.bearingLyap pStar q ≤
          ‖cfg.gradControl q‖ ^ 2 := by
      have h1 : ((lMin ^ 2 * dMinQ) * cfg.bearingLyap pStar q) / (4 * lMax * dMaxQ ^ 2) ≤
          ‖cfg.gradControl q‖ ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      convert h1 using 1
      rw [lyapDissipationChi_def]; dsimp only [lMin, lMax]
      field_simp [hlMax_pos.ne', hdMaxQ_pos.ne']
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhR_le (cfg.lyapDissipationChi_pos hne).le) hV_nn).trans hdiv_bound

/-- **Theorem 3 (Finite-time convergence inside `B_R`)** (`autosam.tex:478-511`): if
`p(t) ∈ B_R` for all `t ≥ 0` along Eq. `(19)` with `a ∈ (0, 1)`, then `p(t) = p*` for all
`t ≥ T₀ = 2 V₀(p(0))^((1 - a) / 2) / (κ (1 - a))`, where `κ = (χ h(R))^((a + 1) / 2)`. -/
theorem finiteTime_of_finiteTimeControl_mem_safeBall [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hp_ball : ∀ t ≥ 0, p t ∈ cfg.safeBall pStar ε) :
    let κ := cfg.finiteTimeDecayRate pStar ε a
    0 < κ ∧
      ∀ t ≥ 2 * (cfg.bearingLyap pStar (p 0)) ^ ((1 - a) / 2) / (κ * (1 - a)), p t = pStar := by
  intro κ
  have hκ_pos : 0 < κ := cfg.finiteTimeDecayRate_pos hne hε0 hεR
  have hchi_pos : 0 < cfg.lyapDissipationChi pStar := cfg.lyapDissipationChi_pos hne
  have hhR_pos : 0 < cfg.distRatioLowerBound pStar (cfg.safeRadius pStar ε) :=
    cfg.distRatioLowerBound_pos_of_lt hne (cfg.safeRadius_pos hεR).le
      (cfg.safeRadius_lt_minEqDist hε0)
  refine ⟨hκ_pos, fun t ht ↦ ?_⟩
  have hne_traj : ∀ s ≥ 0, ∀ i, p s ≠ cfg.pos i :=
    fun s hs i ↦ cfg.ne_pos_of_mem_safeBall hε0.le (hp_ball s hs) i
  let V : ℝ → ℝ := fun s ↦ cfg.bearingLyap pStar (p s)
  have hV_nn : ∀ s ≥ 0, 0 ≤ V s := fun s _ ↦ cfg.bearingLyap_nonneg pStar (p s)
  let q := (a + 1) / 2
  have hderiv_le : ∀ᵐ s ∂volume.restrict (Set.Ici (0 : ℝ)), deriv V s ≤ -κ * (V s) ^ q := by
    refine (ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ ?_
    have hstep := cfg.hasDerivAt_bearingLyap_finiteTimeControl heq ha (hp s hs) (hne_traj s hs)
    rw [hstep.1.deriv]
    have h2 := cfg.norm_gradControl_sq_ge_of_mem_safeBall hne heq hε0 hεR (hp_ball s hs)
    have h3 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hchi_pos.le hhR_pos.le) (hV_nn s hs))
      h2 (by dsimp only [q]; linarith [ha.1] : 0 ≤ q)
    have hpow_norm : (‖cfg.gradControl (p s)‖ ^ 2) ^ q = ‖cfg.gradControl (p s)‖ ^ (a + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; dsimp only [q]; push_cast; ring
    rw [hpow_norm, Real.mul_rpow (mul_nonneg hchi_pos.le hhR_pos.le) (hV_nn s hs)] at h3
    have hκ_eq : κ = (cfg.lyapDissipationChi pStar *
        cfg.distRatioLowerBound pStar (cfg.safeRadius pStar ε)) ^ q := by
      dsimp only [κ, q]; rw [finiteTimeDecayRate_def]
    rw [hκ_eq]; linarith [hstep.2, h3]
  have ht' : (0 : ℝ) + (V 0) ^ (1 - q) / (κ * (1 - q)) ≤ t := by
    rw [zero_add, show 1 - q = (1 - a) / 2 by dsimp only [q]; ring]
    convert ht using 1
    have h1a_ne : 1 - a ≠ 0 := by linarith [ha.2]
    field_simp [hκ_pos.ne', h1a_ne]; ring
  have hVt0 := ODE.eq_zero_of_ge_of_ae_deriv_le_neg_mul_rpow_lt_one
    (fun a' b' ha' hab' ↦ cfg.ac_bearingLyap_finiteTimeControl heq ha hp hne_traj ha' hab')
    hV_nn hκ_pos (by dsimp only [q]; linarith [ha.2]) hderiv_le ht'
  exact (cfg.bearingLyap_eq_zero_iff hne (p t)).mp hVt0

/-- **Theorem 3 (Sublevel-set finite-time convergence)**: if `V₀(p(0))` lies below the `B_R`
sublevel threshold `λ_min(M*) R² / (2 (R + max_i d_i*))`, then `p(t) ∈ B_R` for all `t ≥ 0` and
`p(t) = p*` for `t ≥ T₀`. -/
theorem finiteTime_of_finiteTimeControl_sublevel [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne_traj : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i)
    (hsub : cfg.bearingLyap pStar (p 0) <
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
        (2 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar))) :
    let κ := cfg.finiteTimeDecayRate pStar ε a
    0 < κ ∧
      ∀ t ≥ 2 * (cfg.bearingLyap pStar (p 0)) ^ ((1 - a) / 2) / (κ * (1 - a)), p t = pStar := by
  obtain ⟨hlMin_pos, _, hdMax_pos, hR_pos⟩ := cfg.safeBall_spectral_pos hne hεR
  have hp_ball : ∀ t ≥ 0, p t ∈ cfg.safeBall pStar ε := by
    intro t ht
    have hVt :=
      (cfg.bearingLyap_le_initial_of_finiteTimeControl heq ha hp hne_traj ht).trans_lt hsub
    have hnorm := (cfg.norm_sub_le_quadBoundRoot hne
      (cfg.bearingLyap_nonneg pStar (p t)) (le_refl _)).trans_lt
      (quadBoundRoot_lt_of_lt hlMin_pos hdMax_pos hR_pos (cfg.bearingLyap_nonneg pStar (p t)) hVt)
    rw [safeBall_def, Metric.mem_ball, dist_eq_norm]; exact hnorm
  exact cfg.finiteTime_of_finiteTimeControl_mem_safeBall hne heq hε0 hεR ha hp hp_ball

/-- **Theorem 3 (Global finite-time convergence)** (`autosam.tex:458-460`): every collision-free
trajectory of Eq. `(19)` with `a ∈ (0, 1)` reaches `p*` in finite time:
`∃ T ≥ 0, ∀ t ≥ T, p(t) = p*`. -/
theorem exists_eq_of_finiteTimeControl [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hneStar : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i) :
    ∃ T ≥ 0, ∀ t ≥ T, p t = pStar := by
  have hlim := cfg.tendsto_of_finiteTimeControl hneStar heq ha hp hne
  let ε := cfg.minEqDist pStar / 2
  have hε0 : 0 < ε := half_pos (cfg.minEqDist_pos hneStar)
  have hεR : ε < cfg.minEqDist pStar := half_lt_self (cfg.minEqDist_pos hneStar)
  have hball_nhds : cfg.safeBall pStar ε ∈ 𝓝 pStar := by
    rw [safeBall_def]; exact Metric.ball_mem_nhds pStar (cfg.safeRadius_pos hεR)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually hball_nhds)
  let T₁' := max 0 T₁
  let q : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ p (T₁' + s)
  have hq_deriv : ∀ s ≥ 0, HasDerivAt q (cfg.finiteTimeControl a (q s)) s := fun s hs ↦ by
    have hcomp := (hp (T₁' + s) (by linarith [le_max_left (0 : ℝ) T₁])).comp_const_add T₁' s
    simpa [q] using hcomp
  have hq_ball : ∀ s ≥ 0, q s ∈ cfg.safeBall pStar ε :=
    fun s hs ↦ hT₁ (T₁' + s) (by linarith [le_max_right (0 : ℝ) T₁])
  obtain ⟨_, hft⟩ :=
    cfg.finiteTime_of_finiteTimeControl_mem_safeBall hneStar heq hε0 hεR ha hq_deriv hq_ball
  let κ := cfg.finiteTimeDecayRate pStar ε a
  let T₂ := max 0 (2 * (cfg.bearingLyap pStar (q 0)) ^ ((1 - a) / 2) / (κ * (1 - a)))
  refine ⟨T₁' + T₂, add_nonneg (le_max_left _ _) (le_max_left _ _), fun t ht ↦ ?_⟩
  have hq_eq : q (t - T₁') = pStar := hft (t - T₁') ((le_max_right 0 _).trans (by linarith))
  simpa [q, add_sub_cancel] using hq_eq

/-- **Theorem 3** (global asymptotic convergence) specialized to `cfg.fermatWeberPoint hsub`. -/
theorem tendsto_fermatWeberPoint_of_finiteTimeControl
    (hsub : cfg.SubgradientCondition) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i) :
    Tendsto p atTop (𝓝 (cfg.fermatWeberPoint hsub)) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_finiteTimeControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) ha hp hne

/-- **Theorem 3** (safe-ball finite-time convergence) specialized to
`cfg.fermatWeberPoint hsub`. -/
theorem finiteTime_fermatWeberPoint_of_finiteTimeControl_mem_safeBall [NeZero d]
    (hsub : cfg.SubgradientCondition) {ε : ℝ} (hε0 : 0 < ε)
    (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub))
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hp_ball : ∀ t ≥ 0, p t ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε) :
    let pStar := cfg.fermatWeberPoint hsub
    let κ := cfg.finiteTimeDecayRate pStar ε a
    0 < κ ∧
      ∀ t ≥ 2 * (cfg.bearingLyap pStar (p 0)) ^ ((1 - a) / 2) / (κ * (1 - a)), p t = pStar :=
  cfg.finiteTime_of_finiteTimeControl_mem_safeBall (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hε0 hεR ha hp hp_ball

/-- **Theorem 3** (global finite-time convergence) specialized to `cfg.fermatWeberPoint hsub`. -/
theorem exists_eq_fermatWeberPoint_of_finiteTimeControl
    (hsub : cfg.SubgradientCondition) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t ≠ cfg.pos i) :
    ∃ T ≥ 0, ∀ t ≥ T, p t = cfg.fermatWeberPoint hsub := by
  have : NeZero d := neZero_dim cfg
  exact cfg.exists_eq_of_finiteTimeControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) ha hp hne

end BeaconConfig

end FiniteTimeControl

/-! ### Theorem 3 Errata Counterexamples (`autosam.tex:473-476, 509, 511`) -/

section ErrataWitnesses

/-- **Erratum counterexample 1 for Theorem 3** (`autosam.tex:473-476, 509`): for `d ≥ 2` and
`a ∈ (0, 1)`, the printed lower bound `d^((1 - a)/2) ‖x‖^(a + 1) ≤ ∑ k, |x_k|^(a + 1)` reverses
Hölder's inequality and fails at `x = (1, 0, ..., 0)`. -/
theorem not_dim_rpow_mul_norm_le_sum_abs_rpow {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin d),
      (d : ℝ) ^ ((1 - a) / 2) * ‖x‖ ^ (a + 1) ≤ ∑ k : Fin d, |x.ofLp k| ^ (a + 1) := by
  intro hall
  let i₀ : Fin d := ⟨0, by omega⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have hx_sq : ‖x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    simp [x, Pi.single_apply]
  have hx_norm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hx_sum : ∑ k : Fin d, |x.ofLp k| ^ (a + 1) = 1 := by
    simp [x, Pi.single_apply, apply_ite abs, Real.one_rpow,
      Real.zero_rpow (by linarith [ha.1] : a + 1 ≠ 0)]
  have hbound := hall x
  rw [hx_norm, Real.one_rpow, mul_one, hx_sum] at hbound
  have hgt_one : 1 < (d : ℝ) ^ ((1 - a) / 2) :=
    Real.one_lt_rpow (Nat.one_lt_cast.mpr (by omega)) (half_pos (sub_pos.mpr ha.2))
  linarith

/-- **Erratum counterexample 2 for Theorem 3** (`autosam.tex:511`): for `V'(t) = -κ V(t)^((a+1)/2)`
with `0 < κ < 1`, `a ∈ (0, 1)`, and `V(0) > 0`, the exact solution vanishes at
`T_exact = 2 V(0)^((1 - a)/2) / (κ (1 - a))`, whereas at the paper's printed settling time
`T_printed = 2 V(0)^((1 - a)/2) / (κ^((a + 1)/2) (1 - a)) < T_exact` one has `V(T_printed) > 0`. -/
theorem not_eq_zero_at_printed_settling_time {a κ V₀ : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hV₀ : 0 < V₀) :
    let q := (a + 1) / 2
    let c₀ := V₀ ^ ((1 - a) / 2)
    let V : ℝ → ℝ := fun t ↦ (max (c₀ - κ * ((1 - a) / 2) * t) 0) ^ (2 / (1 - a))
    let T_printed := 2 * V₀ ^ ((1 - a) / 2) / (κ ^ ((a + 1) / 2) * (1 - a))
    V 0 = V₀ ∧
      (∀ t ∈ Set.Ico (0 : ℝ) (2 * V₀ ^ ((1 - a) / 2) / (κ * (1 - a))),
        HasDerivAt V (-κ * (V t) ^ q) t) ∧
      0 < V T_printed := by
  intro q c₀ V T_printed
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha.2
  let p := (1 - a) / 2
  let r := 2 / (1 - a)
  have hp_pos : 0 < p := half_pos h1a_pos
  have hpr : p * r = 1 := by dsimp only [p, r]; field_simp [h1a_pos.ne']
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hV₀ p
  have hV0 : V 0 = V₀ := by
    dsimp only [V, c₀, p, r]
    rw [mul_zero, sub_zero, max_eq_left hc₀_pos.le, ← Real.rpow_mul hV₀.le, hpr, Real.rpow_one]
  refine ⟨hV0, fun t ht ↦ ?_, ?_⟩
  · have hlin_pos : 0 < c₀ - κ * p * t := by
      have ht_lt : t < c₀ / (κ * p) := by
        convert ht.2 using 1; dsimp only [c₀, p]; field_simp [hκ0.ne', h1a_pos.ne']
      linarith [(lt_div_iff₀ (mul_pos hκ0 hp_pos)).mp ht_lt]
    have hev : V =ᶠ[𝓝 t] fun u ↦ (c₀ - κ * p * u) ^ r := by
      have hopen : IsOpen {u : ℝ | 0 < c₀ - κ * p * u} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
      refine Filter.mem_of_superset (hopen.mem_nhds hlin_pos) fun u hu ↦ ?_
      change 0 < c₀ - κ * p * u at hu
      change V u = (c₀ - κ * p * u) ^ r
      dsimp only [V, p, r]
      rw [max_eq_left (le_of_lt hu)]
    have hbase : HasDerivAt (fun u : ℝ ↦ c₀ - κ * p * u) (-(κ * p)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (κ * p) * u) ((κ * p) * 1) t :=
        (hasDerivAt_id' t).const_mul (κ * p)
      convert h1.const_sub c₀ using 1; ring
    have hrpow : HasDerivAt (fun u : ℝ ↦ (c₀ - κ * p * u) ^ r)
        (r * (c₀ - κ * p * t) ^ (r - 1) * (-(κ * p))) t := by
      convert hbase.rpow_const (p := r) (Or.inl hlin_pos.ne') using 1; ring
    have hderiv_eq : r * (c₀ - κ * p * t) ^ (r - 1) * (-(κ * p)) = -κ * (V t) ^ q := by
      dsimp only [V, p, r, q]
      rw [max_eq_left hlin_pos.le, ← Real.rpow_mul hlin_pos.le]
      have hexp_eq : r - 1 = r * q := by dsimp only [r, q]; field_simp [h1a_pos.ne']; ring
      have hrp : r * p = 1 := by linarith [hpr]
      calc
        r * (c₀ - κ * p * t) ^ (r - 1) * -(κ * p)
            = -κ * (r * p) * (c₀ - κ * p * t) ^ (r * q) := by rw [hexp_eq]; ring
        _ = -κ * (c₀ - κ * p * t) ^ (r * q) := by rw [hrp]; ring
    exact (hrpow.congr_deriv hderiv_eq).congr_of_eventuallyEq hev
  · have hq_lt1 : q < 1 := by dsimp only [q]; linarith [ha.2]
    have hκ_pow : κ < κ ^ q := by simpa using Real.rpow_lt_rpow_of_exponent_gt hκ0 hκ1 hq_lt1
    have hT_lt : T_printed < c₀ / (κ * p) := by
      have h1 : T_printed < 2 * V₀ ^ ((1 - a) / 2) / (κ * (1 - a)) := by
        dsimp only [T_printed, q] at hκ_pow ⊢
        exact div_lt_div_of_pos_left (mul_pos zero_lt_two hc₀_pos) (mul_pos hκ0 h1a_pos)
          (mul_lt_mul_of_pos_right hκ_pow h1a_pos)
      convert h1 using 1; dsimp only [c₀, p]; field_simp [hκ0.ne', h1a_pos.ne']
    have hlin_pos : 0 < c₀ - κ * p * T_printed := by
      linarith [(lt_div_iff₀ (mul_pos hκ0 hp_pos)).mp hT_lt]
    dsimp only [V, p, r]
    rw [max_eq_left hlin_pos.le]
    exact Real.rpow_pos_of_pos hlin_pos _

end ErrataWitnesses

end Papers.arxiv_2410_18470

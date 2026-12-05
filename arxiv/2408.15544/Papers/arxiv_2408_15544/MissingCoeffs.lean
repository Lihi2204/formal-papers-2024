module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15544.MissingCoeffsDistortion
public import Papers.arxiv_2408_15544.RootsAndMeromorphic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp Radius of Concavity and Convexity for Missing-Coefficient Starlike Functions

This module formalizes the extremal family $f_{n,\varepsilon}$, the sharp radii of convexity of
order $\beta$ and uniform convexity, the auxiliary function $\Phi_1$, the unique root
$R_{n,\mathrm{Co}(A)} \in (0, 1)$, the sharp radius of concavity in $\mathcal{S}_0^{(n)}$, and
the odd-$n$ sign analysis for the unrotated extremal map $f_0$ from Section 2 of Molla Basir Ahamed
and Rajesh Hossain, *Sharp radius of concavity for certain classes of analytic functions*
(`arXiv:2408.15544v1`), building on `MissingCoeffsDistortion.lean` (which formalizes Lemma A,
Lemma B, and Eqs. (2.1)–(2.2)) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.starlikeMissingExtremalRot`,
  `Papers.arxiv_2408_15544.starlikeMissingExtremal`,
  `Papers.arxiv_2408_15544.logDerivNormalized_starlikeMissingExtremalRot`,
  `Papers.arxiv_2408_15544.isStarlikeMissing_starlikeMissingExtremalRot`,
  `Papers.arxiv_2408_15544.one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot`,
  `Papers.arxiv_2408_15544.one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot_neg_ofReal`:
  extremal family $f_{n,\varepsilon}(z) = z (1 - \varepsilon z^n)^{-2/n} \in \mathcal{S}_0^{(n)}$.
- `Papers.arxiv_2408_15544.IsConvexOfOrderAtRadius`,
  `Papers.arxiv_2408_15544.radiusOfConvexityOfOrder`,
  `Papers.arxiv_2408_15544.IsUniformlyConvexAtRadius`,
  `Papers.arxiv_2408_15544.isUniformlyConvexAtRadius_iff_ronning`,
  `Papers.arxiv_2408_15544.radiusOfUniformConvexity`,
  `Papers.arxiv_2408_15544.starlikeMissingConvexityRadius`,
  `Papers.arxiv_2408_15544.radiusOfConvexityOfOrder_starlikeMissing`,
  `Papers.arxiv_2408_15544.radiusOfUniformConvexity_starlikeMissing`: sharp radii of convexity of
  order $\beta \in [0, 1)$ and uniform convexity in $\mathcal{S}_0^{(n)}$.
- `Papers.arxiv_2408_15544.missingCoeffsPhi1`, `Papers.arxiv_2408_15544.missingCoeffsRadius`,
  `Papers.arxiv_2408_15544.missingCoeffsRadius_spec`,
  `Papers.arxiv_2408_15544.isConcaveAtRadius_of_isStarlikeMissing`,
  `Papers.arxiv_2408_15544.re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_eq`,
  `Papers.arxiv_2408_15544.re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_lt_zero`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_starlikeMissing`,
  `Papers.arxiv_2408_15544.re_concavityFun_starlikeMissingExtremal_neg_ofReal_pos_of_odd`:
  auxiliary function $\Phi_1$, unique root $R_{n,\mathrm{Co}(A)} \in (0, 1)$, interior concavity
  positivity, sharpness via $f_{n, (-1)^n}$, and odd-$n$ sign analysis for unrotated $f_0$.

## Source correspondence

- Section 2, Theorem A (lines 197–203): `radiusOfConvexityOfOrder_starlikeMissing`,
  `radiusOfUniformConvexity_starlikeMissing`.
- Section 2, Theorem 2.1 (lines 205–253): `missingCoeffsPhi1`, `missingCoeffsRadius`,
  `missingCoeffsRadius_spec`, `isConcaveAtRadius_of_isStarlikeMissing`,
  `re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_lt_zero`,
  `radiusOfConcavity_starlikeMissing`, and
  `re_concavityFun_starlikeMissingExtremal_neg_ofReal_pos_of_odd`.

## Formalization Notes

- In the proof of Theorem 2.1 in `arXiv:2408.15544v1`, line 243 writes $\Phi_1(0) = A - 1 > 0$
  for $\Phi_1(0) = (A - 1) / 2 > 0$, and lines 247–252 evaluate unrotated
  $f_0(z) = z / (1 - z^n)^{2/n}$ at $z = -r$: for even $n$ this gives
  $\mathrm{Re}\,T_{f_0}(-r) < 0$ directly, whereas for odd $n$ one has $(-r)^n = -r^n$ (so
  $\mathrm{Re}\,T_{f_0}(-r) > 0$ on $[0, R_{n,\mathrm{Co}(A)}]$) and sharpness at $z = -r$ is
  achieved by $f_{n, (-1)^n}(z) = z / (1 - (-1)^n z^n)^{2/n} \in \mathcal{S}_0^{(n)}$.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2408_15544

/-! ### Extremal family $f_{n, \varepsilon}(z) = z (1 - \varepsilon z^n)^{-2/n}$ -/

section ExtremalFamily

/-- The rotated extremal function $f_{n, \varepsilon}(z) = z (1 - \varepsilon z^n)^{-2/n}$ for the
missing-coefficient starlike class $\mathcal{S}_0^{(n)}$. -/
noncomputable def starlikeMissingExtremalRot (n : ℕ) (ε z : ℂ) : ℂ :=
  z * (1 - ε * z ^ n) ^ (-(2 / (n : ℂ)))

/-- Definitional unfolding of `starlikeMissingExtremalRot`. -/
theorem starlikeMissingExtremalRot_def (n : ℕ) (ε : ℂ) :
    starlikeMissingExtremalRot n ε = fun z ↦ z * (1 - ε * z ^ n) ^ (-(2 / (n : ℂ))) := by rfl

/-- Evaluation of `starlikeMissingExtremalRot n ε` at `z`. -/
@[simp, grind =]
theorem starlikeMissingExtremalRot_apply (n : ℕ) (ε z : ℂ) :
    starlikeMissingExtremalRot n ε z = z * (1 - ε * z ^ n) ^ (-(2 / (n : ℂ))) := by rfl

/-- Unrotated extremal function $f_0(z) = z (1 - z^n)^{-2/n}$ (`ε = 1`). -/
noncomputable def starlikeMissingExtremal (n : ℕ) (z : ℂ) : ℂ :=
  starlikeMissingExtremalRot n 1 z

/-- Definitional unfolding of `starlikeMissingExtremal`. -/
theorem starlikeMissingExtremal_def (n : ℕ) :
    starlikeMissingExtremal n = starlikeMissingExtremalRot n 1 := by rfl

/-- Evaluation of `starlikeMissingExtremal n` at `z`. -/
@[simp, grind =]
theorem starlikeMissingExtremal_apply (n : ℕ) (z : ℂ) :
    starlikeMissingExtremal n z = z * (1 - z ^ n) ^ (-(2 / (n : ℂ))) := by
  simp [starlikeMissingExtremal, starlikeMissingExtremalRot_apply]

private lemma one_sub_mul_pow_mem_slitPlane {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ‖ε‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - ε * z ^ n ∈ Complex.slitPlane := by
  have hlt : ‖ε * z ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) hε).trans_lt
      (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega))
  exact Complex.one_sub_mem_slitPlane_iff.mpr
    (Complex.ball_zero_one_subset_slitPlaneOne (mem_ball_zero_iff.mpr hlt))

/-- Logarithmic derivative formula for `starlikeMissingExtremalRot n ε` on `Metric.ball (0 : ℂ) 1`:
for $n \ge 1$ and $\|\varepsilon\| \le 1$, `Complex.logDerivNormalized` equals
`(1 + ε * z ^ n) / (1 - ε * z ^ n)`. -/
theorem logDerivNormalized_starlikeMissingExtremalRot {n : ℕ} (hn : 1 ≤ n) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1) :
    Complex.IsNormalizedAnalytic (starlikeMissingExtremalRot n ε) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (starlikeMissingExtremalRot n ε) 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.logDerivNormalized (starlikeMissingExtremalRot n ε) z =
          (1 + ε * z ^ n) / (1 - ε * z ^ n) := by
  let c : ℂ := 2 / (n : ℂ)
  let f : ℂ → ℂ := starlikeMissingExtremalRot n ε
  let g : ℂ → ℂ := fun z ↦ (1 - ε * z ^ n) ^ (-c)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ε * z ^ n ∈ Complex.slitPlane :=
    fun _ hz ↦ one_sub_mul_pow_mem_slitPlane hn hε hz
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ε * z ^ n ≠ 0 :=
    fun z hz ↦ Complex.slitPlane_ne_zero (hslit z hz)
  have hg_at : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (2 * ε * z ^ (n - 1) * (1 - ε * z ^ n) ^ (-c - 1)) z := fun z hz ↦ by
    have hpow : HasDerivAt (fun w : ℂ ↦ 1 - ε * w ^ n) (-(ε * ((n : ℂ) * z ^ (n - 1)))) z := by
      simpa using ((hasDerivAt_pow n z).const_mul ε).const_sub (1 : ℂ)
    refine (hpow.cpow_const (hslit z hz)).congr_deriv ?_
    dsimp [c]
    field_simp [hn_ne]
  have hf_at : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (g z + z * (2 * ε * z ^ (n - 1) *
      (1 - ε * z ^ n) ^ (-c - 1))) z := fun z hz ↦ by
    simpa [f, g, starlikeMissingExtremalRot_def, one_mul] using
      (hasDerivAt_id' z).fun_mul (hg_at z hz)
  have hfA : Complex.IsNormalizedAnalytic f := Complex.isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hf_at z hz).differentiableAt.differentiableWithinAt,
      by simp [f, starlikeMissingExtremalRot_apply], by
        rw [(hf_at 0 (mem_ball_self one_pos)).deriv]
        simp [g, zero_pow (by omega : n ≠ 0)]⟩
  have hd_eq : Set.EqOn (dslope f 0) g (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hfA.deriv_zero]
      simp [g, zero_pow (by omega : n ≠ 0)]
    · rw [hfA.dslope_eq_div hz0]
      dsimp [f, g, starlikeMissingExtremalRot]
      exact mul_div_cancel_left₀ _ hz0
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz h0 ↦
    hne z hz ((Complex.cpow_eq_zero_iff _ _).mp ((hd_eq hz).symm.trans h0)).1
  refine ⟨hfA, hd_ne, fun z hz ↦ ?_⟩
  have hg_ne : g z ≠ 0 := fun h0 ↦ hne z hz ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have hd_deriv : deriv (dslope f 0) z = 2 * ε * z ^ (n - 1) * (1 - ε * z ^ n) ^ (-c - 1) := by
    rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, (hg_at z hz).deriv]
  have hzn : z * z ^ (n - 1) = z ^ n := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
    simp [pow_succ']
  have hc_split : (1 - ε * z ^ n) ^ (-c - 1) = g z * (1 - ε * z ^ n)⁻¹ := by
    dsimp [g]
    rw [show -c - 1 = -c + (-1 : ℂ) by ring, Complex.cpow_add _ _ (hne z hz),
      Complex.cpow_neg_one]
  rw [Complex.logDerivNormalized_def, hd_deriv, hd_eq hz, hc_split]
  have h1 := hne z hz
  field_simp [hg_ne, h1]
  linear_combination 2 * ε * hzn

/-- For every $n \ge 1$ and $\|\varepsilon\| \le 1$, `starlikeMissingExtremalRot n ε` belongs to
$\mathcal{S}_0^{(n)}$ (`IsStarlikeMissing n`). -/
theorem isStarlikeMissing_starlikeMissingExtremalRot {n : ℕ} (hn : 1 ≤ n) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1) : IsStarlikeMissing n (starlikeMissingExtremalRot n ε) := by
  obtain ⟨hfA, hd_ne, hlog⟩ := logDerivNormalized_starlikeMissingExtremalRot hn hε
  rw [isStarlikeMissing_iff_logDerivNormalized_mem]
  refine ⟨hfA, hd_ne, isCaratheodoryMissing_iff.mpr ⟨hn, ?_, fun z hz ↦ ?_⟩⟩
  · refine (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mpr
      ⟨fun z ↦ 2 * ε / (1 - ε * z ^ n), ?_, fun z hz ↦ ?_⟩
    · exact (differentiableOn_const (2 * ε)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const ε).mul
          (differentiableOn_id.pow n)))
        fun w hw ↦ Complex.slitPlane_ne_zero (one_sub_mul_pow_mem_slitPlane hn hε hw)
    · have h1 := Complex.slitPlane_ne_zero (one_sub_mul_pow_mem_slitPlane hn hε hz)
      rw [hlog z hz]
      field_simp [h1]
      ring
  · rw [hlog z hz, ← Complex.cayleyCaratheodoryKernel_apply]
    have hlt : ‖ε * z ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) hε).trans_lt
        (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega))
    exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos
      (mem_ball_zero_iff.mpr hlt)

/-- For every $n \ge 1$, the unrotated extremal function `starlikeMissingExtremal n` belongs to
$\mathcal{S}_0^{(n)}$ (`IsStarlikeMissing n`). -/
theorem isStarlikeMissing_starlikeMissingExtremal {n : ℕ} (hn : 1 ≤ n) :
    IsStarlikeMissing n (starlikeMissingExtremal n) :=
  isStarlikeMissing_starlikeMissingExtremalRot hn (by simp)

/-- Closed-form pre-Schwarzian expression for `starlikeMissingExtremalRot n ε` on
`Metric.ball (0 : ℂ) 1`: for $n \ge 1$ and $\|\varepsilon\| \le 1$,
$1 + z f_{n,\varepsilon}''(z) / f_{n,\varepsilon}'(z) =
(1 + 2(n + 1) \varepsilon z^n + \varepsilon^2 z^{2n}) / (1 - \varepsilon^2 z^{2n})$. -/
theorem one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot {n : ℕ} (hn : 1 ≤ n) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv (starlikeMissingExtremalRot n ε)) z /
        deriv (starlikeMissingExtremalRot n ε) z =
      (1 + 2 * ((n : ℝ) + 1) * ε * z ^ n + ε ^ 2 * z ^ (2 * n)) /
        (1 - ε ^ 2 * z ^ (2 * n)) := by
  let f : ℂ → ℂ := starlikeMissingExtremalRot n ε
  obtain ⟨hfA, hd_ne, hlog⟩ := logDerivNormalized_starlikeMissingExtremalRot hn hε
  have hsf := isStarlikeMissing_starlikeMissingExtremalRot hn hε
  have hid := one_add_mul_deriv_deriv_div_eq_logDerivNormalized hfA hd_ne
    (fun _ hw ↦ hsf.deriv_ne_zero hw) hz
  have hlt : ‖ε * z ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) hε).trans_lt
      (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega))
  have h1sub : 1 - ε * z ^ n ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have h1add : 1 + ε * z ^ n ≠ 0 := by
    have hlt' : ‖-(ε * z ^ n)‖ < 1 := by simpa using hlt
    simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt').ne_zero
  have hp_at : HasDerivAt (Complex.logDerivNormalized f)
      (2 * ε * (n : ℂ) * z ^ (n - 1) / (1 - ε * z ^ n) ^ 2) z := by
    have hnum : HasDerivAt (fun w : ℂ ↦ 1 + ε * w ^ n) (ε * ((n : ℂ) * z ^ (n - 1))) z := by
      simpa using ((hasDerivAt_pow n z).const_mul ε).const_add (1 : ℂ)
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - ε * w ^ n) (-(ε * ((n : ℂ) * z ^ (n - 1)))) z := by
      simpa using ((hasDerivAt_pow n z).const_mul ε).const_sub (1 : ℂ)
    refine ((hnum.fun_div hden h1sub).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hlog w hw)).congr_deriv ?_
    field_simp [h1sub]
    ring
  have hzn : z * z ^ (n - 1) = z ^ n := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
    simp [pow_succ']
  have hz2n : z ^ (2 * n) = z ^ n * z ^ n := by rw [show 2 * n = n + n by omega, pow_add]
  change 1 + z * deriv (deriv f) z / deriv f z = _
  rw [hid, hp_at.deriv, hlog z hz, hz2n,
    show 1 - ε ^ 2 * (z ^ n * z ^ n) = (1 - ε * z ^ n) * (1 + ε * z ^ n) by ring]
  push_cast
  field_simp [h1sub, h1add]
  linear_combination 2 * ε * (n : ℂ) * hzn

/-- Evaluation of $1 + z f''(z) / f'(z)$ along the negative real ray $z = -r$ (`0 ≤ r < 1`) for
`starlikeMissingExtremalRot n (σ * (-1) ^ n)` with $\sigma \in \{\pm 1\}$. -/
theorem one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot_neg_ofReal {n : ℕ} (hn : 1 ≤ n)
    {σ r : ℝ} (hσ : σ ^ 2 = 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 + (-(r : ℂ)) *
        deriv (deriv (starlikeMissingExtremalRot n ((σ : ℂ) * (-1 : ℂ) ^ n))) (-(r : ℂ)) /
        deriv (starlikeMissingExtremalRot n ((σ : ℂ) * (-1 : ℂ) ^ n)) (-(r : ℂ)) =
      (((1 + 2 * ((n : ℝ) + 1) * σ * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ) := by
  let ε : ℂ := (σ : ℂ) * (-1 : ℂ) ^ n
  have hσ_abs : |σ| = 1 :=
    (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp (by rw [sq_abs, hσ, one_pow])
  have hε : ‖ε‖ ≤ 1 := by simp [ε, Complex.norm_real, Real.norm_eq_abs, hσ_abs]
  have hz : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hval := one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot hn hε hz
  have hε_pow : ε * (-(r : ℂ)) ^ n = ((σ * r ^ n : ℝ) : ℂ) := by
    dsimp [ε]
    have hpow_neg1 : (σ : ℂ) * (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (r : ℂ) ^ n) =
        (σ : ℂ) * (((-1 : ℂ) ^ 2) ^ n) * (r : ℂ) ^ n := by
      rw [← pow_mul, mul_comm 2 n, pow_mul]
      ring
    rw [show -(r : ℂ) = (-1 : ℂ) * (r : ℂ) by ring, mul_pow, hpow_neg1]
    norm_num [Complex.ofReal_mul, Complex.ofReal_pow]
  have hε2_pow : ε ^ 2 * (-(r : ℂ)) ^ (2 * n) = ((r ^ (2 * n) : ℝ) : ℂ) := by
    have heq : ε ^ 2 * (-(r : ℂ)) ^ (2 * n) = (ε * (-(r : ℂ)) ^ n) ^ 2 := by
      calc ε ^ 2 * (-(r : ℂ)) ^ (2 * n)
          = ε ^ 2 * ((-(r : ℂ)) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2]
        _ = (ε * (-(r : ℂ)) ^ n) ^ 2 := (mul_pow _ _ 2).symm
    rw [heq, hε_pow, ← Complex.ofReal_pow]
    congr 1
    calc (σ * r ^ n) ^ 2 = σ ^ 2 * (r ^ n) ^ 2 := by ring
      _ = r ^ (2 * n) := by rw [hσ, one_mul, ← pow_mul, mul_comm]
  rw [hval, mul_assoc (2 * (((n : ℝ) : ℂ) + 1)) ε, hε_pow, hε2_pow]
  push_cast
  ring

end ExtremalFamily

/-! ### Sharp radii of convexity of order $\beta$ and uniform convexity in $\mathcal{S}_0^{(n)}$ -/

section ConvexityAndUniformConvexity

/-- Guarded convexity of order $\beta$ on `Metric.ball (0 : ℂ) r`: nonvanishing derivative and
$\beta < \mathrm{Re}(1 + z f''(z) / f'(z))$ throughout $B(0, r)$. -/
def IsConvexOfOrderAtRadius (β : ℝ) (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧ β < (1 + z * deriv (deriv f) z / deriv f z).re

/-- Definitional unfolding of `IsConvexOfOrderAtRadius`. -/
theorem isConvexOfOrderAtRadius_def (β : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    IsConvexOfOrderAtRadius β f r ↔ ∀ z ∈ Metric.ball (0 : ℂ) r,
      deriv f z ≠ 0 ∧ β < (1 + z * deriv (deriv f) z / deriv f z).re := Iff.rfl

/-- Simp characterization of `IsConvexOfOrderAtRadius`. -/
@[simp, grind =]
theorem isConvexOfOrderAtRadius_iff {β : ℝ} {f : ℂ → ℂ} {r : ℝ} :
    IsConvexOfOrderAtRadius β f r ↔ ∀ z ∈ Metric.ball (0 : ℂ) r,
      deriv f z ≠ 0 ∧ β < (1 + z * deriv (deriv f) z / deriv f z).re := Iff.rfl

/-- For every `β < 1` and `r : ℝ`, the identity map satisfies `IsConvexOfOrderAtRadius β id r`. -/
theorem isConvexOfOrderAtRadius_id {β : ℝ} (hβ : β < 1) (r : ℝ) :
    IsConvexOfOrderAtRadius β id r := by
  intro z _
  have hd_id : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  rw [hd_id]
  simp [hβ]

/-- Supremal radius of convexity of order $\beta$ on $(0, 1]$ for a family `F : Set (ℂ → ℂ)`. -/
noncomputable def radiusOfConvexityOfOrder (β : ℝ) (F : Set (ℂ → ℂ)) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsConvexOfOrderAtRadius β f r}

/-- Definitional unfolding of `radiusOfConvexityOfOrder`. -/
theorem radiusOfConvexityOfOrder_def (β : ℝ) (F : Set (ℂ → ℂ)) :
    radiusOfConvexityOfOrder β F =
      sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsConvexOfOrderAtRadius β f r} := by rfl

/-- Guarded Goodman uniform convexity on `Metric.ball (0 : ℂ) r`: nonvanishing derivative and
two-point circular-arc positivity $0 < \mathrm{Re}(1 + (z - \zeta) f''(z) / f'(z))$ for all
$z, \zeta \in B(0, r)$. -/
def IsUniformlyConvexAtRadius (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧
    ∀ ζ ∈ Metric.ball (0 : ℂ) r, 0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re

/-- Definitional unfolding of `IsUniformlyConvexAtRadius`. -/
theorem isUniformlyConvexAtRadius_def (f : ℂ → ℂ) (r : ℝ) :
    IsUniformlyConvexAtRadius f r ↔ ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r, 0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re :=
  Iff.rfl

/-- Simp characterization of `IsUniformlyConvexAtRadius`. -/
@[simp, grind =]
theorem isUniformlyConvexAtRadius_iff {f : ℂ → ℂ} {r : ℝ} :
    IsUniformlyConvexAtRadius f r ↔ ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r, 0 < (1 + (z - ζ) * deriv (deriv f) z / deriv f z).re :=
  Iff.rfl

/-- For every `r : ℝ`, the identity map satisfies `IsUniformlyConvexAtRadius id r`. -/
theorem isUniformlyConvexAtRadius_id (r : ℝ) : IsUniformlyConvexAtRadius id r := by
  intro z _
  have hd_id : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  rw [hd_id]
  simp

/-- Rønning–Ma–Minda one-variable parabola characterization of `IsUniformlyConvexAtRadius`: for
`0 < r` and holomorphic `f` on `Metric.ball (0 : ℂ) r`, `IsUniformlyConvexAtRadius f r` holds if
and only if `deriv f z ≠ 0` and `‖z * f''(z) / f'(z)‖ < (1 + z * f''(z) / f'(z)).re` throughout
`Metric.ball (0 : ℂ) r`. -/
theorem isUniformlyConvexAtRadius_iff_ronning {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    IsUniformlyConvexAtRadius f r ↔
      ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧
        ‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re := by
  refine ⟨fun hgood z hz ↦ ⟨(hgood z hz).1, ?_⟩, fun hron z₀ hz₀ ↦ ⟨(hron z₀ hz₀).1, fun ζ hζ ↦ ?_⟩⟩
  · let u : ℂ := deriv (deriv f) z / deriv f z
    rw [mul_div_assoc]
    change ‖z * u‖ < (1 + z * u).re
    by_cases hu : u = 0
    · rw [hu]
      simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let t : ℝ := (r + ‖z‖) / 2
      have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
      have ht_pos : 0 < t := by
        dsimp [t]
        linarith [norm_nonneg z]
      have ht_lt : t < r := by
        dsimp [t]
        linarith
      let ζ : ℂ := ((t / ‖u‖ : ℝ) : ℂ) * starRingEnd ℂ u
      have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff]
        dsimp [ζ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht_pos.le hu_pos.le),
          RCLike.norm_conj, div_mul_cancel₀ _ hu_pos.ne']
        exact ht_lt
      have hpos := (hgood z hz).2 ζ hζ_mem
      rw [mul_div_assoc] at hpos
      change 0 < (1 + (z - ζ) * u).re at hpos
      have hζu_re : (ζ * u).re = t * ‖u‖ := by
        dsimp [ζ]
        rw [mul_assoc, Complex.re_ofReal_mul]
        have hconj_re : (starRingEnd ℂ u * u).re = ‖u‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.mul_re]
        rw [hconj_re]
        field_simp [hu_pos.ne']
      rw [show 1 + (z - ζ) * u = (1 + z * u) - ζ * u by ring, Complex.sub_re, hζu_re] at hpos
      have hzu_lt : ‖z * u‖ < t * ‖u‖ := by
        rw [norm_mul]
        have hzt : ‖z‖ < t := by
          dsimp [t]
          linarith
        exact mul_lt_mul_of_pos_right hzt hu_pos
      linarith
  · let ρ : ℝ := (r + max ‖z₀‖ ‖ζ‖) / 2
    have hmax_lt : max ‖z₀‖ ‖ζ‖ < r :=
      max_lt (mem_ball_zero_iff.mp hz₀) (mem_ball_zero_iff.mp hζ)
    have hρ_pos : 0 < ρ := by
      dsimp [ρ]
      linarith [norm_nonneg z₀, le_max_left ‖z₀‖ ‖ζ‖]
    have hρ_lt : ρ < r := by
      dsimp [ρ]
      linarith
    have hz₀_le : ‖z₀‖ ≤ ρ := by
      dsimp [ρ]
      linarith [le_max_left ‖z₀‖ ‖ζ‖]
    have hζ_lt : ‖ζ‖ < ρ := by
      dsimp [ρ]
      linarith [le_max_right ‖z₀‖ ‖ζ‖]
    let H : ℂ → ℂ := fun w ↦ 1 + (w - ζ) * deriv (deriv f) w / deriv f w
    let g : ℂ → ℂ := fun w ↦ Complex.exp (-H w)
    have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 r) := hf.deriv isOpen_ball
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 r) :=
      (differentiableOn_const 1).add
        (((differentiableOn_id.sub (differentiableOn_const ζ)).mul (hd1.deriv isOpen_ball)).div hd1
          fun w hw ↦ (hron w hw).1)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r) := hH_diff.neg.cexp
    have hsph_sub : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
      sphere_subset_closedBall.trans (closedBall_subset_ball hρ_lt)
    obtain ⟨w_m, hw_m_sph, hmax_sph⟩ :=
      (isCompact_sphere (0 : ℂ) ρ).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr hρ_pos.le)
        (hg_diff.continuousOn.mono hsph_sub).norm
    have hcl_sub : closure (Metric.ball (0 : ℂ) ρ) ⊆ Metric.ball 0 r := by
      rw [closure_ball (0 : ℂ) hρ_pos.ne']
      exact closedBall_subset_ball hρ_lt
    have hdiffcl : DiffContOnCl ℂ g (Metric.ball 0 ρ) :=
      ⟨hg_diff.mono (ball_subset_ball hρ_lt.le), hg_diff.continuousOn.mono hcl_sub⟩
    have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) ρ) := by
      rw [closure_ball (0 : ℂ) hρ_pos.ne']
      exact mem_closedBall_zero_iff.mpr hz₀_le
    have hg_z₀_le : ‖g z₀‖ ≤ ‖g w_m‖ :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffcl
        (fun w hw ↦ hmax_sph (frontier_ball_subset_sphere hw)) hz₀_cl
    have hwm_pos : 0 < (H w_m).re := by
      have hwm_norm : ‖w_m‖ = ρ := mem_sphere_zero_iff_norm.mp hw_m_sph
      have hwm_ron := (hron w_m (hsph_sub hw_m_sph)).2
      let u : ℂ := deriv (deriv f) w_m / deriv f w_m
      rw [mul_div_assoc] at hwm_ron
      change ‖w_m * u‖ < (1 + w_m * u).re at hwm_ron
      have hζu : (ζ * u).re ≤ ‖w_m * u‖ := by
        calc (ζ * u).re ≤ ‖ζ * u‖ := Complex.re_le_norm _
          _ = ‖ζ‖ * ‖u‖ := norm_mul _ _
          _ ≤ ρ * ‖u‖ := mul_le_mul_of_nonneg_right hζ_lt.le (norm_nonneg u)
          _ = ‖w_m * u‖ := by rw [norm_mul, hwm_norm]
      have hH_eq : H w_m = (1 + w_m * u) - ζ * u := by
        dsimp [H, u]
        rw [mul_div_assoc]
        ring
      rw [hH_eq, Complex.sub_re]
      linarith
    have hgm_lt : ‖g w_m‖ < 1 := by
      dsimp [g]
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
      linarith
    have hgz₀_lt : ‖g z₀‖ < 1 := hg_z₀_le.trans_lt hgm_lt
    dsimp [g] at hgz₀_lt
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff] at hgz₀_lt
    exact neg_lt_zero.mp hgz₀_lt

/-- Supremal radius of uniform convexity on $(0, 1]$ for a family `F : Set (ℂ → ℂ)`. -/
noncomputable def radiusOfUniformConvexity (F : Set (ℂ → ℂ)) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsUniformlyConvexAtRadius f r}

/-- Definitional unfolding of `radiusOfUniformConvexity`. -/
theorem radiusOfUniformConvexity_def (F : Set (ℂ → ℂ)) :
    radiusOfUniformConvexity F =
      sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsUniformlyConvexAtRadius f r} := by rfl

/-- The sharp radius of convexity of order $\beta$ in $\mathcal{S}_0^{(n)}$:
$$R_n(\beta) = \left(\frac{1 + n - \sqrt{n^2 + 2n + \beta^2}}{1 + \beta}\right)^{1/n}.$$ -/
noncomputable def starlikeMissingConvexityRadius (n : ℕ) (β : ℝ) : ℝ :=
  (((1 + (n : ℝ)) - Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2)) / (1 + β)) ^ (1 / (n : ℝ))

/-- Definitional unfolding of `starlikeMissingConvexityRadius`. -/
theorem starlikeMissingConvexityRadius_def (n : ℕ) (β : ℝ) :
    starlikeMissingConvexityRadius n β =
      (((1 + (n : ℝ)) - Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2)) / (1 + β)) ^
        (1 / (n : ℝ)) := by rfl

private lemma convexity_base_root_props {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    let ρ₀ := ((1 + (n : ℝ)) - Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2)) / (1 + β)
    ρ₀ ∈ Set.Ioo 0 1 ∧
      (1 + β) * ρ₀ ^ 2 - 2 * ((n : ℝ) + 1) * ρ₀ + (1 - β) = 0 ∧
      (∀ ρ ∈ Set.Ico 0 ρ₀, 0 < (1 + β) * ρ ^ 2 - 2 * ((n : ℝ) + 1) * ρ + (1 - β)) ∧
      ∀ ρ ∈ Set.Ioo ρ₀ 1, (1 + β) * ρ ^ 2 - 2 * ((n : ℝ) + 1) * ρ + (1 - β) < 0 := by
  intro ρ₀
  let S : ℝ := Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2)
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS_sq : S ^ 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2 := Real.sq_sqrt (by positivity)
  have h1β_pos : 0 < 1 + β := by linarith
  have hS_lt : S < 1 + (n : ℝ) := by
    have hsq : S ^ 2 < (1 + (n : ℝ)) ^ 2 := by
      rw [hS_sq]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2)]
  have hn_lt_S : (n : ℝ) < S := by
    have hsq : (n : ℝ) ^ 2 < S ^ 2 := by
      rw [hS_sq]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((n : ℝ) ^ 2 + 2 * (n : ℝ) + β ^ 2)]
  have hρ₀_eq : ρ₀ = ((1 + (n : ℝ)) - S) / (1 + β) := rfl
  have hρ₀_pos : 0 < ρ₀ := div_pos (sub_pos.mpr hS_lt) h1β_pos
  have hρ₀_lt_one : ρ₀ < 1 := (div_lt_one h1β_pos).mpr (by linarith)
  let ρ₁ : ℝ := ((1 + (n : ℝ)) + S) / (1 + β)
  have hρ₁_gt_one : 1 < ρ₁ := (one_lt_div h1β_pos).mpr (by linarith)
  have hsum_roots : (1 + β) * (ρ₀ + ρ₁) = 2 * ((n : ℝ) + 1) := by
    rw [hρ₀_eq]
    dsimp [ρ₁]
    field_simp [h1β_pos.ne']
    ring
  have hprod_roots : (1 + β) * (ρ₀ * ρ₁) = 1 - β := by
    rw [hρ₀_eq]
    dsimp [ρ₁]
    rw [div_mul_div_comm, show ((1 + (n : ℝ)) - S) * ((1 + (n : ℝ)) + S) =
      (1 + (n : ℝ)) ^ 2 - S ^ 2 by ring, hS_sq]
    field_simp [h1β_pos.ne']
    ring
  have hfac : ∀ ρ : ℝ, (1 + β) * ρ ^ 2 - 2 * ((n : ℝ) + 1) * ρ + (1 - β) =
      (1 + β) * (ρ - ρ₀) * (ρ - ρ₁) := fun ρ ↦ by
    rw [← hsum_roots, ← hprod_roots]
    ring
  refine ⟨⟨hρ₀_pos, hρ₀_lt_one⟩, ?_, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rw [hfac ρ₀]
    ring
  · rw [hfac ρ]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1β_pos (sub_neg.mpr hρ.2))
      (sub_neg.mpr (hρ.2.trans (hρ₀_lt_one.trans hρ₁_gt_one)))
  · rw [hfac ρ]
    exact mul_neg_of_pos_of_neg (mul_pos h1β_pos (sub_pos.mpr hρ.1))
      (sub_neg.mpr (hρ.2.trans hρ₁_gt_one))

/-- For $n \ge 1$ and $0 \le \beta < 1$, `starlikeMissingConvexityRadius n β` lies in $(0, 1)$. -/
theorem starlikeMissingConvexityRadius_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : starlikeMissingConvexityRadius n β ∈ Set.Ioo 0 1 := by
  obtain ⟨hρ₀, -, -, -⟩ := convexity_base_root_props hn hβ0 hβ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [starlikeMissingConvexityRadius_def]
  exact ⟨Real.rpow_pos_of_pos hρ₀.1 _, Real.rpow_lt_one hρ₀.1.le hρ₀.2 (one_div_pos.mpr hn_pos)⟩

private lemma pow_lt_iff_lt_rpow_inv {n : ℕ} (hn : 1 ≤ n) {r ρ₀ : ℝ} (hr0 : 0 ≤ r)
    (hρ₀ : 0 < ρ₀) :
    (r ^ n < ρ₀ ↔ r < ρ₀ ^ (1 / (n : ℝ))) ∧ (ρ₀ < r ^ n ↔ ρ₀ ^ (1 / (n : ℝ)) < r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1n_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hr_eq : (r ^ n) ^ (1 / (n : ℝ)) = r := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  refine ⟨⟨fun h ↦ hr_eq ▸ Real.rpow_lt_rpow (pow_nonneg hr0 n) h h1n_pos, fun h ↦ ?_⟩,
    ⟨fun h ↦ hr_eq ▸ Real.rpow_lt_rpow hρ₀.le h h1n_pos, fun h ↦ ?_⟩⟩
  · have h1 := Real.rpow_lt_rpow hr0 h hn_pos
    rwa [Real.rpow_natCast, ← Real.rpow_mul hρ₀.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one] at h1
  · have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hρ₀ (1 / (n : ℝ))).le h hn_pos
    rwa [Real.rpow_natCast r n, ← Real.rpow_mul hρ₀.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one] at h1

/-- Every $f \in \mathcal{S}_0^{(n)}$ (`1 ≤ n`, `0 ≤ β < 1`) satisfies `IsConvexOfOrderAtRadius`
of order `β` on `Metric.ball 0 (starlikeMissingConvexityRadius n β)`. -/
theorem isConvexOfOrderAtRadius_of_isStarlikeMissing {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {f : ℂ → ℂ} (hf : IsStarlikeMissing n f) :
    IsConvexOfOrderAtRadius β f (starlikeMissingConvexityRadius n β) := by
  let R : ℝ := starlikeMissingConvexityRadius n β
  have hR : R ∈ Set.Ioo 0 1 := starlikeMissingConvexityRadius_mem_Ioo hn hβ0 hβ1
  obtain ⟨hρ₀, _, hquad_pos, _⟩ := convexity_base_root_props hn hβ0 hβ1
  intro z hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR.2.le hz
  refine ⟨hf.deriv_ne_zero hz1, ?_⟩
  have hz_lt_R : ‖z‖ < R := mem_ball_zero_iff.mp hz
  have hrn_lt := (pow_lt_iff_lt_rpow_inv hn (norm_nonneg z) hρ₀.1).1.mpr hz_lt_R
  have hr2n_pos : 0 < 1 - ‖z‖ ^ (2 * n) :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) (hz_lt_R.trans hR.2) (by omega))
  have hq := hquad_pos (‖z‖ ^ n) ⟨pow_nonneg (norm_nonneg z) n, hrn_lt⟩
  have h2n : ‖z‖ ^ (2 * n) = (‖z‖ ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  have hgt : β < (1 - 2 * ((n : ℝ) + 1) * ‖z‖ ^ n + ‖z‖ ^ (2 * n)) / (1 - ‖z‖ ^ (2 * n)) := by
    rw [lt_div_iff₀ hr2n_pos, h2n]
    linarith
  exact hgt.trans_le
    (re_one_add_mul_deriv_deriv_div_ge_of_isStarlikeMissing hf (hz_lt_R.trans hR.2) rfl)

/-- **Sharp radius of convexity of order $\beta$ in $\mathcal{S}_0^{(n)}$** (Section 2, Theorem A,
`main.tex:L197-L203`). For $n \ge 1$ and $0 \le \beta < 1$, the supremal radius of convexity of
order $\beta$ over $\mathcal{S}_0^{(n)}$ equals `starlikeMissingConvexityRadius n β`. -/
theorem radiusOfConvexityOfOrder_starlikeMissing {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    radiusOfConvexityOfOrder β {f | IsStarlikeMissing n f} =
      starlikeMissingConvexityRadius n β := by
  let R : ℝ := starlikeMissingConvexityRadius n β
  have hR : R ∈ Set.Ioo 0 1 := starlikeMissingConvexityRadius_mem_Ioo hn hβ0 hβ1
  obtain ⟨hρ₀, _, _, hquad_neg⟩ := convexity_base_root_props hn hβ0 hβ1
  have hadm : ∀ f : ℂ → ℂ, IsStarlikeMissing n f → IsConvexOfOrderAtRadius β f R :=
    fun _ hf ↦ isConvexOfOrderAtRadius_of_isStarlikeMissing hn hβ0 hβ1 hf
  have hnot : ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ {f | IsStarlikeMissing n f},
      IsConvexOfOrderAtRadius β f r := by
    intro r hr hall
    let s : ℝ := (R + r) / 2
    have hs_Ioo : s ∈ Set.Ioo R 1 := by
      refine ⟨?_, ?_⟩
      · dsimp [s]
        linarith [hr.1]
      · dsimp [s]
        linarith [hr.1, hr.2]
    have hs_lt_r : s < r := by
      dsimp [s]
      linarith [hr.1]
    have hs_pos : 0 < s := hR.1.trans hs_Ioo.1
    let f₀ : ℂ → ℂ := starlikeMissingExtremalRot n (((-1 : ℝ) : ℂ) * (-1 : ℂ) ^ n)
    have hf₀ : IsStarlikeMissing n f₀ :=
      isStarlikeMissing_starlikeMissingExtremalRot hn (by simp)
    have hz_ball_r : -(s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact hs_lt_r
    have hval := one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot_neg_ofReal hn
      (σ := -1) (by norm_num) hs_pos.le hs_Ioo.2
    have hsn_gt := (pow_lt_iff_lt_rpow_inv hn hs_pos.le hρ₀.1).2.mpr hs_Ioo.1
    have hq := hquad_neg (s ^ n) ⟨hsn_gt, pow_lt_one₀ hs_pos.le hs_Ioo.2 (by omega)⟩
    have hs2n_pos : 0 < 1 - s ^ (2 * n) :=
      sub_pos.mpr (pow_lt_one₀ hs_pos.le hs_Ioo.2 (by omega))
    have h2n : s ^ (2 * n) = (s ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    have hlt_β : (1 + 2 * ((n : ℝ) + 1) * (-1) * s ^ n + s ^ (2 * n)) / (1 - s ^ (2 * n)) < β := by
      rw [div_lt_iff₀ hs2n_pos, h2n]
      linarith
    have hcontra := (hall f₀ hf₀ (-(s : ℂ)) hz_ball_r).2
    dsimp [f₀] at hcontra
    have hre := congrArg Complex.re hval
    rw [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  rw [radiusOfConvexityOfOrder_def]
  refine le_antisymm (Real.sSup_le (fun r hr ↦ ?_) hR.1.le)
    (le_csSup ⟨1, fun _ hr ↦ hr.1.2⟩ ⟨⟨hR.1, hR.2.le⟩, fun f hf ↦ hadm f hf⟩)
  by_contra hlt
  push Not at hlt
  exact hnot r ⟨hlt, hr.1.2⟩ hr.2

/-- Every $f \in \mathcal{S}_0^{(n)}$ (`1 ≤ n`) satisfies `IsUniformlyConvexAtRadius` on
`Metric.ball 0 (starlikeMissingConvexityRadius n (1 / 2))`. -/
theorem isUniformlyConvexAtRadius_of_isStarlikeMissing {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsStarlikeMissing n f) :
    IsUniformlyConvexAtRadius f (starlikeMissingConvexityRadius n (1 / 2)) := by
  let R : ℝ := starlikeMissingConvexityRadius n (1 / 2)
  have hR : R ∈ Set.Ioo 0 1 :=
    starlikeMissingConvexityRadius_mem_Ioo hn (by norm_num) (by norm_num)
  obtain ⟨hρ₀, hquad_zero, hquad_pos, _⟩ :=
    convexity_base_root_props hn (β := 1 / 2) (by norm_num) (by norm_num)
  let ρ₀ : ℝ :=
    ((1 + (n : ℝ)) - Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) + (1 / 2) ^ 2)) / (1 + 1 / 2)
  change (1 + 1 / 2) * ρ₀ ^ 2 - 2 * ((n : ℝ) + 1) * ρ₀ + (1 - 1 / 2) = 0 at hquad_zero
  have hρ₀_lt_third : ρ₀ < 1 / 3 := by
    by_contra hge
    push Not at hge
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hquad_zero
      linarith
    · linarith [hquad_pos (1 / 3) ⟨by norm_num, hlt⟩]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) :=
    (isStarlikeMissing_iff_logDerivNormalized_mem.mp hf).1.differentiableOn.mono
      (Metric.ball_subset_ball hR.2.le)
  rw [isUniformlyConvexAtRadius_iff_ronning hR.1 hf_diff]
  intro z hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR.2.le hz
  refine ⟨hf.deriv_ne_zero hz1, ?_⟩
  have hz_lt_R : ‖z‖ < R := mem_ball_zero_iff.mp hz
  let ρ : ℝ := ‖z‖ ^ n
  have hρ_nonneg : 0 ≤ ρ := pow_nonneg (norm_nonneg z) n
  have hρ_lt_ρ₀ : ρ < ρ₀ := (pow_lt_iff_lt_rpow_inv hn (norm_nonneg z) hρ₀.1).1.mpr hz_lt_R
  have hρ_lt_third : ρ < 1 / 3 := hρ_lt_ρ₀.trans hρ₀_lt_third
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  let c : ℝ := 2 * ρ ^ 2 / (1 - ρ ^ 2)
  let d : ℝ := 2 * ((n : ℝ) + 1) * ρ / (1 - ρ ^ 2)
  have hq_ρ := hquad_pos ρ ⟨hρ_nonneg, hρ_lt_ρ₀⟩
  have hcd_gt : -1 / 2 < c - d := by
    dsimp [c, d]
    rw [← sub_div, lt_div_iff₀ h1ρ2_pos]
    linarith
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_lt_one : d < 1 := by
    dsimp [d]
    rw [div_lt_one h1ρ2_pos]
    have hle_ρ₀ : 2 * ((n : ℝ) + 1) * ρ ≤ 2 * ((n : ℝ) + 1) * ρ₀ :=
      mul_le_mul_of_nonneg_left hρ_lt_ρ₀.le (by linarith)
    nlinarith [hquad_zero, hρ₀.1]
  let w : ℂ := z * deriv (deriv f) z / deriv f z
  have h2n : ‖z‖ ^ (2 * n) = ρ ^ 2 := by
    dsimp [ρ]
    rw [← pow_mul, mul_comm]
  have hdisc : ‖w - (c : ℂ)‖ ≤ d := by
    simpa [w, c, d, h2n] using
      norm_mul_deriv_deriv_div_sub_le_of_isStarlikeMissing hf (hz_lt_R.trans hR.2) rfl
  have hd_nonneg : 0 ≤ d := div_nonneg (mul_nonneg (by linarith) hρ_nonneg) h1ρ2_pos.le
  have hns_le : (w.re - c) ^ 2 + w.im ^ 2 ≤ d ^ 2 := by
    have h1 : ‖w - (c : ℂ)‖ ^ 2 ≤ d ^ 2 := (sq_le_sq₀ (norm_nonneg _) hd_nonneg).mpr hdisc
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h1
    nlinarith
  have hu_ge : c - d ≤ w.re := by
    have h2 := abs_le_of_sq_le_sq' (show (w.re - c) ^ 2 ≤ d ^ 2 by nlinarith [sq_nonneg w.im])
      hd_nonneg
    linarith
  have h1u_pos : 0 < 1 + w.re := by linarith
  have hsq_lt : ‖w‖ ^ 2 < (1 + w.re) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hfac_u : 2 * w.re + 1 + (w.re - c) ^ 2 - d ^ 2 =
        (2 * (c - d) + 1) + (w.re - (c - d)) * ((w.re - c) - d + 2) := by ring
    have hpos_term : 0 ≤ (w.re - (c - d)) * ((w.re - c) - d + 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  change ‖w‖ < (1 + w).re
  rw [Complex.add_re, Complex.one_re]
  exact lt_of_pow_lt_pow_left₀ 2 h1u_pos.le hsq_lt

/-- **Sharp radius of uniform convexity in $\mathcal{S}_0^{(n)}$** (Section 2, Theorem A,
`main.tex:L197-L203`). For every $n \ge 1$, the supremal radius of uniform convexity over
$\mathcal{S}_0^{(n)}$ equals `starlikeMissingConvexityRadius n (1 / 2)`. -/
theorem radiusOfUniformConvexity_starlikeMissing {n : ℕ} (hn : 1 ≤ n) :
    radiusOfUniformConvexity {f | IsStarlikeMissing n f} =
      starlikeMissingConvexityRadius n (1 / 2) := by
  let R : ℝ := starlikeMissingConvexityRadius n (1 / 2)
  have hR : R ∈ Set.Ioo 0 1 :=
    starlikeMissingConvexityRadius_mem_Ioo hn (by norm_num) (by norm_num)
  have hadm : ∀ f : ℂ → ℂ, IsStarlikeMissing n f → IsUniformlyConvexAtRadius f R :=
    fun _ hf ↦ isUniformlyConvexAtRadius_of_isStarlikeMissing hn hf
  have hle_conv : radiusOfUniformConvexity {f | IsStarlikeMissing n f} ≤
      radiusOfConvexityOfOrder (1 / 2) {f | IsStarlikeMissing n f} := by
    let S₁ := {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ {f | IsStarlikeMissing n f},
      IsUniformlyConvexAtRadius f r}
    have hne : S₁.Nonempty := ⟨R, ⟨hR.1, hR.2.le⟩, fun f hf ↦ hadm f hf⟩
    refine csSup_le_csSup ⟨1, fun _ hr ↦ hr.1.2⟩ hne fun r hr ↦ ⟨hr.1, fun f hf z hz ↦ ?_⟩
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 r) :=
      (isStarlikeMissing_iff_logDerivNormalized_mem.mp hf).1.differentiableOn.mono
        (Metric.ball_subset_ball hr.1.2)
    obtain ⟨hdf, hpar⟩ :=
      (isUniformlyConvexAtRadius_iff_ronning hr.1.1 hf_diff).mp (hr.2 f hf) z hz
    refine ⟨hdf, ?_⟩
    let w : ℂ := z * deriv (deriv f) z / deriv f z
    change ‖w‖ < (1 + w).re at hpar
    have hneg_re : -w.re ≤ ‖w‖ := by simpa using Complex.re_le_norm (-w)
    rw [Complex.add_re, Complex.one_re] at hpar ⊢
    linarith
  rw [radiusOfConvexityOfOrder_starlikeMissing hn (by norm_num) (by norm_num)] at hle_conv
  exact le_antisymm hle_conv
    (le_csSup ⟨1, fun _ hr ↦ hr.1.2⟩ ⟨⟨hR.1, hR.2.le⟩, fun f hf ↦ hadm f hf⟩)

end ConvexityAndUniformConvexity

/-! ### Auxiliary function $\Phi_1$, unique root $R_{n,\mathrm{Co}(A)}$, and concavity bounds -/

section MissingCoeffsConcavity

/-- The radial auxiliary function
$$\Phi_1(r) = \frac{A + 1}{2}\frac{1 - r}{1 + r} - \frac{1 + 2(n + 1) r^n + r^{2n}}{1 - r^{2n}}$$
determining the sharp radius of concavity of $\mathcal{S}_0^{(n)}$ (Theorem 2.1,
`main.tex:L205-L211`). -/
noncomputable def missingCoeffsPhi1 (A : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ((A + 1) / 2) * ((1 - r) / (1 + r)) -
    (1 + 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n))

/-- Definitional unfolding of `missingCoeffsPhi1`. -/
theorem missingCoeffsPhi1_def (A : ℝ) (n : ℕ) :
    missingCoeffsPhi1 A n = fun r ↦
      ((A + 1) / 2) * ((1 - r) / (1 + r)) -
        (1 + 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) := by rfl

/-- Pointwise evaluation of `missingCoeffsPhi1`. -/
@[simp, grind =]
theorem missingCoeffsPhi1_apply (A : ℝ) (n : ℕ) (r : ℝ) :
    missingCoeffsPhi1 A n r =
      ((A + 1) / 2) * ((1 - r) / (1 + r)) -
        (1 + 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) := by rfl

/-- For $n \ge 1$, `missingCoeffsPhi1 A n 0 = (A - 1) / 2`. -/
theorem missingCoeffsPhi1_zero (A : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    missingCoeffsPhi1 A n 0 = (A - 1) / 2 := by
  rw [missingCoeffsPhi1_apply, zero_pow (by omega : n ≠ 0), zero_pow (by omega : 2 * n ≠ 0)]
  ring

/-- Continuity of `missingCoeffsPhi1 A n` on `Set.Ico 0 1` for $n \ge 1$. -/
theorem continuousOn_missingCoeffsPhi1 (A : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (missingCoeffsPhi1 A n) (Set.Ico 0 1) := by
  have hden1 : ∀ r ∈ Set.Ico (0 : ℝ) 1, 1 + r ≠ 0 := fun r hr ↦ by linarith [hr.1]
  refine (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.add continuousOn_id) hden1)).sub
    ((((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow n))).add
      (continuousOn_id.pow (2 * n))).div
      (continuousOn_const.sub (continuousOn_id.pow (2 * n))) fun r hr ↦ ?_))
  dsimp
  exact (sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by omega))).ne'

/-- Strict antitonicity of `missingCoeffsPhi1 A n` on `Set.Ico 0 1` for `-1 < A` and `1 ≤ n`. -/
theorem strictAntiOn_missingCoeffsPhi1 {A : ℝ} (hA : -1 < A) {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (missingCoeffsPhi1 A n) (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1r₁_pos : 0 < 1 + r₁ := by linarith [hr₁.1]
  have h1r₂_pos : 0 < 1 + r₂ := by linarith [hr₂.1]
  have hmoeb_lt : (1 - r₂) / (1 + r₂) < (1 - r₁) / (1 + r₁) := by
    rw [div_lt_div_iff₀ h1r₂_pos h1r₁_pos]
    linarith
  have hterm1 : ((A + 1) / 2) * ((1 - r₂) / (1 + r₂)) <
      ((A + 1) / 2) * ((1 - r₁) / (1 + r₁)) :=
    mul_lt_mul_of_pos_left hmoeb_lt (by linarith)
  have hden₁_pos : 0 < 1 - r₁ ^ (2 * n) := sub_pos.mpr (pow_lt_one₀ hr₁.1 hr₁.2 (by omega))
  have hden₂_pos : 0 < 1 - r₂ ^ (2 * n) := sub_pos.mpr (pow_lt_one₀ hr₂.1 hr₂.2 (by omega))
  have hrn_lt : r₁ ^ n < r₂ ^ n := pow_lt_pow_left₀ hlt hr₁.1 (by omega)
  have hr2n_lt : r₁ ^ (2 * n) < r₂ ^ (2 * n) := pow_lt_pow_left₀ hlt hr₁.1 (by omega)
  have hrew : ∀ r : ℝ, 1 - r ^ (2 * n) ≠ 0 →
      (1 + 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) =
        -1 + (2 + 2 * ((n : ℝ) + 1) * r ^ n) / (1 - r ^ (2 * n)) := fun r hne ↦ by
    field_simp [hne]
    ring
  have hc_pos : 0 < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterm2 : (1 + 2 * ((n : ℝ) + 1) * r₁ ^ n + r₁ ^ (2 * n)) / (1 - r₁ ^ (2 * n)) <
      (1 + 2 * ((n : ℝ) + 1) * r₂ ^ n + r₂ ^ (2 * n)) / (1 - r₂ ^ (2 * n)) := by
    rw [hrew r₁ hden₁_pos.ne', hrew r₂ hden₂_pos.ne', add_lt_add_iff_left]
    have hnum_lt : 2 + 2 * ((n : ℝ) + 1) * r₁ ^ n < 2 + 2 * ((n : ℝ) + 1) * r₂ ^ n := by
      linarith [mul_lt_mul_of_pos_left hrn_lt hc_pos]
    have hnum₁_pos : 0 < 2 + 2 * ((n : ℝ) + 1) * r₁ ^ n :=
      add_pos_of_pos_of_nonneg two_pos (mul_nonneg hc_pos.le (pow_nonneg hr₁.1 n))
    exact div_lt_div₀ hnum_lt (by linarith) (hnum₁_pos.trans hnum_lt).le hden₂_pos
  rw [missingCoeffsPhi1_apply, missingCoeffsPhi1_apply]
  linarith

/-- At the explicit interior point `(A - 1) / (A + 3) ∈ (0, 1)` (`1 < A`, `1 ≤ n`),
`missingCoeffsPhi1 A n ((A - 1) / (A + 3)) < 0`. -/
theorem missingCoeffsPhi1_div_lt_zero {A : ℝ} (hA : 1 < A) {n : ℕ} (hn : 1 ≤ n) :
    missingCoeffsPhi1 A n ((A - 1) / (A + 3)) < 0 := by
  let c : ℝ := (A - 1) / (A + 3)
  have hA3 : 0 < A + 3 := by linarith
  have hc0 : 0 < c := div_pos (sub_pos.mpr hA) hA3
  have hc1 : c < 1 := (div_lt_one hA3).mpr (by linarith)
  have h1c : 1 + c ≠ 0 := by linarith
  have hfirst : ((A + 1) / 2) * ((1 - c) / (1 + c)) = 1 := by
    dsimp [c]
    field_simp [hA3.ne', h1c]
    ring
  have hc2n_pos : 0 < c ^ (2 * n) := pow_pos hc0 (2 * n)
  have hc2n_lt : c ^ (2 * n) < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
  have hc_pos : 0 < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsecond : 1 < (1 + 2 * ((n : ℝ) + 1) * c ^ n + c ^ (2 * n)) / (1 - c ^ (2 * n)) := by
    rw [one_lt_div (sub_pos.mpr hc2n_lt)]
    have := mul_pos hc_pos (pow_pos hc0 n)
    linarith
  change missingCoeffsPhi1 A n c < 0
  rw [missingCoeffsPhi1_apply, hfirst]
  linarith

/-- The root $R_{n,\mathrm{Co}(A)} = \inf \{r \in (0, 1) \mid \Phi_1(r) = 0\}$ determining the
sharp radius of concavity of $\mathcal{S}_0^{(n)}$ (Theorem 2.1, `main.tex:L205-L211`). -/
noncomputable def missingCoeffsRadius (A : ℝ) (n : ℕ) : ℝ :=
  sInf {r ∈ Set.Ioo 0 1 | missingCoeffsPhi1 A n r = 0}

/-- Definitional unfolding of `missingCoeffsRadius`. -/
theorem missingCoeffsRadius_def (A : ℝ) (n : ℕ) :
    missingCoeffsRadius A n = sInf {r ∈ Set.Ioo 0 1 | missingCoeffsPhi1 A n r = 0} := by rfl

/-- Existence, uniqueness, least-root property, and strict sign-splitting of
`missingCoeffsRadius A n` on `(0, 1)` for all `1 < A` and `1 ≤ n`. -/
theorem missingCoeffsRadius_spec {A : ℝ} (hA : 1 < A) {n : ℕ} (hn : 1 ≤ n) :
    missingCoeffsRadius A n ∈ Set.Ioo 0 1 ∧
      IsLeast {r ∈ Set.Ioo 0 1 | missingCoeffsPhi1 A n r = 0} (missingCoeffsRadius A n) ∧
      (∀ r ∈ Set.Ioo 0 1, missingCoeffsPhi1 A n r = 0 ↔ r = missingCoeffsRadius A n) ∧
      (∀ r ∈ Set.Ico 0 (missingCoeffsRadius A n), 0 < missingCoeffsPhi1 A n r) ∧
      ∀ r ∈ Set.Ioo (missingCoeffsRadius A n) 1, missingCoeffsPhi1 A n r < 0 := by
  let c : ℝ := (A - 1) / (A + 3)
  have hc_Ioo : c ∈ Set.Ioo 0 1 :=
    ⟨div_pos (sub_pos.mpr hA) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hcont := continuousOn_missingCoeffsPhi1 A hn
  have hanti := strictAntiOn_missingCoeffsPhi1 (by linarith : -1 < A) hn
  have h0_pos : 0 < missingCoeffsPhi1 A n 0 := by
    rw [missingCoeffsPhi1_zero A hn]
    linarith
  have hc_neg : missingCoeffsPhi1 A n c ≤ 0 := (missingCoeffsPhi1_div_lt_zero hA hn).le
  have hcc : ContinuousOn (missingCoeffsPhi1 A n) (Set.Icc 0 c) :=
    hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc_Ioo.2⟩
  obtain ⟨r₀, hr₀_Icc, hΦr₀⟩ := intermediate_value_Icc' hc_Ioo.1.le hcc ⟨hc_neg, h0_pos.le⟩
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_Icc.1 fun h ↦ h0_pos.ne' (h ▸ hΦr₀)
  have hr₀_Ioo : r₀ ∈ Set.Ioo 0 1 := ⟨hr₀_pos, hr₀_Icc.2.trans_lt hc_Ioo.2⟩
  have hpos : ∀ r ∈ Set.Ico 0 r₀, 0 < missingCoeffsPhi1 A n r := fun r hr ↦ by
    have hlt := hanti ⟨hr.1, hr.2.trans hr₀_Ioo.2⟩ ⟨hr₀_pos.le, hr₀_Ioo.2⟩ hr.2
    rwa [hΦr₀] at hlt
  have hneg : ∀ r ∈ Set.Ioo r₀ 1, missingCoeffsPhi1 A n r < 0 := fun r hr ↦ by
    have hlt := hanti ⟨hr₀_pos.le, hr₀_Ioo.2⟩ ⟨(hr₀_pos.trans hr.1).le, hr.2⟩ hr.1
    rwa [hΦr₀] at hlt
  have huniq : ∀ r ∈ Set.Ioo 0 1, missingCoeffsPhi1 A n r = 0 ↔ r = r₀ := fun r hr ↦ by
    refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hΦr₀⟩
    rcases lt_trichotomy r r₀ with hlt | rfl | hgt
    · exact absurd h0 (hpos r ⟨hr.1.le, hlt⟩).ne'
    · rfl
    · exact absurd h0 (hneg r ⟨hgt, hr.2⟩).ne
  have hset_eq : {r ∈ Set.Ioo 0 1 | missingCoeffsPhi1 A n r = 0} = {r₀} := by
    ext r
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hr, h0⟩ ↦ (huniq r hr).mp h0, fun h ↦ h ▸ ⟨hr₀_Ioo, hΦr₀⟩⟩
  have hR_eq : missingCoeffsRadius A n = r₀ := by
    rw [missingCoeffsRadius_def, hset_eq, csInf_singleton]
  rw [hR_eq]
  exact ⟨hr₀_Ioo, hset_eq ▸ isLeast_singleton, huniq, hpos, hneg⟩

/-- `ExistsUnique` characterization of the root of `missingCoeffsPhi1 A n` in `(0, 1)`. -/
theorem existsUnique_root_missingCoeffsPhi1 {A : ℝ} (hA : 1 < A) {n : ℕ} (hn : 1 ≤ n) :
    ∃! r, r ∈ Set.Ioo 0 1 ∧ missingCoeffsPhi1 A n r = 0 := by
  obtain ⟨hmem, hleast, huniq, -, -⟩ := missingCoeffsRadius_spec hA hn
  exact ⟨missingCoeffsRadius A n, ⟨hmem, hleast.1.2⟩, fun r hr ↦ (huniq r hr.1).mp hr.2⟩

/-- Unrotated vs rotated extremal identity: for even $n$, `starlikeMissingExtremal n` agrees with
`starlikeMissingExtremalRot n ((1 : ℂ) * (-1) ^ n)`. -/
theorem starlikeMissingExtremal_eq_rot_of_even {n : ℕ} (heven : Even n) :
    starlikeMissingExtremal n = starlikeMissingExtremalRot n ((1 : ℂ) * (-1 : ℂ) ^ n) := by
  rw [starlikeMissingExtremal_def, one_mul, heven.neg_one_pow]

/-- For every $1 < A$, $n \ge 1$, and $f \in \mathcal{S}_0^{(n)}$, `f` satisfies
`IsConcaveAtRadius A f (missingCoeffsRadius A n)` (Theorem 2.1, `main.tex:L205-L211`). -/
theorem isConcaveAtRadius_of_isStarlikeMissing {A : ℝ} (hA : 1 < A) {n : ℕ} (hn : 1 ≤ n)
    {f : ℂ → ℂ} (hf : IsStarlikeMissing n f) :
    IsConcaveAtRadius A f (missingCoeffsRadius A n) := by
  obtain ⟨hR, -, -, hpos, -⟩ := missingCoeffsRadius_spec hA hn
  refine isConcaveAtRadius_of_upper_bound
    (U := fun s ↦ (1 + 2 * ((n : ℝ) + 1) * s ^ n + s ^ (2 * n)) / (1 - s ^ (2 * n)))
    hA hR.2.le (fun _ hz ↦ hf.deriv_ne_zero (Metric.ball_subset_ball hR.2.le hz))
    (fun z hz ↦ by
      rw [← mul_div_assoc]
      exact re_one_add_mul_deriv_deriv_div_le_of_isStarlikeMissing hf
        (lt_trans (mem_ball_zero_iff.mp hz) hR.2) rfl)
    fun s hs ↦ sub_pos.mp (hpos s hs)

/-- Explicit evaluation of `(concavityFun A _ (-(r : ℂ))).re` along the negative real ray $z = -r$
(`0 ≤ r < 1`) for `starlikeMissingExtremalRot n (σ * (-1) ^ n)` with $\sigma \in \{\pm 1\}$. -/
theorem re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_eq (A : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {σ r : ℝ} (hσ : σ ^ 2 = 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (concavityFun A (starlikeMissingExtremalRot n ((σ : ℂ) * (-1 : ℂ) ^ n)) (-(r : ℂ))).re =
      (2 / (A - 1)) *
        (((A + 1) / 2) * ((1 - r) / (1 + r)) -
          (1 + 2 * ((n : ℝ) + 1) * σ * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n))) := by
  have hre := congrArg Complex.re
    (one_add_mul_deriv_deriv_div_starlikeMissingExtremalRot_neg_ofReal hn hσ hr0 hr1)
  rw [Complex.ofReal_re, mul_div_assoc] at hre
  rw [re_concavityFun_neg_ofReal hr0 hr1 A, hre]

/-- Strict negativity of `(concavityFun A _ (-(s : ℂ))).re` for the rotated extremal function
`starlikeMissingExtremalRot n ((1 : ℂ) * (-1 : ℂ) ^ n)` on
`Set.Ioo (missingCoeffsRadius A n) 1` when `1 < A` and `1 ≤ n`. -/
theorem re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_lt_zero {A : ℝ} (hA : 1 < A)
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (missingCoeffsRadius A n) 1) :
    (concavityFun A (starlikeMissingExtremalRot n ((1 : ℂ) * (-1 : ℂ) ^ n)) (-(s : ℂ))).re <
      0 := by
  obtain ⟨hR, -, -, -, hneg⟩ := missingCoeffsRadius_spec hA hn
  have hs0 : 0 ≤ s := (hR.1.trans hs.1).le
  have heq := re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_eq A hn
    (σ := 1) (by norm_num) hs0 hs.2
  rw [Complex.ofReal_one] at heq
  rw [heq, mul_one, ← missingCoeffsPhi1_apply]
  exact mul_neg_of_pos_of_neg (div_pos two_pos (sub_pos.mpr hA)) (hneg s hs)

/-- **Sharp radius of concavity in $\mathcal{S}_0^{(n)}$** (Theorem 2.1, `main.tex:L205-L211`).
For every $1 < A$ and $n \ge 1$,
`radiusOfConcavity A {f | IsStarlikeMissing n f} = missingCoeffsRadius A n`, every function in
$\mathcal{S}_0^{(n)}$ is concave on `Metric.ball 0 (missingCoeffsRadius A n)`, and no larger
radius in `(missingCoeffsRadius A n, 1]` is admissible across $\mathcal{S}_0^{(n)}$. -/
theorem radiusOfConcavity_starlikeMissing {A : ℝ} (hA : 1 < A) {n : ℕ} (hn : 1 ≤ n) :
    radiusOfConcavity A {f | IsStarlikeMissing n f} = missingCoeffsRadius A n ∧
      (∀ f, IsStarlikeMissing n f → IsConcaveAtRadius A f (missingCoeffsRadius A n)) ∧
      ∀ r ∈ Set.Ioc (missingCoeffsRadius A n) 1,
        ¬ ∀ f, IsStarlikeMissing n f → IsConcaveAtRadius A f r :=
  radiusOfConcavity_eq_of_extremal_neg_radial (missingCoeffsRadius_spec hA hn).1 le_rfl
    (fun _ hf ↦ isConcaveAtRadius_of_isStarlikeMissing hA hn hf)
    (isStarlikeMissing_starlikeMissingExtremalRot hn (by simp))
    fun _ hs ↦ re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_lt_zero hA hn hs

/-- Odd-$n$ sign behavior of the unrotated extremal map `starlikeMissingExtremal n` along the
negative real ray: for $1 < A$, odd $n \ge 1$, and $r \in [0, R_{n,\mathrm{Co}(A)}]$,
`(concavityFun A (starlikeMissingExtremal n) (-(r : ℂ))).re` remains strictly positive. -/
theorem re_concavityFun_starlikeMissingExtremal_neg_ofReal_pos_of_odd {A : ℝ} (hA : 1 < A)
    {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) {r : ℝ} (hr : r ∈ Set.Icc 0 (missingCoeffsRadius A n)) :
    0 < (concavityFun A (starlikeMissingExtremal n) (-(r : ℂ))).re := by
  obtain ⟨hR, hleast, -, hpos, -⟩ := missingCoeffsRadius_spec hA hn
  have hrot_eq : starlikeMissingExtremal n =
      starlikeMissingExtremalRot n (((-1 : ℝ) : ℂ) * (-1 : ℂ) ^ n) := by
    rw [starlikeMissingExtremal_def, Complex.ofReal_neg, Complex.ofReal_one, hodd.neg_one_pow]
    norm_num
  rw [hrot_eq, re_concavityFun_starlikeMissingExtremalRot_neg_ofReal_eq A hn
    (σ := -1) (by norm_num) hr.1 (hr.2.trans_lt hR.2)]
  have hΦ_nonneg : 0 ≤ missingCoeffsPhi1 A n r := by
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · exact (hpos r ⟨hr.1, hlt⟩).le
    · exact hleast.1.2.ge
  have hden_pos : 0 < 1 - r ^ (2 * n) :=
    sub_pos.mpr (pow_lt_one₀ hr.1 (hr.2.trans_lt hR.2) (by omega))
  have hc_pos : 0 < 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiff : ((A + 1) / 2) * ((1 - r) / (1 + r)) -
      (1 + 2 * ((n : ℝ) + 1) * (-1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) =
      missingCoeffsPhi1 A n r + (4 * ((n : ℝ) + 1) * r ^ n) / (1 - r ^ (2 * n)) := by
    rw [missingCoeffsPhi1_apply]
    field_simp [hden_pos.ne']
    ring
  rw [hdiff]
  have hbr_pos : 0 < missingCoeffsPhi1 A n r + (4 * ((n : ℝ) + 1) * r ^ n) / (1 - r ^ (2 * n)) := by
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [missingCoeffsPhi1_zero A hn, zero_pow (by omega : n ≠ 0), mul_zero, zero_div, add_zero]
      linarith
    · exact add_pos_of_nonneg_of_pos hΦ_nonneg
        (div_pos (mul_pos hc_pos (pow_pos hr_pos n)) hden_pos)
  exact mul_pos (div_pos two_pos (sub_pos.mpr hA)) hbr_pos

end MissingCoeffsConcavity

end Papers.arxiv_2408_15544

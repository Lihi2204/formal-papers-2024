module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.MajorArcsSecondPoisson
public import Papers.arxiv_2409_16795.SingularSeries

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Major Arcs: Oscillatory Integral Decay, Singular Series Completion, and Major-Arc Bound

This module formalizes Section 5 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`), proving the oscillatory double-integral
estimate for $K(\beta)$ (Lemma 5.1, `\label{L38}`), completing the truncated singular series
$\mathscr{S}_0(\alpha, w)$ to the full singular series $\mathscr{S}(a/q, w)$ (Lemma 5.2,
`\label{L39}`), and combining Lemmas 3.2, 4.1, 5.1, 5.2, and 5.3 to obtain both the major-arc
asymptotic formula and the major-arc case of Theorem 1.2 (`\label{thm31}`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_majorArcDoubleIntegral_le`,
  `Papers.«arxiv-2409.16795».norm_majorArcDoubleIntegral_le_log`: Lemma 5.1 (`\label{L38}`),
  bounding $\|K(\beta)\| \ll \sqrt{P}\, P (1 + \sqrt{P} P^2 |\beta|)^{-1} \log P$.
- `Papers.«arxiv-2409.16795».not_norm_majorArcDoubleIntegral_le_mul_log_at_one`: counterexample
  witnessing that the literal $\log P$ factor requires $P \ge 2$ (`\log 1 = 0` while $K(0) = 1$).
- `Papers.«arxiv-2409.16795».norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le`,
  `Papers.«arxiv-2409.16795».norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le_log`:
  Lemma 5.2 (`\label{L39}`), proving
  $\|\mathscr{S}_0(\alpha, w) K(\beta) - \mathscr{S}(a/q, w) K(\beta)\| \ll P (\log P)^2$.
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_sub_majorArcMainTerm_le`: major-arc asymptotic
  formula $F_w(\alpha) = \mathscr{S}(a/q, w) K(\beta) + O_\varepsilon(P^{1 + \varepsilon})$.
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_majorArcs_le`: major-arc case of Theorem 1.2
  (`\label{thm31}`).

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{L38}`, lines 693–699):
  `norm_majorArcDoubleIntegral_le`, `norm_majorArcDoubleIntegral_le_log`.
- `expander-accepted-arxiv.tex` (`\label{L39}`, `\eqref{330}`,
  `\eqref{330a}`, lines 711–729):
  `norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le`,
  `norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le_log`.
- `expander-accepted-arxiv.tex` (lines 791–795):
  `norm_cubicDiffWeylSum_sub_majorArcMainTerm_le`, `norm_cubicDiffWeylSum_majorArcs_le`.

## Formalization notes

- Lemma 5.1 (`\label{L38}`, line 693) and Lemma 5.2 (`\label{L39}`, line 713) write literal
  $\log P$ without $P \ge 2$ (at $P = 1, \beta = 0$, $K(0) = 1$ while $\log 1 = 0$; see
  `not_norm_majorArcDoubleIntegral_le_mul_log_at_one`), and Lemma 5.1 implicitly uses the major-arc
  width bound $\sqrt{P} P^2 |\beta| \le P$ from `\eqref{maj}` so that
  $\log(1 + \sqrt{P} P^2 |\beta|) \ll \log P$. We provide both the uniform $P \ge 1$ forms with
  $\log P + 1$ and the literal $\log P$ forms for $P \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius

/-! ### Auxiliary harmonic tail and major-arc width helpers -/

private lemma log_add_one_le_three_mul_log {P : ℝ} (hP : 2 ≤ P) :
    Real.log P + 1 ≤ 3 * Real.log P := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogP : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos hP
  linarith

private lemma majorArc_width_le_P {P : ℝ} (hP : 0 ≤ P) {q a : ℕ} (hq : 1 ≤ q)
    {α : ℝ} (hα : α ∈ cubeMajorArc P (Real.sqrt P) q a) :
    Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q| ≤ P := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · simp
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
    have h1 := (mem_cubeMajorArc_iff.mp hα).2
    rw [show (q : ℝ) * α - (a : ℝ) = (q : ℝ) * (α - (a : ℝ) / q) by field_simp [hq_pos.ne'],
      abs_mul, abs_of_pos hq_pos] at h1
    have hβ_le : |α - (a : ℝ) / q| ≤ 1 / (6 * Real.sqrt P * P) := by
      have hmul : 1 * |α - (a : ℝ) / q| ≤ (q : ℝ) * |α - (a : ℝ) / q| :=
        mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
      linarith
    have hH_ne : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
    calc Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|
        ≤ Real.sqrt P * P ^ 2 * (1 / (6 * Real.sqrt P * P)) :=
          mul_le_mul_of_nonneg_left hβ_le (by positivity)
      _ = P / 6 := by field_simp [hH_ne, hP_pos.ne']
      _ ≤ P := by linarith

private lemma sum_Icc_inv_sq_gt_sqrt_le {P : ℝ} (hP : 1 ≤ P) (w : ℕ) :
    ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Real.sqrt P < (d : ℝ)), 1 / (d : ℝ) ^ 2 ≤
      2 / Real.sqrt P := by
  have hsqrt_ge1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  set M : ℕ := ⌊Real.sqrt P⌋₊
  have hM_ge1 : 1 ≤ M := (Nat.le_floor_iff (Real.sqrt_nonneg P)).mpr (by exact_mod_cast hsqrt_ge1)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  set N : ℕ := max w (M + 1)
  have hsub : w.divisors.filter (fun d : ℕ ↦ Real.sqrt P < (d : ℝ)) ⊆ Finset.Icc (M + 1) N := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_le_w : d ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    have hM_lt_d : M < d := by
      by_contra! hd_le_M
      have hdR : (d : ℝ) ≤ Real.sqrt P :=
        (Nat.cast_le.mpr hd_le_M).trans (Nat.floor_le (Real.sqrt_nonneg P))
      linarith [hd.2]
    exact Finset.mem_Icc.mpr ⟨by omega, le_trans hd_le_w (le_max_left _ _)⟩
  have hpt : ∀ d ∈ Finset.Icc (M + 1) N,
      1 / (d : ℝ) ^ 2 ≤ 1 / (((d - 1 : ℕ) : ℝ)) - 1 / (d : ℝ) := fun d hd ↦ by
    have hd_ge2 : 2 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : 1 / (((d - 1 : ℕ) : ℝ)) - 1 / (d : ℝ) =
        1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
      have hcast : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      field_simp [hd1_pos.ne', hd_pos.ne']
      linarith
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hd1_pos hd_pos) ?_
    have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
    nlinarith
  have htel : ∑ d ∈ Finset.Icc (M + 1) N, (1 / (((d - 1 : ℕ) : ℝ)) - 1 / (d : ℝ)) ≤
      1 / (M : ℝ) := by
    have hbij : ∑ d ∈ Finset.Icc (M + 1) N, (1 / (((d - 1 : ℕ) : ℝ)) - 1 / (d : ℝ)) =
        ∑ k ∈ Finset.range (N - M),
          (1 / ((M + k : ℕ) : ℝ) - 1 / ((M + (k + 1) : ℕ) : ℝ)) := by
      refine Finset.sum_nbij' (fun d ↦ d - (M + 1)) (fun k ↦ M + 1 + k)
        (fun d hd ↦ by rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
        (fun d hd ↦ by rw [Finset.mem_Icc] at hd; omega)
        (fun k _ ↦ by omega)
        (fun d hd ↦ by
          rw [Finset.mem_Icc] at hd
          have h1 : d - 1 = M + (d - (M + 1)) := by omega
          have h2 : d = M + (d - (M + 1) + 1) := by omega
          rw [h1, ← h2])
    rw [hbij, Finset.sum_range_sub' (fun k ↦ 1 / ((M + k : ℕ) : ℝ)) (N - M), add_zero]
    have hN_nn : 0 ≤ 1 / ((M + (N - M) : ℕ) : ℝ) := by positivity
    linarith
  have hM_sqrt : 1 / (M : ℝ) ≤ 2 / Real.sqrt P := by
    rw [div_le_div_iff₀ hM_pos (by positivity), one_mul]
    have hlt : Real.sqrt P < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt P)
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM_ge1
    linarith
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (Finset.sum_le_sum hpt)).trans (htel.trans hM_sqrt)

private lemma norm_cubicDiffWeylSum_le_two_mul_sqrt_mul {P : ℝ} (hP : 0 ≤ P) (w : ℕ) (α : ℝ) :
    ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤ 2 * Real.sqrt P * P := by
  rw [cubicDiffWeylSum_def]
  have hinner : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
      ‖∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ≤
        2 * P := fun h _ ↦ (norm_sum_le _ _).trans (by
      simp only [norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
        (by rw [dyadicNatInterval_def, Nat.card_Ioc]; omega))).trans
        (Nat.floor_le (by positivity)))
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hinner)).trans
    ((by simp [Nat.card_Icc] : ∑ _h ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (2 * P) =
        (⌊Real.sqrt P⌋₊ : ℝ) * (2 * P)).trans_le
      ((mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg P))
        (by positivity)).trans_eq (by ring)))

/-! ### Lemma 5.1 (`\label{L38}`): Oscillatory double integral bound for $K(\beta)$ -/

/-- Lemma 5.1 (`\label{L38}`), uniform $P \ge 1$ form: for $P \ge 1$ and $\beta \in \mathbb{R}$
satisfying the major-arc width bound $\sqrt{P} P^2 |\beta| \le P$,
$\|K(\beta)\| \le 4 \sqrt{P}\, P (1 + \sqrt{P} P^2 |\beta|)^{-1} (\log P + 1)$. -/
theorem norm_majorArcDoubleIntegral_le {P β : ℝ} (hP : 1 ≤ P)
    (hβ : Real.sqrt P * P ^ 2 * |β| ≤ P) :
    ‖majorArcDoubleIntegral P β‖ ≤
      4 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * (Real.log P + 1) := by
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hlog_ge1 : 1 ≤ Real.log P + 1 := by linarith [Real.log_nonneg hP]
  set X : ℝ := Real.sqrt P * P ^ 2 * |β|
  by_cases hX1 : X ≤ 1
  · have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have hinv_ge : (1 / 2 : ℝ) ≤ (1 + X)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
    have htriv := norm_majorArcDoubleIntegral_le_self hP_pos.le β
    calc ‖majorArcDoubleIntegral P β‖
        ≤ Real.sqrt P * P := htriv
      _ = 2 * Real.sqrt P * P * (1 / 2 : ℝ) * 1 := by ring
      _ ≤ 4 * Real.sqrt P * P * (1 + X)⁻¹ * (Real.log P + 1) := by
          have hHP_nn : 0 ≤ Real.sqrt P * P := by positivity
          have h24 : 2 * Real.sqrt P * P ≤ 4 * Real.sqrt P * P := by linarith
          exact mul_le_mul (mul_le_mul h24 hinv_ge (by positivity) (by positivity))
            hlog_ge1 zero_le_one (by positivity)
  · push Not at hX1
    have hβ_pos : 0 < |β| := by
      by_contra h0
      have hb0 : |β| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg β)
      dsimp [X] at hX1; rw [hb0, mul_zero] at hX1; linarith
    set A₀ : ℝ := P ^ 2 * |β|
    have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
    have hAX : A₀ * Real.sqrt P = X := by dsimp [A₀, X]; ring
    rw [majorArcDoubleIntegral_eq_integral_dyadicQuadOscIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm hH_pos.le).trans ?_
    have hrew : ∀ v : ℝ,
        stdExp (β * v ^ 3) * dyadicQuadOscIntegral (3 * β * v ^ 2) (3 * β * v) P =
          ∫ u in P..(2 * P), stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v)) := fun v ↦ by
      rw [dyadicQuadOscIntegral_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [← stdExp_add]; congr 1; ring
    have hint_lhs : IntervalIntegrable
        (fun v : ℝ ↦ ‖stdExp (β * v ^ 3) * dyadicQuadOscIntegral (3 * β * v ^ 2) (3 * β * v) P‖)
        MeasureTheory.volume 0 (Real.sqrt P) := by
      simp_rw [hrew]
      have hf_int : Integrable
          (Function.uncurry fun v u : ℝ ↦ stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v)))
          ((MeasureTheory.volume.restrict (Set.Ioc 0 (Real.sqrt P))).prod
            (MeasureTheory.volume.restrict (Set.Ioc P (2 * P)))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc
          (a := (0, P)) (b := (Real.sqrt P, 2 * P))).mono_set
            fun p hp ↦ ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2, hp.2.2⟩⟩
      refine (IntervalIntegrable.norm ⟨?_, ?_⟩)
      · dsimp only [MeasureTheory.IntegrableOn]
        simpa only [intervalIntegral.integral_of_le (by linarith : P ≤ 2 * P),
          Function.uncurry] using hf_int.integral_prod_left
      · rw [MeasureTheory.IntegrableOn, Set.Ioc_eq_empty (by linarith),
          MeasureTheory.Measure.restrict_empty]
        exact integrable_zero_measure
    have hint_rhs : IntervalIntegrable (fun v : ℝ ↦ 2 * P * (1 + A₀ * v)⁻¹)
        MeasureTheory.volume 0 (Real.sqrt P) :=
      ContinuousOn.intervalIntegrable (continuousOn_const.mul
        ((Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ 1 + A₀ * x)).inv₀
          fun v hv ↦ by rw [Set.uIcc_of_le hH_pos.le] at hv; nlinarith [hv.1]))
    have hmono : (∫ v in (0 : ℝ)..Real.sqrt P,
        ‖stdExp (β * v ^ 3) * dyadicQuadOscIntegral (3 * β * v ^ 2) (3 * β * v) P‖) ≤
        ∫ v in (0 : ℝ)..Real.sqrt P, 2 * P * (1 + A₀ * v)⁻¹ := by
      refine intervalIntegral.integral_mono_on hH_pos.le hint_lhs hint_rhs fun v hv ↦ ?_
      rw [norm_mul, norm_stdExp, one_mul,
        show 3 * β * v ^ 2 = 3 * v ^ 2 * (1 : ℝ) ^ 2 * β by ring,
        show 3 * β * v = 3 * v * (1 : ℝ) * β by ring]
      exact (norm_dyadicQuadOscIntegral_cubicDiff_le hP_pos.le hv.1 zero_le_one β).trans_eq
        (by dsimp [A₀]; rw [div_eq_mul_inv]; ring_nf)
    have hftc : (∫ v in (0 : ℝ)..Real.sqrt P, 2 * P * (1 + A₀ * v)⁻¹) =
        2 * P * A₀⁻¹ * Real.log (1 + X) := by
      have hderiv : ∀ v ∈ Set.uIcc 0 (Real.sqrt P),
          HasDerivAt (fun t : ℝ ↦ 2 * P * A₀⁻¹ * Real.log (1 + A₀ * t))
            (2 * P * (1 + A₀ * v)⁻¹) v := fun v hv ↦ by
        rw [Set.uIcc_of_le hH_pos.le] at hv
        have hpos : 0 < 1 + A₀ * v := by nlinarith [hv.1]
        have hc1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + A₀ * t))
            ((1 + A₀ * v)⁻¹ * A₀) v :=
          (Real.hasDerivAt_log hpos.ne').comp (h := fun t : ℝ ↦ 1 + A₀ * t) v
            (by simpa using ((hasDerivAt_id v).const_mul A₀).const_add 1)
        convert hc1.const_mul (2 * P * A₀⁻¹) using 1
        field_simp [hA₀_pos.ne', hpos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
      simp only [mul_zero, add_zero, Real.log_one, sub_zero, hAX]
    have hlog_le : Real.log (1 + X) ≤ Real.log P + 1 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.log (1 + X)
          ≤ Real.log (2 * P) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log P := Real.log_mul two_pos.ne' hP_pos.ne'
        _ ≤ Real.log P + 1 := by linarith
    have hcoeff_le : 2 * P * A₀⁻¹ ≤ 4 * Real.sqrt P * P * (1 + X)⁻¹ := by
      have h1 : 2 * P * A₀⁻¹ = 2 * Real.sqrt P * P * X⁻¹ := by
        rw [← hAX]; field_simp [hA₀_pos.ne', hH_pos.ne']
      have h2 : X⁻¹ ≤ 2 * (1 + X)⁻¹ := by
        rw [← one_div, show 2 * (1 + X)⁻¹ = 2 / (1 + X) by ring,
          div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    refine hmono.trans (hftc.trans_le ?_)
    exact mul_le_mul hcoeff_le hlog_le (Real.log_nonneg (by linarith)) (by positivity)

/-- Lemma 5.1 (`\label{L38}`), literal $\log P$ form for $P \ge 2$:
for $P \ge 2$ and $\sqrt{P} P^2 |\beta| \le P$,
$\|K(\beta)\| \le 12 \sqrt{P}\, P (1 + \sqrt{P} P^2 |\beta|)^{-1} \log P$. -/
theorem norm_majorArcDoubleIntegral_le_log {P β : ℝ} (hP : 2 ≤ P)
    (hβ : Real.sqrt P * P ^ 2 * |β| ≤ P) :
    ‖majorArcDoubleIntegral P β‖ ≤
      12 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * Real.log P := by
  refine (norm_majorArcDoubleIntegral_le (by linarith) hβ).trans ?_
  calc 4 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * (Real.log P + 1)
      ≤ 4 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * (3 * Real.log P) :=
        mul_le_mul_of_nonneg_left (log_add_one_le_three_mul_log hP) (by positivity)
    _ = 12 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * Real.log P := by ring

/-- Witness that the literal $\log P$ bound in Lemma 5.1 (`\label{L38}`) fails at $P = 1,
\beta = 0$ because $K(0) = 1$ whereas $\log 1 = 0$. -/
theorem not_norm_majorArcDoubleIntegral_le_mul_log_at_one :
    ¬ ∃ C : ℝ,
      ‖majorArcDoubleIntegral 1 0‖ ≤
        C * Real.sqrt 1 * 1 * (1 + Real.sqrt 1 * (1 : ℝ) ^ 2 * |(0 : ℝ)|)⁻¹ * Real.log 1 := by
  rintro ⟨C, hC⟩
  simp only [Real.log_one, mul_zero] at hC
  have hval : majorArcDoubleIntegral 1 0 = 1 := by
    rw [majorArcDoubleIntegral_def, Real.sqrt_one]
    simp [stdExp_zero]; norm_num
  rw [hval, norm_one] at hC
  linarith

/-! ### Lemma 5.2 (`\label{L39}`): Completing the truncated singular series -/

/-- Lemma 5.2 (`\label{L39}`), uniform $P \ge 1$ form: for $P \ge 1$, $w \ge 1$, $q \ge 1$, and
$\alpha \in \mathfrak{M}(q, a)$ with $\beta = \alpha - a/q$,
$\|\mathscr{S}_0(\alpha, w) K(\beta) - \mathscr{S}(a/q, w) K(\beta)\| \le
194 P (\log P + 1)^2$. -/
theorem norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le {P : ℝ} (hP : 1 ≤ P)
    {w q a : ℕ} (_hw : 1 ≤ w) (hq : 1 ≤ q) {α : ℝ}
    (hα : α ∈ cubeMajorArc P (Real.sqrt P) q a) :
    let β := α - (a : ℝ) / q
    ‖majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β -
        majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤
      194 * P * (Real.log P + 1) ^ 2 := by
  intro β
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_ge1 : 1 ≤ Real.log P + 1 := by linarith [Real.log_nonneg hP]
  have hβ_width : Real.sqrt P * P ^ 2 * |β| ≤ P := majorArc_width_le_P hP_pos.le hq hα
  rw [norm_sub_rev, ← sub_mul, norm_mul]
  let term : ℕ → ℂ := fun d ↦
    ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ) ^ 2)) *
      (‖cubicGaussSum q ((a : ℤ) * (d : ℤ) ^ 3)‖ ^ 2 : ℂ)
  have hdiff_eq : majorArcSingularSeries q (a : ℤ) w - majorTruncSingularSeries P β q (a : ℤ) w =
      ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧
        ¬ ((d : ℝ) ≤ Real.sqrt P ∧ (d : ℝ) * |β| ≤ 1 / (48 * P ^ 2))), term d := by
    rw [majorArcSingularSeries_def, majorTruncSingularSeries_def]
    have h1 := Finset.sum_filter_add_sum_filter_not w.divisors
      (fun d ↦ d ∈ majorTruncDivisorSet P β w) term
    have hflt1 : w.divisors.filter (fun d ↦ d ∈ majorTruncDivisorSet P β w) =
        majorTruncDivisorSet P β w := by
      ext d; simp only [Finset.mem_filter, mem_majorTruncDivisorSet_iff, Nat.mem_divisors]
      tauto
    rw [hflt1] at h1
    have hsub_eq : (∑ d ∈ w.divisors, term d) - ∑ d ∈ majorTruncDivisorSet P β w, term d =
        ∑ d ∈ w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w), term d := by
      rw [← h1, add_sub_cancel_left]
    change (∑ d ∈ w.divisors, term d) - ∑ d ∈ majorTruncDivisorSet P β w, term d = _
    rw [hsub_eq, ← Finset.sum_filter_add_sum_filter_not
      (w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w)) Squarefree]
    have hzero : ∑ d ∈ (w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w)).filter
        (fun d ↦ ¬ Squarefree d), term d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        have hnsq := (Finset.mem_filter.mp hd).2
        dsimp [term]
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_div,
          zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, mem_majorTruncDivisorSet_iff, Nat.mem_divisors]
    tauto
  have hterm_le : ∀ d ∈ w.divisors, ‖term d‖ ≤ 1 / (d : ℝ) ^ 2 := fun d hd ↦ by
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hμ_le : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hU : ‖cubicGaussSum q ((a : ℤ) * (d : ℤ) ^ 3)‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
      rw [cubicGaussSum_def]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_huaCubicSum_le _ _ _) 2
    dsimp [term]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    calc (‖(μ d : ℂ)‖ / ((q : ℝ) ^ 2 * (d : ℝ) ^ 2)) *
          ‖cubicGaussSum q ((a : ℤ) * (d : ℤ) ^ 3)‖ ^ 2
        ≤ (1 / ((q : ℝ) ^ 2 * (d : ℝ) ^ 2)) * (q : ℝ) ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hμ_le (by positivity)) hU
            (sq_nonneg _) (by positivity)
      _ = 1 / (d : ℝ) ^ 2 := by field_simp [hq_pos.ne', hd_posR.ne']
  let S₁ := w.divisors.filter (fun d : ℕ ↦ Real.sqrt P < (d : ℝ))
  let S₂ := w.divisors.filter (fun d : ℕ ↦
    (d : ℝ) ≤ Real.sqrt P ∧ 1 / (48 * P ^ 2) < (d : ℝ) * |β|)
  have hcover : w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧
      ¬ ((d : ℝ) ≤ Real.sqrt P ∧ (d : ℝ) * |β| ≤ 1 / (48 * P ^ 2))) ⊆ S₁ ∪ S₂ := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_union, S₁, S₂] at hd ⊢
    rcases lt_or_ge (Real.sqrt P) (d : ℝ) with hgt | hle
    · exact Or.inl ⟨hd.1, hgt⟩
    · exact Or.inr ⟨hd.1, hle, lt_of_not_ge fun hle2 ↦ hd.2.2 ⟨hle, hle2⟩⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun d h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hSdiff_le : ‖majorArcSingularSeries q (a : ℤ) w - majorTruncSingularSeries P β q (a : ℤ) w‖ ≤
      (∑ d ∈ S₁, 1 / (d : ℝ) ^ 2) + ∑ d ∈ S₂, 1 / (d : ℝ) ^ 2 := by
    rw [hdiff_eq]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦
      hterm_le d (Finset.mem_filter.mp hd).1)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_union hdisj)
  have hpart1 : (∑ d ∈ S₁, 1 / (d : ℝ) ^ 2) * ‖majorArcDoubleIntegral P β‖ ≤
      2 * P * (Real.log P + 1) ^ 2 := by
    have h1 := sum_Icc_inv_sq_gt_sqrt_le hP w
    have h2 := norm_majorArcDoubleIntegral_le_self hP_pos.le β
    calc (∑ d ∈ S₁, 1 / (d : ℝ) ^ 2) * ‖majorArcDoubleIntegral P β‖
        ≤ (2 / Real.sqrt P) * (Real.sqrt P * P) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 * P * 1 := by field_simp [hH_pos.ne']
      _ ≤ 2 * P * (Real.log P + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hlog_ge1) (by positivity)
  have hpart2 : (∑ d ∈ S₂, 1 / (d : ℝ) ^ 2) * ‖majorArcDoubleIntegral P β‖ ≤
      192 * P * (Real.log P + 1) ^ 2 := by
    rcases S₂.eq_empty_or_nonempty with hemp | ⟨d₀, hd₀⟩
    · rw [hemp, Finset.sum_empty, zero_mul]; positivity
    · have hd₀_mem := Finset.mem_filter.mp hd₀
      have hβ_pos : 0 < |β| := by
        by_contra h0
        have hb0 : |β| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg β)
        have hlt := hd₀_mem.2.2
        rw [hb0, mul_zero] at hlt
        have : (0 : ℝ) < 1 / (48 * P ^ 2) := by positivity
        linarith
      have hS₂_pt : ∀ d ∈ S₂, 1 / (d : ℝ) ^ 2 ≤ 48 * P ^ 2 * |β| * (d : ℝ)⁻¹ := fun d hd ↦ by
        have hd_mem := Finset.mem_filter.mp hd
        have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd_mem.1)
        have hd_inv : (d : ℝ)⁻¹ ≤ 48 * P ^ 2 * |β| := by
          have hlt := hd_mem.2.2
          rw [one_div] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt (show 0 < 48 * P ^ 2 * (d : ℝ)⁻¹ by positivity)
          have h1 : 48 * P ^ 2 * (d : ℝ)⁻¹ * (48 * P ^ 2)⁻¹ = (d : ℝ)⁻¹ := by
            field_simp [hP_pos.ne', hd_posR.ne']
          have h2 : 48 * P ^ 2 * (d : ℝ)⁻¹ * ((d : ℝ) * |β|) = 48 * P ^ 2 * |β| := by
            field_simp [hd_posR.ne']
          linarith
        calc 1 / (d : ℝ) ^ 2 = (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := by rw [one_div, sq, mul_inv]
          _ ≤ (48 * P ^ 2 * |β|) * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hd_inv (by positivity)
      have hsqrt_fl1 : 1 ≤ ⌊Real.sqrt P⌋₊ :=
        (Nat.le_floor_iff (Real.sqrt_nonneg P)).mpr (by exact_mod_cast Real.one_le_sqrt.mpr hP)
      have hS₂_sub : S₂ ⊆ Finset.Icc 1 ⌊Real.sqrt P⌋₊ := fun d hd ↦ by
        have hd_mem := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_mem.1, Nat.le_floor hd_mem.2.1⟩
      have hharm : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 := by
        refine (Nat.sum_Icc_inv_le_log_add_one hsqrt_fl1).trans ?_
        have hfl_le : (⌊Real.sqrt P⌋₊ : ℝ) ≤ P :=
          (Nat.floor_le (Real.sqrt_nonneg P)).trans (Real.sqrt_le_iff.mpr ⟨hP_pos.le, by nlinarith⟩)
        gcongr
      have hsum_S₂ : ∑ d ∈ S₂, 1 / (d : ℝ) ^ 2 ≤ 48 * P ^ 2 * |β| * (Real.log P + 1) := by
        calc ∑ d ∈ S₂, 1 / (d : ℝ) ^ 2
            ≤ ∑ d ∈ S₂, 48 * P ^ 2 * |β| * (d : ℝ)⁻¹ := Finset.sum_le_sum hS₂_pt
          _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, 48 * P ^ 2 * |β| * (d : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun _ _ _ ↦ by positivity
          _ = 48 * P ^ 2 * |β| * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ := by
              rw [← Finset.mul_sum]
          _ ≤ 48 * P ^ 2 * |β| * (Real.log P + 1) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
      have hK_le : ‖majorArcDoubleIntegral P β‖ ≤ 4 * (P * |β|)⁻¹ * (Real.log P + 1) := by
        refine (norm_majorArcDoubleIntegral_le hP hβ_width).trans ?_
        have hinv_le : (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ ≤ (Real.sqrt P * P ^ 2 * |β|)⁻¹ :=
          inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one)
        calc 4 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * (Real.log P + 1)
            ≤ 4 * Real.sqrt P * P * (Real.sqrt P * P ^ 2 * |β|)⁻¹ * (Real.log P + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
          _ = 4 * (P * |β|)⁻¹ * (Real.log P + 1) := by
              field_simp [hH_pos.ne', hP_pos.ne', hβ_pos.ne']
      calc (∑ d ∈ S₂, 1 / (d : ℝ) ^ 2) * ‖majorArcDoubleIntegral P β‖
          ≤ (48 * P ^ 2 * |β| * (Real.log P + 1)) * (4 * (P * |β|)⁻¹ * (Real.log P + 1)) :=
            mul_le_mul hsum_S₂ hK_le (norm_nonneg _) (by positivity)
        _ = 192 * P * (Real.log P + 1) ^ 2 := by field_simp [hP_pos.ne', hβ_pos.ne']; ring
  calc ‖majorArcSingularSeries q (a : ℤ) w - majorTruncSingularSeries P β q (a : ℤ) w‖ *
        ‖majorArcDoubleIntegral P β‖
      ≤ ((∑ d ∈ S₁, 1 / (d : ℝ) ^ 2) + ∑ d ∈ S₂, 1 / (d : ℝ) ^ 2) *
          ‖majorArcDoubleIntegral P β‖ :=
        mul_le_mul_of_nonneg_right hSdiff_le (norm_nonneg _)
    _ = (∑ d ∈ S₁, 1 / (d : ℝ) ^ 2) * ‖majorArcDoubleIntegral P β‖ +
          (∑ d ∈ S₂, 1 / (d : ℝ) ^ 2) * ‖majorArcDoubleIntegral P β‖ := add_mul _ _ _
    _ ≤ 2 * P * (Real.log P + 1) ^ 2 + 192 * P * (Real.log P + 1) ^ 2 :=
        add_le_add hpart1 hpart2
    _ = 194 * P * (Real.log P + 1) ^ 2 := by ring

/-- Lemma 5.2 (`\label{L39}`), literal $(\log P)^2$ form for $P \ge 2$:
for $P \ge 2$, $w \ge 1$, $q \ge 1$, and $\alpha \in \mathfrak{M}(q, a)$ with
$\beta = \alpha - a/q$,
$\|\mathscr{S}_0(\alpha, w) K(\beta) - \mathscr{S}(a/q, w) K(\beta)\| \le 1746 P (\log P)^2$. -/
theorem norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le_log {P : ℝ} (hP : 2 ≤ P)
    {w q a : ℕ} (hw : 1 ≤ w) (hq : 1 ≤ q) {α : ℝ}
    (hα : α ∈ cubeMajorArc P (Real.sqrt P) q a) :
    let β := α - (a : ℝ) / q
    ‖majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β -
        majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤
      1746 * P * (Real.log P) ^ 2 := by
  intro β
  have h1 := norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le (by linarith) hw hq hα
  dsimp only at h1
  have hsq : (Real.log P + 1) ^ 2 ≤ 9 * (Real.log P) ^ 2 := by
    have hlog := log_add_one_le_three_mul_log hP
    have hlog_nn : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
    calc (Real.log P + 1) ^ 2
        ≤ (3 * Real.log P) ^ 2 := pow_le_pow_left₀ (by linarith) hlog 2
      _ = 9 * (Real.log P) ^ 2 := by ring
  exact h1.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))

/-! ### Major-arc asymptotic formula and major-arc case of Theorem 1.2 (`\label{thm31}`) -/

/-- Major-arc asymptotic formula (Section 5, lines 791–792): for every $\varepsilon > 0$ there
exists $C > 0$ such that uniformly for $P \ge 1$, $w \ge 1$, $1 \le q \le P$, $\gcd(a, q) = 1$, and
$\alpha \in \mathfrak{M}(q, a)$ with $\beta = \alpha - a/q$,
$\|F_w(\alpha) - \mathscr{S}(a/q, w) K(\beta)\| \le C P^{1 + \varepsilon}$. -/
theorem norm_cubicDiffWeylSum_sub_majorArcMainTerm_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (P : ℝ), 1 ≤ P → ∀ (w : ℕ), 1 ≤ w →
      ∀ {q a : ℕ}, 1 ≤ q → q ≤ ⌊P⌋₊ → Nat.Coprime a q →
        ∀ {α : ℝ}, α ∈ cubeMajorArc P (Real.sqrt P) q a →
          let β := α - (a : ℝ) / q
          ‖cubicDiffWeylSum P (Real.sqrt P) w α -
              majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤
            C * P ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hL36⟩ := norm_cubicDiffWeylSum_sub_majorTruncCubicSum_le ε hε
  obtain ⟨C₂, hC₂, hL37⟩ := norm_majorTruncCubicSum_sub_singularSeries_mul_le ε hε
  obtain ⟨C_log, hC_log_ge1, hlog_le⟩ := exists_log_add_one_pow_le_rpow (k := 2) hε
  set C : ℝ := C₁ + C₂ + 194 * C_log
  have hC_pos : 0 < C := by
    have := lt_of_lt_of_le zero_lt_one hC_log_ge1
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun P hP w hw {q a} hq1 hqP ha {α} hα ↦ ?_⟩
  intro β
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have h1 := hL36 P hP w hw hq1 hqP ha hα
  have h2 := hL37 P hP w hw hq1 hqP ha hα
  have h3 := norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le hP hw hq1 hα
  dsimp only at h1 h2 h3
  have h3' : ‖majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β -
      majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤
      194 * C_log * P ^ (1 + ε) := by
    refine h3.trans ?_
    calc 194 * P * (Real.log P + 1) ^ 2
        ≤ 194 * P * (C_log * P ^ ε) :=
          mul_le_mul_of_nonneg_left (hlog_le P hP) (by positivity)
      _ = 194 * C_log * (P * P ^ ε) := by ring
      _ = 194 * C_log * P ^ (1 + ε) := by rw [← Real.rpow_one_add' hP_pos.le (by positivity)]
  have htri : cubicDiffWeylSum P (Real.sqrt P) w α -
      majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β =
      (cubicDiffWeylSum P (Real.sqrt P) w α - majorTruncCubicSum P β w q (a : ℤ) α) +
      ((majorTruncCubicSum P β w q (a : ℤ) α -
          majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β) +
       (majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β -
          majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β)) := by ring
  rw [htri]
  refine ((norm_add_le _ _).trans (add_le_add h1
    ((norm_add_le _ _).trans (add_le_add h2 h3')))).trans_eq ?_
  dsimp [C]; ring

/-- Major-arc case of Theorem 1.2 (`\label{thm31}`, lines 793–795): for every $\varepsilon > 0$
there exists $C > 0$ such that uniformly for $P \ge 1$, $w \ge 1$, and $\alpha \in \mathfrak{M}$ at
$H = \sqrt{P}$,
$\|F_w(\alpha)\| \le C (\sqrt{P}\, P (\log P) \Upsilon_w(\alpha) + P^{1 + \varepsilon})$. -/
theorem norm_cubicDiffWeylSum_majorArcs_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ w ≥ 1,
      ∀ α ∈ cubeMajorArcs P (Real.sqrt P),
        ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
          C * (Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α + P ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C_asymp, hCa_pos, hasymp⟩ := norm_cubicDiffWeylSum_sub_majorArcMainTerm_le ε hε
  set C : ℝ := max (max 108 C_asymp) 8
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _)
  refine ⟨C, hC_pos, fun P hP w hw α hα ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hups_nn : 0 ≤ Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P) hP_pos.le) (Real.log_nonneg hP))
      (upsilonWeight_nonneg P (Real.sqrt_nonneg P) w α)
  by_cases hP2 : 2 ≤ P
  · rw [cubeMajorArcs_def] at hα
    rcases Set.mem_iUnion₂.mp hα with ⟨q, hq, hα_q⟩
    rcases Set.mem_iUnion₂.mp hα_q with ⟨a, ha, hα_qa⟩
    have hq_icc := Finset.mem_Icc.mp hq
    have ha_cop := (Finset.mem_filter.mp ha).2
    have hH_gt : 1 / 3 < Real.sqrt P := by
      have : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
      linarith
    set β : ℝ := α - (a : ℝ) / q
    have hups_eq : upsilonWeight P (Real.sqrt P) w α =
        kappaWeight w q ^ 2 * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ :=
      upsilonWeight_eq_of_mem hP hH_gt w hq ha hα_qa
    have hS := norm_majorArcSingularSeries_le_kappaWeight_sq_nat hq_icc.1 hw ha_cop
    have hK :=
      norm_majorArcDoubleIntegral_le_log hP2 (majorArc_width_le_P hP_pos.le hq_icc.1 hα_qa)
    have hmain : ‖majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤
        108 * (Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α) := by
      rw [norm_mul, hups_eq]
      calc ‖majorArcSingularSeries q (a : ℤ) w‖ * ‖majorArcDoubleIntegral P β‖
          ≤ (9 * kappaWeight w q ^ 2) *
              (12 * Real.sqrt P * P * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹ * Real.log P) :=
            mul_le_mul hS hK (norm_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = 108 * (Real.sqrt P * P * Real.log P *
              (kappaWeight w q ^ 2 * (1 + Real.sqrt P * P ^ 2 * |β|)⁻¹)) := by ring
    have herr := hasymp P hP w hw hq_icc.1 hq_icc.2 ha_cop hα_qa
    dsimp only at herr
    have hsum : ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
        108 * (Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α) +
          C_asymp * P ^ (1 + ε) := by
      rw [show cubicDiffWeylSum P (Real.sqrt P) w α =
          majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β +
          (cubicDiffWeylSum P (Real.sqrt P) w α -
            majorArcSingularSeries q (a : ℤ) w * majorArcDoubleIntegral P β) by ring]
      exact (norm_add_le _ _).trans (add_le_add hmain herr)
    have hC108 : (108 : ℝ) ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hCa : C_asymp ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    exact (hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hC108 hups_nn)
      (mul_le_mul_of_nonneg_right hCa (by positivity)))).trans_eq (by ring)
  · have hP_lt2 : P < 2 := lt_of_not_ge hP2
    have hsqrt_le2 : Real.sqrt P ≤ 2 :=
      ((Real.sqrt_lt' two_pos).mpr (by linarith : P < 2 ^ 2)).le
    have htriv : ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤ 8 :=
      (norm_cubicDiffWeylSum_le_two_mul_sqrt_mul hP_pos.le w α).trans (by nlinarith)
    have h8_le : (8 : ℝ) ≤ C * P ^ (1 + ε) :=
      calc (8 : ℝ) = 8 * 1 := (mul_one _).symm
        _ ≤ C * P ^ (1 + ε) := mul_le_mul (le_max_right _ _)
            (Real.one_le_rpow hP (by positivity)) zero_le_one hC_pos.le
    calc ‖cubicDiffWeylSum P (Real.sqrt P) w α‖
        ≤ C * P ^ (1 + ε) := htriv.trans h8_le
      _ ≤ C * (Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α + P ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hups_nn) hC_pos.le

end Papers.arxiv_2409_16795

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaputoComparison
public import Papers.arxiv_2411_05235.Model

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2411_05235.FractionalChain
import Papers.arxiv_2411_05235.FractionalKernels

/-!
# Qualitative Analysis of the Caputo Fractional AMR Reversal Model

Formalizes Section 3.4 ("The fractionary approach", `main.tex:433-569`) of Builes, Romero-Leiton,
and Valencia (`arXiv:2411.05235v1`) for the Caputo fractional antimicrobial-resistance model
`d^α R / dt^α = amrDrift N μ γ β ε R` (`0 < α ≤ 1`) under standard Lean axioms:

1. **Convex Caputo Lyapunov functions and fractional derivative inequalities**:
   positivity Lyapunov function `fracPositivityLyapunov` ($R - 1 - \ln R$), quadratic Lyapunov
   function $R^2 / 2$, and endemic Volterra–Goh Lyapunov function `fracEndemicLyapunov`
   ($R - \xi_f - \xi_f \ln(R / \xi_f)$), together with their exact `fracLyapunovOp` upper bounds.
2. **Global existence, uniqueness, and positive invariance**: unconditional global well-posedness
   and positive invariance on `(0, N)` (`frac_invariance_Ioo_N`), sharp positive invariance on
   `(0, K_0^f)` (`frac_invariance_fracThreshold` and the necessary-and-sufficient characterization
   `frac_invariance_fracThreshold_iff`), and the Mittag-Leffler upper bound
   `frac_mittagLeffler_upper_bound`.
3. **Extinction and persistence**: global convergence to `0` when `fracThreshold N μ γ β < 1`
   (`frac_extinction`, `frac_extinction_Ioo_N`) and global convergence to
   `fracEndemicEquilibrium N μ γ β ε` when `1 < fracThreshold N μ γ β` (`frac_persistence`,
   `frac_persistence_Ioo_N`).
4. **Local and global Caputo asymptotic stability**: Lyapunov and global asymptotic stability of
   `0` when `fracThreshold N μ γ β < 1` (`frac_asymptotic_stability_zero`,
   `frac_globally_asymptotically_stable_zero`, `frac_asymptotic_stability_zero_nhds`) and of `ξ_f`
   when `1 < fracThreshold N μ γ β` (`frac_asymptotic_stability_endemic`,
   `frac_globally_asymptotically_stable_endemic`,
   `frac_globally_asymptotically_stable_endemic_fracThreshold`).

## Main declarations

* `Papers.arxiv_2411_05235.fracPositivityLyapunov`,
  `Papers.arxiv_2411_05235.fracEndemicLyapunov`,
  `Papers.arxiv_2411_05235.fracLyapunovOp_fracPositivityLyapunov_le`,
  `Papers.arxiv_2411_05235.fracLyapunovOp_fracPositivityLyapunov_le_of_one_le`,
  `Papers.arxiv_2411_05235.fracLyapunovOp_sq_div_two_le`,
  `Papers.arxiv_2411_05235.fracLyapunovOp_linear_eq`,
  `Papers.arxiv_2411_05235.fracLyapunovOp_fracEndemicLyapunov_le`
* `Papers.arxiv_2411_05235.fracEndemicEquilibrium_mem_Ioo`,
  `Papers.arxiv_2411_05235.fracEndemicEquilibrium_le_fracThreshold_iff`,
  `Papers.arxiv_2411_05235.frac_invariance_Ioo_N`,
  `Papers.arxiv_2411_05235.frac_invariance_fracThreshold`,
  `Papers.arxiv_2411_05235.frac_invariance_fracThreshold_iff`,
  `Papers.arxiv_2411_05235.frac_mittagLeffler_upper_bound`
* `Papers.arxiv_2411_05235.frac_extinction`,
  `Papers.arxiv_2411_05235.frac_extinction_Ioo_N`,
  `Papers.arxiv_2411_05235.frac_persistence`,
  `Papers.arxiv_2411_05235.frac_persistence_Ioo_N`
* `Papers.arxiv_2411_05235.frac_hasDerivAt_amrDrift`,
  `Papers.arxiv_2411_05235.frac_deriv_amrDrift_zero_neg`,
  `Papers.arxiv_2411_05235.deriv_amrDrift_fracEndemicEquilibrium_neg`,
  `Papers.arxiv_2411_05235.frac_asymptotic_stability_zero`,
  `Papers.arxiv_2411_05235.frac_globally_asymptotically_stable_zero`,
  `Papers.arxiv_2411_05235.frac_globally_asymptotically_stable_zero_fracThreshold`,
  `Papers.arxiv_2411_05235.frac_asymptotic_stability_zero_nhds`,
  `Papers.arxiv_2411_05235.frac_asymptotic_stability_endemic`,
  `Papers.arxiv_2411_05235.frac_globally_asymptotically_stable_endemic`,
  `Papers.arxiv_2411_05235.frac_globally_asymptotically_stable_endemic_fracThreshold`

## Source correspondence

`main.tex` (`arXiv:2411.05235v1`, Section 3.4):
* Positivity Lyapunov calculation (`main.tex:452-463`): `fracPositivityLyapunov`,
  `fracLyapunovOp_fracPositivityLyapunov_le`, `fracLyapunovOp_fracPositivityLyapunov_le_of_one_le`.
* Invariance theorem and Mittag-Leffler comparison (`main.tex:439-505`):
  `frac_invariance_Ioo_N`, `frac_invariance_fracThreshold`, `frac_invariance_fracThreshold_iff`,
  `frac_mittagLeffler_upper_bound`.
* Asymptotic stability theorem and linearization derivatives (`main.tex:507-515`):
  `frac_hasDerivAt_amrDrift`, `frac_deriv_amrDrift_zero_neg`,
  `deriv_amrDrift_fracEndemicEquilibrium_neg`,
  `frac_asymptotic_stability_zero`, `frac_globally_asymptotically_stable_zero`,
  `frac_asymptotic_stability_zero_nhds`, `frac_asymptotic_stability_endemic`,
  `frac_globally_asymptotically_stable_endemic`.
* Extinction theorem and quadratic Lyapunov bound (`main.tex:517-541`):
  `fracLyapunovOp_sq_div_two_le`, `fracLyapunovOp_linear_eq`, `frac_extinction`,
  `frac_extinction_Ioo_N`.
* Persistence theorem and Volterra–Goh Lyapunov bound (`main.tex:542-567`, Eq. (10)):
  `fracEndemicLyapunov`, `fracLyapunovOp_fracEndemicLyapunov_le`, `frac_persistence`,
  `frac_persistence_Ioo_N`.

## Formalization Notes

* In `main.tex:439-441`, positive invariance of `(0, \mathcal{K}_0^f)` is stated without restricting
  `\epsilon`; when `\mathcal{K}_0^f > 1` and `\epsilon` is small so that `\mathcal{K}_0^f < \xi_f`,
  trajectories starting in `(0, \mathcal{K}_0^f)` converge to `\xi_f > \mathcal{K}_0^f` and exit
  `(0, \mathcal{K}_0^f)`. `frac_invariance_Ioo_N` establishes unconditional invariance on `(0, N)`,
  while `frac_invariance_fracThreshold` and `frac_invariance_fracThreshold_iff` show that
  `(0, \mathcal{K}_0^f)` is positively invariant if and only if `\xi_f \le \mathcal{K}_0^f`. The
  bound `R / (1 + \epsilon R) \le 1` used in `main.tex:460, 490` holds when `\epsilon \ge 1`
  (`fracLyapunovOp_fracPositivityLyapunov_le_of_one_le`, `frac_mittagLeffler_upper_bound`), while
  `fracLyapunovOp_fracPositivityLyapunov_le` proves a finite upper bound valid for all
  `\epsilon \ge 0`.
* In `main.tex:531-536`, for `V(R) = R^2 / 2` one has `V'(R) = R`, so the Caputo quadratic chain
  inequality carries an extra factor of `R(t)`, yielding `-(R(t))^2 \dots \le 0`
  (`fracLyapunovOp_sq_div_two_le`), whereas `-R(t) \dots` is the exact fractional derivative of the
  linear functional `R` (`fracLyapunovOp_linear_eq`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2411_05235

/-! ### 1. Drift Regularity and Algebraic Helpers -/

section DriftHelpers

private lemma contDiffOn_amrDrift_of_pos {N μ γ β ε a b : ℝ}
    (hpole : ∀ x ∈ Icc a b, 0 < 1 + ε * x) :
    ContDiffOn ℝ 1 (amrDrift N μ γ β ε) (Icc a b) := by
  rw [amrDrift_def]
  have hden : ContDiffOn ℝ 1 (fun R : ℝ ↦ 1 + ε * R) (Icc a b) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  have hquot : ContDiffOn ℝ 1 (fun R : ℝ ↦ R / (1 + ε * R)) (Icc a b) :=
    contDiffOn_id.div hden fun x hx ↦ (hpole x hx).ne'
  exact ((contDiffOn_const.mul hquot).mul (contDiffOn_const.sub contDiffOn_id)).sub
    (contDiffOn_const.mul contDiffOn_id)

private lemma exists_lipschitzOn_amrDrift_of_pos {N μ γ β ε a b : ℝ} (hab : a ≤ b)
    (hpole : ∀ x ∈ Icc a b, 0 < 1 + ε * x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |amrDrift N μ γ β ε u - amrDrift N μ γ β ε v| ≤ L * |u - v| :=
  ODE.exists_lipschitzOn_Icc_of_contDiffOn hab (contDiffOn_amrDrift_of_pos hpole)

private lemma continuousOn_amrDrift_comp_of_pos {N μ γ β ε : ℝ} {s : Set ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R s) (hpole : ∀ t ∈ s, 0 < 1 + ε * R t) :
    ContinuousOn (amrDrift N μ γ β ε ∘ R) s := by
  have heq : (amrDrift N μ γ β ε ∘ R) = fun t ↦
      β * (R t / (1 + ε * R t)) * (N - R t) - (γ + μ) * R t := by
    ext t
    exact amrDrift_apply N μ γ β ε (R t)
  rw [heq]
  have hden : ContinuousOn (fun t ↦ 1 + ε * R t) s :=
    continuousOn_const.add (continuousOn_const.mul hR)
  exact ((continuousOn_const.mul (hR.div hden fun t ht ↦ (hpole t ht).ne')).mul
    (continuousOn_const.sub hR)).sub (continuousOn_const.mul hR)

/-- When `N > 0`, `μ > 0`, `γ ≥ 0`, `β > 0`, `ε ≥ 0`, and `1 < fracThreshold N μ γ β`, the
fractional endemic equilibrium `fracEndemicEquilibrium N μ γ β ε` lies strictly in `(0, N)`. -/
theorem fracEndemicEquilibrium_mem_Ioo {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hK : 1 < fracThreshold N μ γ β) :
    fracEndemicEquilibrium N μ γ β ε ∈ Ioo 0 N := by
  rw [fracEndemicEquilibrium_def, ← detEndemicEquilibrium_def]
  rw [fracThreshold_def, ← detThreshold_def] at hK
  exact detEndemicEquilibrium_mem_Ioo hN hμ hγ hβ hε hK

/-- Characterization of `fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β` in terms of `ε`
under standing parameter positivity. -/
theorem fracEndemicEquilibrium_le_fracThreshold_iff {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hε : 0 ≤ ε) :
    fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β ↔
      (β * N - γ - μ) / (β * N) - β / (γ + μ) ≤ ε := by
  have hgm : 0 < γ + μ := by linarith
  have hden : 0 < β + ε * (γ + μ) := by positivity
  have hβN : 0 < β * N := mul_pos hβ hN
  rw [fracEndemicEquilibrium_def, fracThreshold_def, div_le_div_iff₀ hden hgm]
  have hmul : (ε * (β * N) + β * (β * N) / (γ + μ)) * (γ + μ) =
      β * N * (β + ε * (γ + μ)) := by field_simp; ring
  constructor
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hβN, add_mul, div_mul_eq_mul_div]
    exact le_of_mul_le_mul_right (by linarith) hgm
  · intro h
    rw [← hmul]
    refine mul_le_mul_of_nonneg_right ?_ hgm.le
    rw [sub_le_iff_le_add, div_le_iff₀ hβN] at h
    linarith [show (ε + β / (γ + μ)) * (β * N) = ε * (β * N) + β * (β * N) / (γ + μ) by
      rw [add_mul, div_mul_eq_mul_div]]

private lemma amrDrift_eq_mul_sub_fracEndemic {N μ γ β ε R : ℝ}
    (h1 : 1 + ε * R ≠ 0) (h2 : β + ε * (γ + μ) ≠ 0) :
    amrDrift N μ γ β ε R =
      R * ((β + ε * (γ + μ)) / (1 + ε * R)) * (fracEndemicEquilibrium N μ γ β ε - R) := by
  rw [fracEndemicEquilibrium_def, ← detEndemicEquilibrium_def]
  exact amrDrift_eq_mul_sub_endemic h1 h2

private lemma amrDrift_le_neg_sub_mul_of_nonneg {N μ γ β ε r : ℝ}
    (hN : 0 < N) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    amrDrift N μ γ β ε r ≤ -((γ + μ) - β * N) * r := by
  rw [amrDrift_apply]
  have hden : 1 ≤ 1 + ε * r := by linarith [mul_nonneg hε hr]
  have hterm : β * (r / (1 + ε * r)) * (N - r) ≤ β * N * r := by
    rcases le_or_gt r N with hle | hgt
    · have hdiv : r / (1 + ε * r) ≤ r := div_le_self hr hden
      have hNR : 0 ≤ N - r := sub_nonneg.mpr hle
      have h1 : (r / (1 + ε * r)) * (N - r) ≤ r * N :=
        (mul_le_mul_of_nonneg_right hdiv hNR).trans
          (mul_le_mul_of_nonneg_left (by linarith) hr)
      linarith [mul_le_mul_of_nonneg_left h1 hβ]
    · have hnonpos : β * (r / (1 + ε * r)) * (N - r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hβ (div_nonneg hr (by linarith))) (by linarith)
      linarith [mul_nonneg (mul_nonneg hβ hN.le) hr]
  linarith

end DriftHelpers

/-! ### 2. Convex Caputo Lyapunov Functions and Fractional Derivative Inequalities -/

section LyapunovFunctions

/-- Positivity Lyapunov function $V(R) := R - 1 - \ln R$ (`main.tex:452`). -/
def fracPositivityLyapunov (R : ℝ) : ℝ :=
  R - 1 - Real.log R

/-- Definitional unfolding of `fracPositivityLyapunov`. -/
lemma fracPositivityLyapunov_def :
    fracPositivityLyapunov = fun R ↦ R - 1 - Real.log R := by rfl

/-- Pointwise evaluation of `fracPositivityLyapunov`. -/
@[simp, grind =]
lemma fracPositivityLyapunov_apply (R : ℝ) :
    fracPositivityLyapunov R = R - 1 - Real.log R := by rfl

/-- `fracPositivityLyapunov` vanishes at `R = 1`. -/
@[grind =]
lemma fracPositivityLyapunov_one : fracPositivityLyapunov 1 = 0 := by
  simp [fracPositivityLyapunov_apply]

private lemma log_eq_sub_one_iff_of_pos {x : ℝ} (hx : 0 < x) :
    Real.log x = x - 1 ↔ x = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (Real.log_lt_sub_one_of_pos hx hne).ne h,
    fun h ↦ by subst h; simp⟩

/-- Nonnegativity of `fracPositivityLyapunov` on `(0, ∞)`. -/
theorem fracPositivityLyapunov_nonneg {R : ℝ} (hR : 0 < R) :
    0 ≤ fracPositivityLyapunov R := by
  rw [fracPositivityLyapunov_apply]
  linarith [Real.log_le_sub_one_of_pos hR]

/-- On `(0, ∞)`, `fracPositivityLyapunov R = 0` if and only if `R = 1`. -/
theorem fracPositivityLyapunov_eq_zero_iff {R : ℝ} (hR : 0 < R) :
    fracPositivityLyapunov R = 0 ↔ R = 1 := by
  rw [fracPositivityLyapunov_apply, sub_eq_zero, eq_comm, log_eq_sub_one_iff_of_pos hR]

/-- Convexity of `fracPositivityLyapunov` on `Set.Ioi 0`. -/
theorem convexOn_fracPositivityLyapunov :
    ConvexOn ℝ (Ioi 0) fracPositivityLyapunov := by
  have hlin : ConvexOn ℝ (Ioi 0) (fun R : ℝ ↦ R - 1) :=
    (convexOn_id (𝕜 := ℝ) (convex_Ioi (0 : ℝ))).sub (concaveOn_const 1 (convex_Ioi 0))
  exact (hlin.sub strictConcaveOn_log_Ioi.concaveOn).congr fun R _ ↦ by
    simp [fracPositivityLyapunov_apply]

/-- Derivative of `fracPositivityLyapunov` at `R ≠ 0`. -/
theorem hasDerivAt_fracPositivityLyapunov {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt fracPositivityLyapunov (1 - 1 / R) R := by
  rw [fracPositivityLyapunov_def, one_div]
  exact ((hasDerivAt_id R).sub_const 1).sub (Real.hasDerivAt_log hR)

/-- Endemic Volterra–Goh Lyapunov function
$V_{\xi}(R) := R - \xi - \xi \ln(R / \xi)$ for $R \ne 0$ and $V_{\xi}(0) := 1$ (`main.tex:552`). -/
def fracEndemicLyapunov (ξ R : ℝ) : ℝ :=
  if R = 0 then 1 else R - ξ - ξ * Real.log (R / ξ)

/-- Definitional unfolding of `fracEndemicLyapunov`. -/
lemma fracEndemicLyapunov_def (ξ : ℝ) :
    fracEndemicLyapunov ξ = fun R ↦ if R = 0 then 1 else R - ξ - ξ * Real.log (R / ξ) := by rfl

/-- Pointwise evaluation of `fracEndemicLyapunov`. -/
lemma fracEndemicLyapunov_apply (ξ R : ℝ) :
    fracEndemicLyapunov ξ R = if R = 0 then 1 else R - ξ - ξ * Real.log (R / ξ) := by rfl

/-- Boundary value `fracEndemicLyapunov ξ 0 = 1`. -/
@[simp, grind =]
lemma fracEndemicLyapunov_zero (ξ : ℝ) : fracEndemicLyapunov ξ 0 = 1 := by
  simp [fracEndemicLyapunov_apply]

/-- Formula for `fracEndemicLyapunov` away from `R = 0`. -/
lemma fracEndemicLyapunov_of_ne_zero {ξ R : ℝ} (hR : R ≠ 0) :
    fracEndemicLyapunov ξ R = R - ξ - ξ * Real.log (R / ξ) := by
  simp [fracEndemicLyapunov_apply, hR]

/-- `fracEndemicLyapunov ξ` vanishes at `R = ξ` for `ξ ≠ 0`. -/
theorem fracEndemicLyapunov_self {ξ : ℝ} (hξ : ξ ≠ 0) :
    fracEndemicLyapunov ξ ξ = 0 := by
  rw [fracEndemicLyapunov_of_ne_zero hξ, div_self hξ, Real.log_one, mul_zero, sub_self, sub_zero]

/-- Nonnegativity of `fracEndemicLyapunov ξ` on `[0, ∞)` when `ξ > 0`. -/
theorem fracEndemicLyapunov_nonneg {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 ≤ R) :
    0 ≤ fracEndemicLyapunov ξ R := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  · rw [fracEndemicLyapunov_of_ne_zero hR_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hR_pos hξ)
    have hmul : ξ * Real.log (R / ξ) ≤ ξ * (R / ξ - 1) :=
      mul_le_mul_of_nonneg_left hlog hξ.le
    have hrew : ξ * (R / ξ - 1) = R - ξ := by field_simp
    linarith

/-- On `[0, ∞)` with `ξ > 0`, `fracEndemicLyapunov ξ R = 0` if and only if `R = ξ`. -/
theorem fracEndemicLyapunov_eq_zero_iff {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 ≤ R) :
    fracEndemicLyapunov ξ R = 0 ↔ R = ξ := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [hξ.ne]
  · rw [fracEndemicLyapunov_of_ne_zero hR_pos.ne']
    have hrew : R - ξ - ξ * Real.log (R / ξ) = ξ * ((R / ξ - 1) - Real.log (R / ξ)) := by
      field_simp
    rw [hrew, mul_eq_zero_iff_left hξ.ne', sub_eq_zero, eq_comm,
      log_eq_sub_one_iff_of_pos (div_pos hR_pos hξ), div_eq_one_iff_eq hξ.ne']

/-- Convexity of `fracEndemicLyapunov ξ` on `Set.Ioi 0` for `ξ > 0`. -/
theorem convexOn_fracEndemicLyapunov {ξ : ℝ} (hξ : 0 < ξ) :
    ConvexOn ℝ (Ioi 0) (fracEndemicLyapunov ξ) := by
  have hlin : ConvexOn ℝ (Ioi 0) (fun R : ℝ ↦ R - ξ + ξ * Real.log ξ) :=
    ((convexOn_id (𝕜 := ℝ) (convex_Ioi (0 : ℝ))).add_const
      (-ξ + ξ * Real.log ξ)).congr fun R _ ↦ by dsimp; ring
  have hlog : ConvexOn ℝ (Ioi 0) (fun R : ℝ ↦ -(ξ * Real.log R)) :=
    (strictConcaveOn_log_Ioi.concaveOn.neg.smul hξ.le).congr fun R _ ↦ by simp
  refine (hlin.add hlog).congr fun R hR ↦ ?_
  have hR_pos : 0 < R := hR
  rw [fracEndemicLyapunov_of_ne_zero hR_pos.ne', Real.log_div hR_pos.ne' hξ.ne']
  dsimp; ring

/-- Derivative of `fracEndemicLyapunov ξ` at `R > 0` for `ξ > 0`. -/
theorem hasDerivAt_fracEndemicLyapunov {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R) :
    HasDerivAt (fracEndemicLyapunov ξ) (1 - ξ / R) R := by
  have heq : fracEndemicLyapunov ξ =ᶠ[𝓝 R] fun u ↦ u - ξ - ξ * (Real.log u - Real.log ξ) := by
    filter_upwards [Ioi_mem_nhds hR] with u hu
    have hu_pos : 0 < u := hu
    rw [fracEndemicLyapunov_of_ne_zero hu_pos.ne', Real.log_div hu_pos.ne' hξ.ne']
  have hd : HasDerivAt (fun u : ℝ ↦ u - ξ - ξ * (Real.log u - Real.log ξ)) (1 - ξ / R) R := by
    have hp := ((hasDerivAt_id R).sub_const ξ).sub
      (((Real.hasDerivAt_log hR.ne').sub_const (Real.log ξ)).const_mul ξ)
    exact hp.congr_deriv (by field_simp)
  exact hd.congr_of_eventuallyEq heq

private lemma riemannLiouvilleIntegrable_deriv_comp_of_solvesCaputoIVPOn
    {α N μ γ β ε R₀ T t : ℝ} {R V V' : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s) (ht : t ∈ Ioo 0 T)
    (hVR_c1 : ContDiffOn ℝ 1 (V ∘ R) (Ioo 0 T))
    (hV'_cont : ContinuousOn (V' ∘ R) (Icc 0 t))
    (hV'_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt V (V' (R s)) (R s)) :
    RiemannLiouvilleIntegrable (1 - α) 0 (deriv (V ∘ R)) t := by
  obtain ⟨hR_c1, hR_bd, _, _⟩ :=
    contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn
  obtain ⟨K, hK, hK_bd⟩ := hR_bd t ht
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hV'_cont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hder_cont : ContinuousOn (deriv (V ∘ R)) (Ioo 0 t) :=
    (hVR_c1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).mono
      (Ioo_subset_Ioo_right ht.2.le) |>.congr fun s hs ↦
        (derivWithin_of_isOpen isOpen_Ioo ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hder_bd : ∀ s ∈ Ioo 0 t, |deriv (V ∘ R) s| ≤ (M * K) * s ^ (α - 1) := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hdR : HasDerivAt R (deriv R s) s :=
      ((hR_c1 s hsT).contDiffAt (isOpen_Ioo.mem_nhds hsT)).differentiableAt one_ne_zero
        |>.hasDerivAt
    have hdVR : HasDerivAt (V ∘ R) (V' (R s) * deriv R s) s := (hV'_deriv s hs).comp s hdR
    rw [hdVR.deriv, abs_mul]
    have hV'_le : |V' (R s)| ≤ M :=
      (Real.norm_eq_abs _ ▸ hM₀ s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)
    calc |V' (R s)| * |deriv R s| ≤ M * (K * s ^ (α - 1)) :=
          mul_le_mul hV'_le (hK_bd s hs) (abs_nonneg _) hM
      _ = (M * K) * s ^ (α - 1) := by ring
  exact riemannLiouvilleIntegrable_of_abs_le_rpow hα0 hα1 ht.1.le (mul_nonneg hM hK) hder_cont
    hder_bd

private lemma fracLyapunovOp_fracPositivityLyapunov_le_mul_amrDrift
    {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_pos : ∀ s ∈ Ico 0 T, 0 < R s) (ht : t ∈ Ioo 0 T) :
    fracLyapunovOp α (fracPositivityLyapunov ∘ R) t ≤
      (1 - 1 / R t) * amrDrift N μ γ β ε (R t) := by
  have hcc : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hRt_pos : 0 < R t := hR_pos t ⟨ht.1.le, ht.2⟩
  have hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s := fun s hs ↦ (hR_pos s hs).le
  obtain ⟨hR_c1, _, hR_rl, hR_cap⟩ :=
    contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn
  have hVR_cont : ContinuousOn (fracPositivityLyapunov ∘ R) (Icc 0 t) :=
    ((hsol.continuousOn.mono hcc).sub continuousOn_const).sub
      (Real.continuousOn_log.comp (hsol.continuousOn.mono hcc)
        fun s hs ↦ (hR_pos s (hcc hs)).ne')
  have hVR_c1 : ContDiffOn ℝ 1 (fracPositivityLyapunov ∘ R) (Ioo 0 T) :=
    (((hR_c1.sub contDiffOn_const).sub
      (Real.contDiffOn_log.comp hR_c1 fun s hs ↦ (hR_pos s (Ioo_subset_Ico_self hs)).ne'))).congr
      fun _ _ ↦ rfl
  have hV'_cont : ContinuousOn ((fun r : ℝ ↦ 1 - 1 / r) ∘ R) (Icc 0 t) :=
    continuousOn_const.sub (continuousOn_const.div (hsol.continuousOn.mono hcc)
      fun s hs ↦ (hR_pos s (hcc hs)).ne')
  have hVR_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv (fracPositivityLyapunov ∘ R)) t :=
    riemannLiouvilleIntegrable_deriv_comp_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn ht hVR_c1
      hV'_cont fun s hs ↦ hasDerivAt_fracPositivityLyapunov
        (hR_pos s ⟨hs.1.le, hs.2.trans ht.2⟩).ne'
  have hchain := caputoDeriv_comp_convex_le_of_open hα0 hα1 ht (hsol.continuousOn.mono hcc) hR_c1
    (hR_rl t ht) (fun s hs ↦ hR_pos s (hcc hs)) convexOn_fracPositivityLyapunov hVR_cont hVR_c1
    hVR_rl (hasDerivAt_fracPositivityLyapunov hRt_pos.ne')
  rw [fracLyapunovOp_apply, ← hR_cap t ht]
  exact hchain

/-- Uniform Caputo Lyapunov bound for `fracPositivityLyapunov` valid for all `ε ≥ 0` along any
positive Volterra–Caputo solution of the fractional AMR equation (`0 < α < 1`):
`fracLyapunovOp α (fracPositivityLyapunov ∘ R) t ≤ β * ((N - 1) / 2) ^ 2 + γ + μ`. -/
theorem fracLyapunovOp_fracPositivityLyapunov_le {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγμ : 0 ≤ γ + μ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_pos : ∀ s ∈ Ico 0 T, 0 < R s) (ht : t ∈ Ioo 0 T) :
    fracLyapunovOp α (fracPositivityLyapunov ∘ R) t ≤ β * ((N - 1) / 2) ^ 2 + γ + μ := by
  have hRt_pos : 0 < R t := hR_pos t ⟨ht.1.le, ht.2⟩
  refine (fracLyapunovOp_fracPositivityLyapunov_le_mul_amrDrift hα0 hα1 hε hsol hR_pos ht).trans
    ?_
  rw [amrDrift_apply]
  have hden : 1 ≤ 1 + ε * R t := by linarith [mul_nonneg hε hRt_pos.le]
  have hrew : (1 - 1 / R t) * (β * (R t / (1 + ε * R t)) * (N - R t) - (γ + μ) * R t) =
      β * (((R t - 1) * (N - R t)) / (1 + ε * R t)) - (γ + μ) * R t + (γ + μ) := by
    field_simp [hRt_pos.ne']; ring
  rw [hrew]
  have hquad : (R t - 1) * (N - R t) ≤ ((N - 1) / 2) ^ 2 := by
    nlinarith [sq_nonneg (R t - (N + 1) / 2)]
  have hdiv : ((R t - 1) * (N - R t)) / (1 + ε * R t) ≤ ((N - 1) / 2) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((N - 1) / 2), mul_nonneg hε hRt_pos.le]
  nlinarith [mul_le_mul_of_nonneg_left hdiv hβ, mul_nonneg hγμ hRt_pos.le]

/-- Verbatim Caputo Lyapunov bound for `fracPositivityLyapunov` when `1 ≤ ε` (`main.tex:458-461`):
`fracLyapunovOp α (fracPositivityLyapunov ∘ R) t ≤ β * N + β + γ + μ`. -/
theorem fracLyapunovOp_fracPositivityLyapunov_le_of_one_le {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hγμ : 0 ≤ γ + μ) (hβ : 0 ≤ β) (hε : 1 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_pos : ∀ s ∈ Ico 0 T, 0 < R s) (ht : t ∈ Ioo 0 T) :
    fracLyapunovOp α (fracPositivityLyapunov ∘ R) t ≤ β * N + β + γ + μ := by
  have hRt_pos : 0 < R t := hR_pos t ⟨ht.1.le, ht.2⟩
  have hε0 : 0 ≤ ε := by linarith
  refine (fracLyapunovOp_fracPositivityLyapunov_le_mul_amrDrift hα0 hα1 hε0 hsol hR_pos ht).trans
    ?_
  rw [amrDrift_apply]
  have hden_pos : 0 < 1 + ε * R t := by linarith [mul_nonneg hε0 hRt_pos.le]
  have hrew : (1 - 1 / R t) * (β * (R t / (1 + ε * R t)) * (N - R t) - (γ + μ) * R t) =
      β * (((R t - 1) * (N - R t)) / (1 + ε * R t)) - (γ + μ) * R t + (γ + μ) := by
    field_simp [hRt_pos.ne']; ring
  rw [hrew]
  have hdiv : ((R t - 1) * (N - R t)) / (1 + ε * R t) ≤ N + 1 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [mul_le_mul_of_nonneg_right hε hRt_pos.le]
  nlinarith [mul_le_mul_of_nonneg_left hdiv hβ, mul_nonneg hγμ hRt_pos.le]

/-- Quadratic Caputo Lyapunov inequality for $V(R) = R^2 / 2$ when `fracThreshold N μ γ β < 1`
(`main.tex:525-537`):
`fracLyapunovOp α (fun s ↦ (R s) ^ 2 / 2) t ≤
  -(R t) ^ 2 * ((β + ε * (γ + μ)) / (1 + ε * R t)) * (|ξ_f| + R t)`. -/
theorem fracLyapunovOp_sq_div_two_le {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hden_ne : β + ε * (γ + μ) ≠ 0) (hK : fracThreshold N μ γ β < 1)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s) (ht : t ∈ Ioo 0 T) :
    fracLyapunovOp α (fun s ↦ (R s) ^ 2 / 2) t ≤
      -(R t) ^ 2 * ((β + ε * (γ + μ)) / (1 + ε * R t)) *
        (|fracEndemicEquilibrium N μ γ β ε| + R t) := by
  have hcc : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hRt_nn : 0 ≤ R t := hR_nn t ⟨ht.1.le, ht.2⟩
  obtain ⟨hR_c1, _, hR_rl, hR_cap⟩ :=
    contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn
  have hVR_c1 : ContDiffOn ℝ 1 ((fun r : ℝ ↦ (r - 0) ^ 2) ∘ R) (Ioo 0 T) :=
    (hR_c1.sub contDiffOn_const).pow 2
  have hVR_rl :
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv (fun s ↦ (R s - 0) ^ 2)) t :=
    riemannLiouvilleIntegrable_deriv_comp_of_solvesCaputoIVPOn (V' := fun r : ℝ ↦ 2 * r)
      hα0 hα1 hε hsol hR_nn ht hVR_c1
      ((continuousOn_const (c := (2 : ℝ))).mul (hsol.continuousOn.mono hcc)) fun s _ ↦
        (((hasDerivAt_id' (R s)).sub_const 0).pow 2).congr_deriv (by simp)
  have hsq := caputoDeriv_sub_sq_le_of_open hα0 hα1 ht (hsol.continuousOn.mono hcc) hR_c1
    (hR_rl t ht) 0 hVR_rl
  have hhalf : fracLyapunovOp α (fun s ↦ (R s) ^ 2 / 2) t =
      (1 / 2 : ℝ) * caputoDeriv α 0 (fun s ↦ (R s - 0) ^ 2) t := by
    rw [fracLyapunovOp_apply, caputoDeriv_def, caputoDeriv_def, ← smul_eq_mul,
      ← riemannLiouvilleIntegral_const_smul]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    simp only [sub_zero, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
    rw [deriv_mul_const_field]
    ring
  have hcap := hR_cap t ht
  have hpole : 1 + ε * R t ≠ 0 := by linarith [mul_nonneg hε hRt_nn]
  have hgm : 0 < γ + μ := by linarith
  have hβN : β * N < γ + μ := by rwa [fracThreshold_def, div_lt_one hgm] at hK
  have hden_pos : 0 < β + ε * (γ + μ) :=
    lt_of_le_of_ne (by positivity) hden_ne.symm
  have hξ_neg : fracEndemicEquilibrium N μ γ β ε < 0 := by
    rw [fracEndemicEquilibrium_def]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  rw [hhalf]
  rw [hcap, sub_zero, mul_assoc] at hsq
  have h1 : (1 / 2 : ℝ) * caputoDeriv α 0 (fun s ↦ (R s - 0) ^ 2) t ≤
      R t * amrDrift N μ γ β ε (R t) := by linarith
  refine h1.trans_eq ?_
  rw [amrDrift_eq_mul_sub_fracEndemic hpole hden_ne, abs_of_neg hξ_neg]
  ring

/-- Exact linear Caputo derivative formula when `fracThreshold N μ γ β < 1` (`main.tex:532-536`):
`fracLyapunovOp α R t = -R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) * (|ξ_f| + R t)`. -/
theorem fracLyapunovOp_linear_eq {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hden_ne : β + ε * (γ + μ) ≠ 0) (hK : fracThreshold N μ γ β < 1)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s) (ht : t ∈ Ioo 0 T) :
    fracLyapunovOp α R t =
      -R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) *
        (|fracEndemicEquilibrium N μ γ β ε| + R t) := by
  have hcap := caputoDeriv_eq_amrDrift_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn ht
  have hpole : 1 + ε * R t ≠ 0 := by linarith [mul_nonneg hε (hR_nn t ⟨ht.1.le, ht.2⟩)]
  have hgm : 0 < γ + μ := by linarith
  have hβN : β * N < γ + μ := by rwa [fracThreshold_def, div_lt_one hgm] at hK
  have hden_pos : 0 < β + ε * (γ + μ) := lt_of_le_of_ne (by positivity) hden_ne.symm
  have hξ_neg : fracEndemicEquilibrium N μ γ β ε < 0 := by
    rw [fracEndemicEquilibrium_def]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  rw [fracLyapunovOp_apply, hcap, amrDrift_eq_mul_sub_fracEndemic hpole hden_ne, abs_of_neg hξ_neg]
  ring

/-- Endemic Volterra–Goh Caputo Lyapunov inequality (`main.tex:558-564`): when `1 < fracThreshold`,
along any positive Volterra–Caputo solution `R` of the fractional AMR equation,
`fracLyapunovOp α (fracEndemicLyapunov ξ_f ∘ R) t ≤
  -(R t - ξ_f) ^ 2 * (β + ε * (γ + μ)) / (1 + ε * R t)`. -/
theorem fracLyapunovOp_fracEndemicLyapunov_le {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_pos : ∀ s ∈ Ico 0 T, 0 < R s) (ht : t ∈ Ioo 0 T) :
    fracLyapunovOp α (fracEndemicLyapunov (fracEndemicEquilibrium N μ γ β ε) ∘ R) t ≤
      -(R t - fracEndemicEquilibrium N μ γ β ε) ^ 2 * (β + ε * (γ + μ)) / (1 + ε * R t) := by
  let ξ_f : ℝ := fracEndemicEquilibrium N μ γ β ε
  have hξ_mem : ξ_f ∈ Ioo 0 N := fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ hε hK
  have hξ_pos : 0 < ξ_f := hξ_mem.1
  have hcc : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hRt_pos : 0 < R t := hR_pos t ⟨ht.1.le, ht.2⟩
  have hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s := fun s hs ↦ (hR_pos s hs).le
  obtain ⟨hR_c1, _, hR_rl, hR_cap⟩ :=
    contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn
  have hVR_cont : ContinuousOn (fracEndemicLyapunov ξ_f ∘ R) (Icc 0 t) := by
    have hlog_cont : ContinuousOn (fun s ↦ R s - ξ_f - ξ_f * Real.log (R s / ξ_f)) (Icc 0 t) :=
      ((hsol.continuousOn.mono hcc).sub continuousOn_const).sub
        (continuousOn_const.mul (Real.continuousOn_log.comp
          ((hsol.continuousOn.mono hcc).div_const ξ_f) fun s hs ↦
            div_ne_zero (hR_pos s (hcc hs)).ne' hξ_pos.ne'))
    exact hlog_cont.congr fun s hs ↦ fracEndemicLyapunov_of_ne_zero (hR_pos s (hcc hs)).ne'
  have hVR_c1 : ContDiffOn ℝ 1 (fracEndemicLyapunov ξ_f ∘ R) (Ioo 0 T) := by
    have hlog_c1 : ContDiffOn ℝ 1
        (fun s ↦ R s - ξ_f - ξ_f * Real.log (R s / ξ_f)) (Ioo 0 T) :=
      (hR_c1.sub contDiffOn_const).sub
        (contDiffOn_const.mul (Real.contDiffOn_log.comp (hR_c1.div_const ξ_f) fun s hs ↦
          div_ne_zero (hR_pos s (Ioo_subset_Ico_self hs)).ne' hξ_pos.ne'))
    exact hlog_c1.congr fun s hs ↦
      fracEndemicLyapunov_of_ne_zero (hR_pos s (Ioo_subset_Ico_self hs)).ne'
  have hV'_cont : ContinuousOn ((fun r : ℝ ↦ 1 - ξ_f / r) ∘ R) (Icc 0 t) :=
    continuousOn_const.sub (continuousOn_const.div (hsol.continuousOn.mono hcc)
      fun s hs ↦ (hR_pos s (hcc hs)).ne')
  have hVR_rl :
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv (fracEndemicLyapunov ξ_f ∘ R)) t :=
    riemannLiouvilleIntegrable_deriv_comp_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn ht hVR_c1
      hV'_cont fun s hs ↦ hasDerivAt_fracEndemicLyapunov hξ_pos
        (hR_pos s ⟨hs.1.le, hs.2.trans ht.2⟩)
  have hchain := caputoDeriv_comp_convex_le_of_open hα0 hα1 ht (hsol.continuousOn.mono hcc) hR_c1
    (hR_rl t ht) (fun s hs ↦ hR_pos s (hcc hs)) (convexOn_fracEndemicLyapunov hξ_pos) hVR_cont
    hVR_c1 hVR_rl (hasDerivAt_fracEndemicLyapunov hξ_pos hRt_pos)
  have hpole : 1 + ε * R t ≠ 0 := by linarith [mul_nonneg hε hRt_pos.le]
  have hden_ne : β + ε * (γ + μ) ≠ 0 := by positivity
  rw [fracLyapunovOp_apply]
  refine hchain.trans_eq ?_
  rw [hR_cap t ht, amrDrift_eq_mul_sub_fracEndemic hpole hden_ne]
  change (1 - ξ_f / R t) * (R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) * (ξ_f - R t)) =
    -(R t - ξ_f) ^ 2 * (β + ε * (γ + μ)) / (1 + ε * R t)
  field_simp [hRt_pos.ne', hpole]
  ring

end LyapunovFunctions

/-! ### 3. Global Existence, Uniqueness, and Positive Invariance -/

section Invariance

/-- Unconditional global existence, uniqueness, and positive invariance of `(0, N)` for the
Caputo fractional AMR equation (`0 < α ≤ 1`): for every `R₀ ∈ (0, N)`, there exists a global
`ODE.SolvesCaputoIVP` trajectory remaining in `(0, N)` on `[0, ∞)`, and every global solution
starting at `R₀` agrees with it on `[0, ∞)`. -/
theorem frac_invariance_Ioo_N {α N μ γ β ε R₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hR₀ : R₀ ∈ Ioo 0 N) :
    ∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R ∧
      (∀ t ∈ Ici 0, R t ∈ Ioo 0 N) ∧
      ∀ y : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ y → EqOn y R (Ici 0) := by
  obtain ⟨L, _, hlip⟩ := exists_lipschitzOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ)
    (β := β) (ε := ε) hN.le fun x hx ↦ by linarith [mul_nonneg hε hx.1]
  have hb0 : 0 ≤ amrDrift N μ γ β ε 0 := by rw [amrDrift_zero]
  have hbN : amrDrift N μ γ β ε N ≤ 0 := by
    rw [amrDrift_at_N]
    have : 0 ≤ (γ + μ) * N := mul_nonneg (by linarith [hμ, hγ]) hN.le
    linarith
  exact ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn hα0 hα1 hN hlip hb0 hbN hR₀

/-- Sharp global existence, uniqueness, and positive invariance of `(0, fracThreshold N μ γ β)`
when `fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β` (`0 < α ≤ 1`, `0 < β`). -/
theorem frac_invariance_fracThreshold {α N μ γ β ε R₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hξ : fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β)
    (hR₀ : R₀ ∈ Ioo 0 (fracThreshold N μ γ β)) :
    ∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R ∧
      (∀ t ∈ Ici 0, R t ∈ Ioo 0 (fracThreshold N μ γ β)) ∧
      ∀ y : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ y → EqOn y R (Ici 0) := by
  let K : ℝ := fracThreshold N μ γ β
  have hgm : 0 < γ + μ := by linarith
  have hK_pos : 0 < K := by
    dsimp [K]
    rw [fracThreshold_def]
    exact div_pos (mul_pos hβ hN) hgm
  obtain ⟨L, _, hlip⟩ := exists_lipschitzOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ)
    (β := β) (ε := ε) hK_pos.le fun x hx ↦ by linarith [mul_nonneg hε hx.1]
  have hb0 : 0 ≤ amrDrift N μ γ β ε 0 := by rw [amrDrift_zero]
  have hbK : amrDrift N μ γ β ε K ≤ 0 := by
    have hpole : 0 < 1 + ε * K := by linarith [mul_nonneg hε hK_pos.le]
    have hden : 0 < β + ε * (γ + μ) := by positivity
    rw [amrDrift_eq_mul_sub_fracEndemic hpole.ne' hden.ne']
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hK_pos.le (div_nonneg hden.le hpole.le)) (sub_nonpos.mpr hξ)
  exact ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn hα0 hα1 hK_pos hlip hb0 hbK hR₀

/-- Mittag-Leffler upper comparison bound (`main.tex:496`): when `1 ≤ ε` (or more generally
`N * (1 - ε) ^ 2 ≤ 4`), every nonnegative Volterra–Caputo solution `R` of the fractional AMR
equation satisfies `R t ≤ (R₀ - K_0^f) * E_α(-(γ + μ) t^α) + K_0^f` for all `t ≥ 0`. -/
theorem frac_mittagLeffler_upper_bound {α N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε0 : 0 ≤ ε) (hε_quad : 1 ≤ ε ∨ N * (1 - ε) ^ 2 ≤ 4)
    (hsol : ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R)
    (hR_nn : ∀ t ∈ Ici 0, 0 ≤ R t) {t : ℝ} (ht : t ∈ Ici 0) :
    R t ≤ (R₀ - fracThreshold N μ γ β) *
        Real.mittagLefflerOne α (-(γ + μ) * t ^ α) + fracThreshold N μ γ β := by
  have hgm : 0 < γ + μ := by linarith [hμ, hγ]
  have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ R) (Ici 0) :=
    continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun s hs ↦
      by linarith [mul_nonneg hε0 (hR_nn s hs)]
  have hlin : ∀ s ∈ Ici 0,
      amrDrift N μ γ β ε (R s) ≤ -(γ + μ) * (R s - fracThreshold N μ γ β) := by
    intro s hs
    have hrs : 0 ≤ R s := hR_nn s hs
    have hpole : 0 < 1 + ε * R s := by linarith [mul_nonneg hε0 hrs]
    have hnum_le : R s * (N - R s) ≤ N * (1 + ε * R s) := by
      rcases hε_quad with h1 | h4
      · nlinarith [hN, sq_nonneg (R s), mul_le_mul_of_nonneg_right h1 hrs]
      · nlinarith [hN, sq_nonneg (2 * R s - N * (1 - ε))]
    have hfrac_le : β * (R s / (1 + ε * R s)) * (N - R s) ≤ β * N := by
      have hdiv : (R s * (N - R s)) / (1 + ε * R s) ≤ N :=
        (div_le_iff₀ hpole).mpr hnum_le
      have heq : β * (R s / (1 + ε * R s)) * (N - R s) =
          β * ((R s * (N - R s)) / (1 + ε * R s)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdiv hβ
    have hrhs : -(γ + μ) * (R s - fracThreshold N μ γ β) = β * N - (γ + μ) * R s := by
      rw [fracThreshold_def]; field_simp; ring
    rw [amrDrift_apply, hrhs]
    linarith
  have hcmp := hsol.sub_le_mul_mittagLefflerOne hα0 hα1 hfx hlin ht
  linarith

end Invariance

/-! ### 4. Extinction and Persistence -/

section ExtinctionAndPersistence

/-- Global extinction on `(0, N)`: when `fracThreshold N μ γ β < 1`, every global
Volterra–Caputo trajectory starting at `R₀ ∈ (0, N)` converges to `0` as `t → ∞`. -/
theorem frac_extinction_Ioo_N {α N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1) (hR₀ : R₀ ∈ Ioo 0 N)
    (hsol : ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R) :
    Tendsto R atTop (𝓝 0) := by
  obtain ⟨R_inv, _, hmem_inv, huniq⟩ := frac_invariance_Ioo_N hα0 hα1 hN hμ hγ hε hR₀
  have hR_ioo : ∀ t ∈ Ici 0, R t ∈ Ioo 0 N := fun t ht ↦
    (huniq R hsol ht).symm ▸ hmem_inv t ht
  have hgm : 0 < γ + μ := by linarith
  have hβN : β * N < γ + μ := by rwa [fracThreshold_def, div_lt_one hgm] at hK
  let c : ℝ := (γ + μ) - β * N
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ R) (Ici 0) :=
    continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun t ht ↦
      by linarith [mul_nonneg hε (hR_ioo t ht).1.le]
  have hupper : ∀ t ∈ Ici 0, R t ≤ R₀ * Real.mittagLefflerOne α (-c * t ^ α) := by
    intro t ht
    have hcmp := hsol.sub_le_mul_mittagLefflerOne (w := -c) (ξ := 0) hα0 hα1 hfx
      (fun s hs ↦ by
        simpa [c, sub_zero] using
          amrDrift_le_neg_sub_mul_of_nonneg hN hβ hε (hR_ioo s hs).1.le) ht
    linarith
  have htend_ml : Tendsto (fun t : ℝ ↦ R₀ * Real.mittagLefflerOne α (-c * t ^ α))
      atTop (𝓝 0) := by
    simpa using (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hc_pos).const_mul R₀
  refine squeeze_zero' ?_ ?_ htend_ml
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hR_ioo t ht).1.le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hupper t ht

/-- Global extinction on `(0, fracThreshold N μ γ β)` (`main.tex:517-520`): when `0 < β` and
`fracThreshold N μ γ β < 1`, every global Volterra–Caputo trajectory starting at
`R₀ ∈ (0, fracThreshold N μ γ β)` converges to `0` as `t → ∞`. -/
theorem frac_extinction {α N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1)
    (hR₀ : R₀ ∈ Ioo 0 (fracThreshold N μ γ β))
    (hsol : ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R) :
    Tendsto R atTop (𝓝 0) := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : β * N < γ + μ := by rwa [fracThreshold_def, div_lt_one hgm] at hK
  have hξ_le : fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β := by
    rw [fracEndemicEquilibrium_def, fracThreshold_def]
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      (div_pos (mul_pos hβ hN) hgm).le
  obtain ⟨R_inv, _, hmem_inv, huniq⟩ :=
    frac_invariance_fracThreshold hα0 hα1 hN hμ hγ hβ hε hξ_le hR₀
  have hR_pos : ∀ t ∈ Ici 0, 0 ≤ R t := fun t ht ↦
    ((huniq R hsol ht).symm ▸ (hmem_inv t ht).1).le
  let c : ℝ := (γ + μ) - β * N
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ R) (Ici 0) :=
    continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun t ht ↦
      by linarith [mul_nonneg hε (hR_pos t ht)]
  have hupper : ∀ t ∈ Ici 0, R t ≤ R₀ * Real.mittagLefflerOne α (-c * t ^ α) := by
    intro t ht
    have hcmp := hsol.sub_le_mul_mittagLefflerOne (w := -c) (ξ := 0) hα0 hα1 hfx
      (fun s hs ↦ by
        simpa [c, sub_zero] using
          amrDrift_le_neg_sub_mul_of_nonneg hN hβ.le hε (hR_pos s hs)) ht
    linarith
  have htend_ml : Tendsto (fun t : ℝ ↦ R₀ * Real.mittagLefflerOne α (-c * t ^ α))
      atTop (𝓝 0) := by
    simpa using (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hc_pos).const_mul R₀
  refine squeeze_zero' ?_ ?_ htend_ml
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hR_pos t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hupper t ht

private lemma existsUnique_and_tendsto_endemic_of_pos {α N μ γ β ε R₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β) (hR₀ : 0 < R₀) :
    (∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R ∧
      ∀ y : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ y → EqOn y R (Ici 0)) ∧
    ∀ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R →
      (∀ t ∈ Ici 0,
        |R t - fracEndemicEquilibrium N μ γ β ε| ≤ |R₀ - fracEndemicEquilibrium N μ γ β ε|) ∧
      Tendsto R atTop (𝓝 (fracEndemicEquilibrium N μ γ β ε)) := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : γ + μ < β * N := by rwa [fracThreshold_def, one_lt_div hgm] at hK
  have hβ_pos : 0 < β := pos_of_mul_pos_left (hgm.trans hβN) hN.le
  let ξ_f : ℝ := fracEndemicEquilibrium N μ γ β ε
  have hξ_pos : 0 < ξ_f := (fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ_pos hε hK).1
  have hden : 0 < β + ε * (γ + μ) := by positivity
  have hbξ : amrDrift N μ γ β ε ξ_f = 0 := by
    have hpole : 1 + ε * ξ_f ≠ 0 := by linarith [mul_nonneg hε hξ_pos.le]
    rw [amrDrift_eq_mul_sub_fracEndemic hpole hden.ne', sub_self, mul_zero]
  let a : ℝ := min (R₀ / 2) (ξ_f / 2)
  let b : ℝ := max (2 * R₀) (2 * ξ_f)
  have ha_pos : 0 < a := lt_min (by linarith) (by linarith)
  have ha_lt_ξ : a < ξ_f := (min_le_right _ _).trans_lt (by linarith)
  have hξ_lt_b : ξ_f < b := (by linarith : ξ_f < 2 * ξ_f).trans_le (le_max_right _ _)
  have hab : a < b := ha_lt_ξ.trans hξ_lt_b
  have hR₀_ab : R₀ ∈ Ioo a b :=
    ⟨(min_le_left _ _).trans_lt (by linarith),
      (by linarith : R₀ < 2 * R₀).trans_le (le_max_left _ _)⟩
  obtain ⟨L_ab, _, hlip_ab⟩ := exists_lipschitzOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ)
    (β := β) (ε := ε) hab.le fun x hx ↦ by linarith [mul_nonneg hε (ha_pos.le.trans hx.1)]
  have hba : 0 ≤ amrDrift N μ γ β ε a := by
    have hpole : 0 < 1 + ε * a := by linarith [mul_nonneg hε ha_pos.le]
    rw [amrDrift_eq_mul_sub_fracEndemic hpole.ne' hden.ne']
    exact mul_nonneg (mul_nonneg ha_pos.le (div_nonneg hden.le hpole.le))
      (sub_nonneg.mpr ha_lt_ξ.le)
  have hbb : amrDrift N μ γ β ε b ≤ 0 := by
    have hpole : 0 < 1 + ε * b := by linarith [mul_nonneg hε (ha_pos.trans hab).le]
    rw [amrDrift_eq_mul_sub_fracEndemic hpole.ne' hden.ne']
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (ha_pos.trans hab).le (div_nonneg hden.le hpole.le))
      (sub_nonpos.mpr hξ_lt_b.le)
  obtain ⟨R_ex, hR_ex, _, huniq_ab⟩ :=
    ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn hα0 hα1 hab hlip_ab hba hbb hR₀_ab
  refine ⟨⟨R_ex, hR_ex, huniq_ab⟩, fun R hsol ↦ ?_⟩
  rcases lt_trichotomy R₀ ξ_f with hlt | rfl | hgt
  · have hsub_ioo : ∀ t ∈ Ici 0, R t ∈ Ioo (R₀ / 2) ξ_f := fun t ht ↦ by
      have hc1 := contDiffOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ) (β := β) (ε := ε)
        (a := R₀ / 2) (b := ξ_f)
        fun x hx ↦ by linarith [mul_nonneg hε (by linarith [hx.1] : 0 ≤ x)]
      have hbl : 0 ≤ amrDrift N μ γ β ε (R₀ / 2) := by
        have hp : 0 < 1 + ε * (R₀ / 2) := by positivity
        rw [amrDrift_eq_mul_sub_fracEndemic hp.ne' hden.ne']
        exact mul_nonneg (mul_nonneg (by linarith) (div_nonneg hden.le hp.le)) (by linarith)
      exact hsol.mem_Ioo_of_contDiffOn hα0 hα1 (by linarith) hc1 hbl hbξ.le
        ⟨by linarith, hlt⟩ ht
    let c₁ : ℝ := (R₀ / 2) * (β + ε * (γ + μ)) / (1 + ε * ξ_f)
    have hpξ : 0 < 1 + ε * ξ_f := by positivity
    have hc₁_pos : 0 < c₁ := div_pos (mul_pos (by linarith) hden) hpξ
    have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ R) (Ici 0) :=
      continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun t ht ↦
        by linarith [mul_nonneg hε (by linarith [(hsub_ioo t ht).1] : 0 ≤ R t)]
    have hge : ∀ t ∈ Ici 0, -c₁ * (R t - ξ_f) ≤ amrDrift N μ γ β ε (R t) := by
      intro t ht
      have hmem := hsub_ioo t ht
      have hp_t : 0 < 1 + ε * R t :=
        by linarith [mul_nonneg hε (by linarith [hmem.1] : 0 ≤ R t)]
      rw [amrDrift_eq_mul_sub_fracEndemic hp_t.ne' hden.ne']
      change -c₁ * (R t - ξ_f) ≤ R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) * (ξ_f - R t)
      have hk_ge : c₁ ≤ R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) := by
        dsimp [c₁]
        rw [mul_div_assoc', div_le_div_iff₀ hpξ hp_t]
        refine mul_le_mul (mul_le_mul_of_nonneg_right hmem.1.le hden.le) ?_ hp_t.le
          (mul_nonneg (by linarith [hmem.1]) hden.le)
        linarith [mul_le_mul_of_nonneg_left hmem.2.le hε]
      have hpos_diff : 0 ≤ ξ_f - R t := sub_nonneg.mpr hmem.2.le
      linarith [mul_le_mul_of_nonneg_right hk_ge hpos_diff]
    have hlow : ∀ t ∈ Ici 0,
        (R₀ - ξ_f) * Real.mittagLefflerOne α (-c₁ * t ^ α) ≤ R t - ξ_f :=
      fun t ht ↦ hsol.mul_mittagLefflerOne_le_sub hα0 hα1 hfx hge ht
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hml_le : Real.mittagLefflerOne α (-c₁ * t ^ α) ≤ 1 :=
        ODE.mittagLefflerOne_neg_mul_rpow_le_one ⟨hα0, hα1⟩ hc₁_pos.le ht
      have h1 := hlow t ht
      have h2 := (hsub_ioo t ht).2
      rw [abs_of_neg (sub_neg.mpr h2), abs_of_neg (sub_neg.mpr hlt)]
      nlinarith
    · have htend_ml : Tendsto
          (fun t : ℝ ↦ (ξ_f - R₀) * Real.mittagLefflerOne α (-c₁ * t ^ α)) atTop (𝓝 0) := by
        simpa using (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hc₁_pos).const_mul
          (ξ_f - R₀)
      have htend_sub : Tendsto (fun t : ℝ ↦ R t - ξ_f) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ htend_ml
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (hsub_ioo t ht).2)]
        linarith [hlow t ht]
      simpa only [sub_add_cancel, zero_add] using htend_sub.add_const ξ_f
  · have hconst : ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) ξ_f (fun _ ↦ ξ_f) :=
      ODE.solvesCaputoIVP_const_of_eq_zero hbξ
    have heq_const : EqOn R (fun _ ↦ ξ_f) (Ici 0) := fun t ht ↦
      (huniq_ab R hsol ht).trans (huniq_ab (fun _ ↦ ξ_f) hconst ht).symm
    refine ⟨fun t ht ↦ by simp [ξ_f, heq_const ht], ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (heq_const ht).symm
  · have hsup_ioo : ∀ t ∈ Ici 0, R t ∈ Ioo ξ_f (2 * R₀) := fun t ht ↦ by
      have hc1 := contDiffOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ) (β := β) (ε := ε)
        (a := ξ_f) (b := 2 * R₀) fun x hx ↦ by linarith [mul_nonneg hε (hξ_pos.le.trans hx.1)]
      have hbu : amrDrift N μ γ β ε (2 * R₀) ≤ 0 := by
        have hp : 0 < 1 + ε * (2 * R₀) := by positivity
        rw [amrDrift_eq_mul_sub_fracEndemic hp.ne' hden.ne']
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith) (div_nonneg hden.le hp.le)) (by linarith)
      exact hsol.mem_Ioo_of_contDiffOn hα0 hα1 (by linarith) hc1 hbξ.ge hbu
        ⟨hgt, by linarith⟩ ht
    let c₂ : ℝ := ξ_f * (β + ε * (γ + μ)) / (1 + ε * (2 * R₀))
    have hp2 : 0 < 1 + ε * (2 * R₀) := by positivity
    have hc₂_pos : 0 < c₂ := div_pos (mul_pos hξ_pos hden) hp2
    have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ R) (Ici 0) :=
      continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun t ht ↦
        by linarith [mul_nonneg hε (hξ_pos.trans (hsup_ioo t ht).1).le]
    have hle : ∀ t ∈ Ici 0, amrDrift N μ γ β ε (R t) ≤ -c₂ * (R t - ξ_f) := by
      intro t ht
      have hmem := hsup_ioo t ht
      have hp_t : 0 < 1 + ε * R t := by linarith [mul_nonneg hε (hξ_pos.trans hmem.1).le]
      rw [amrDrift_eq_mul_sub_fracEndemic hp_t.ne' hden.ne']
      change R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) * (ξ_f - R t) ≤ -c₂ * (R t - ξ_f)
      have hk_ge : c₂ ≤ R t * ((β + ε * (γ + μ)) / (1 + ε * R t)) := by
        dsimp [c₂]
        rw [mul_div_assoc', div_le_div_iff₀ hp2 hp_t]
        refine mul_le_mul (mul_le_mul_of_nonneg_right hmem.1.le hden.le) ?_ hp_t.le
          (mul_nonneg (hξ_pos.trans hmem.1).le hden.le)
        linarith [mul_le_mul_of_nonneg_left hmem.2.le hε]
      have hpos_diff : 0 ≤ R t - ξ_f := sub_nonneg.mpr hmem.1.le
      linarith [mul_le_mul_of_nonneg_right hk_ge hpos_diff]
    have hhigh : ∀ t ∈ Ici 0,
        R t - ξ_f ≤ (R₀ - ξ_f) * Real.mittagLefflerOne α (-c₂ * t ^ α) :=
      fun t ht ↦ hsol.sub_le_mul_mittagLefflerOne hα0 hα1 hfx hle ht
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hml_le : Real.mittagLefflerOne α (-c₂ * t ^ α) ≤ 1 :=
        ODE.mittagLefflerOne_neg_mul_rpow_le_one ⟨hα0, hα1⟩ hc₂_pos.le ht
      have h1 := hhigh t ht
      have h2 := (hsup_ioo t ht).1
      rw [abs_of_pos (sub_pos.mpr h2), abs_of_pos (sub_pos.mpr hgt)]
      nlinarith
    · have htend_ml : Tendsto
          (fun t : ℝ ↦ (R₀ - ξ_f) * Real.mittagLefflerOne α (-c₂ * t ^ α)) atTop (𝓝 0) := by
        simpa using (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hc₂_pos).const_mul
          (R₀ - ξ_f)
      have htend_sub : Tendsto (fun t : ℝ ↦ R t - ξ_f) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ htend_ml
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact sub_nonneg.mpr (hsup_ioo t ht).1.le
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact hhigh t ht
      simpa only [sub_add_cancel, zero_add] using htend_sub.add_const ξ_f

/-- Global persistence on `(0, N)`: when `1 < fracThreshold N μ γ β`, the endemic equilibrium
`ξ_f` lies in `(0, N)` and every global Volterra–Caputo trajectory starting at `R₀ ∈ (0, N)`
converges to `ξ_f` as `t → ∞`. -/
theorem frac_persistence_Ioo_N {α N μ γ β ε R₀ : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β) (hR₀ : R₀ ∈ Ioo 0 N)
    (hsol : ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R) :
    fracEndemicEquilibrium N μ γ β ε ∈ Ioo 0 N ∧
      Tendsto R atTop (𝓝 (fracEndemicEquilibrium N μ γ β ε)) := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : γ + μ < β * N := by rwa [fracThreshold_def, one_lt_div hgm] at hK
  have hβ_pos : 0 < β := pos_of_mul_pos_left (hgm.trans hβN) hN.le
  exact ⟨fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ_pos hε hK,
    ((existsUnique_and_tendsto_endemic_of_pos hα0 hα1 hN hμ hγ hε hK hR₀.1).2 R hsol).2⟩

/-- Global persistence on `(0, fracThreshold N μ γ β)` (`main.tex:542-548`, Eq. (10)):
when `1 < fracThreshold N μ γ β` and `(β * N - γ - μ) / (β * N) - β / (γ + μ) < ε`, the endemic
equilibrium `ξ_f` lies strictly in `(0, fracThreshold N μ γ β)`, and for every
`R₀ ∈ (0, fracThreshold N μ γ β)` there exists a unique global Volterra–Caputo trajectory remaining
in `(0, fracThreshold N μ γ β)` and converging to `ξ_f` as `t → ∞`. -/
theorem frac_persistence {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε0 : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β)
    (hε_gt : (β * N - γ - μ) / (β * N) - β / (γ + μ) < ε) :
    fracEndemicEquilibrium N μ γ β ε ∈ Ioo 0 (fracThreshold N μ γ β) ∧
      ∀ R₀ ∈ Ioo 0 (fracThreshold N μ γ β),
        (∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R ∧
          ∀ t ∈ Ici 0, R t ∈ Ioo 0 (fracThreshold N μ γ β)) ∧
        ∀ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R →
          Tendsto R atTop (𝓝 (fracEndemicEquilibrium N μ γ β ε)) := by
  have hξ_pos : 0 < fracEndemicEquilibrium N μ γ β ε :=
    (fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ hε0 hK).1
  have hξ_lt : fracEndemicEquilibrium N μ γ β ε < fracThreshold N μ γ β :=
    (fracEndemicEquilibrium_lt_fracThreshold_iff hN hμ hγ hβ hε0).mpr hε_gt
  refine ⟨⟨hξ_pos, hξ_lt⟩, fun R₀ hR₀ ↦ ⟨?_, fun R hsol ↦ ?_⟩⟩
  · obtain ⟨R, hR, hmem, _⟩ :=
      frac_invariance_fracThreshold hα0 hα1 hN hμ hγ hβ hε0 hξ_lt.le hR₀
    exact ⟨R, hR, hmem⟩
  · exact ((existsUnique_and_tendsto_endemic_of_pos hα0 hα1 hN hμ hγ hε0 hK hR₀.1).2
      R hsol).2

/-- Necessary and sufficient condition for positive invariance of `(0, fracThreshold N μ γ β)`:
for `0 < α ≤ 1`, `0 < N`, `0 < μ`, `0 ≤ γ`, `0 < β`, `0 ≤ ε`, every initial condition
`R₀ ∈ (0, fracThreshold N μ γ β)` admits a global Volterra–Caputo trajectory remaining in
`(0, fracThreshold N μ γ β)` if and only if
`fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β`. -/
theorem frac_invariance_fracThreshold_iff {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 ≤ ε) :
    (∀ R₀ ∈ Ioo 0 (fracThreshold N μ γ β),
      ∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) R₀ R ∧
        ∀ t ∈ Ici 0, R t ∈ Ioo 0 (fracThreshold N μ γ β)) ↔
      fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β := by
  constructor
  · intro hinv
    by_contra hnot
    push Not at hnot
    let K : ℝ := fracThreshold N μ γ β
    have hgm : 0 < γ + μ := by linarith
    have hK_pos : 0 < K := by
      dsimp [K]
      rw [fracThreshold_def]
      exact div_pos (mul_pos hβ hN) hgm
    have hξ_pos : 0 < fracEndemicEquilibrium N μ γ β ε := hK_pos.trans hnot
    have hK_gt_one : 1 < K := by
      have hden : 0 < β + ε * (γ + μ) := by positivity
      rw [fracEndemicEquilibrium_def] at hξ_pos
      have hnum : 0 < β * N - γ - μ := (div_pos_iff_of_pos_right hden).mp hξ_pos
      dsimp [K]
      rw [fracThreshold_def, one_lt_div hgm]
      linarith
    have hξ_lt_N : fracEndemicEquilibrium N μ γ β ε < N :=
      (fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ hε hK_gt_one).2
    let R₀ : ℝ := K / 2
    have hR₀_K : R₀ ∈ Ioo 0 K := ⟨by dsimp [R₀]; linarith, by dsimp [R₀]; linarith⟩
    have hR₀_N : R₀ ∈ Ioo 0 N := ⟨hR₀_K.1, hR₀_K.2.trans (hnot.trans hξ_lt_N)⟩
    obtain ⟨R, hsol, hmem⟩ := hinv R₀ hR₀_K
    have htend := (frac_persistence_Ioo_N hα0 hα1 hN hμ hγ hε hK_gt_one hR₀_N hsol).2
    obtain ⟨t, ht_ge, ht_gt⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually (Ioi_mem_nhds hnot))).exists
    linarith [(hmem t ht_ge).2, show K < R t from ht_gt]
  · intro hξ R₀ hR₀
    obtain ⟨R, hsol, hmem, _⟩ := frac_invariance_fracThreshold hα0 hα1 hN hμ hγ hβ hε hξ hR₀
    exact ⟨R, hsol, hmem⟩

end ExtinctionAndPersistence

/-! ### 5. Local and Global Caputo Asymptotic Stability -/

section AsymptoticStability

/-- Derivative of `amrDrift` away from the pole `1 + ε * R = 0` (`main.tex:511, 513`):
`b'(R) = β * (1 / (1 + ε * R) ^ 2) * (N - R) - β * (R / (1 + ε * R)) - (γ + μ)`. -/
theorem frac_hasDerivAt_amrDrift {N μ γ β ε R : ℝ} (hpole : 1 + ε * R ≠ 0) :
    HasDerivAt (amrDrift N μ γ β ε)
      (β * (1 / (1 + ε * R) ^ 2) * (N - R) - β * (R / (1 + ε * R)) - (γ + μ)) R := by
  rw [amrDrift_def]
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ε * x) ε R := by
    simpa using ((hasDerivAt_id' R).const_mul ε).const_add 1
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 + ε * x)) (1 / (1 + ε * R) ^ 2) R :=
    ((hasDerivAt_id' R).div hden hpole).congr_deriv (by ring)
  have hsub : HasDerivAt (fun x : ℝ ↦ N - x) (-1) R :=
    ((hasDerivAt_id' R).const_sub N).congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun x : ℝ ↦ β * (x / (1 + ε * x)) * (N - x))
      (β * (1 / (1 + ε * R) ^ 2) * (N - R) - β * (R / (1 + ε * R))) R :=
    (((hquot.const_mul β).mul hsub)).congr_deriv (by ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ (γ + μ) * x) (γ + μ) R := by
    simpa using (hasDerivAt_id' R).const_mul (γ + μ)
  exact hprod.sub hlin

/-- Linearization sign at the disease-free equilibrium (`main.tex:511`): when `0 < μ`, `0 ≤ γ`,
and `fracThreshold N μ γ β < 1`, `deriv (amrDrift N μ γ β ε) 0 = β * N - (γ + μ) < 0`. -/
theorem frac_deriv_amrDrift_zero_neg {N μ γ β ε : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hK : fracThreshold N μ γ β < 1) :
    deriv (amrDrift N μ γ β ε) 0 = β * N - (γ + μ) ∧
      deriv (amrDrift N μ γ β ε) 0 < 0 := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : β * N < γ + μ := by rwa [fracThreshold_def, div_lt_one hgm] at hK
  have hd := (hasDerivAt_amrDrift_zero N μ γ β ε).deriv
  exact ⟨hd, by linarith⟩

/-- Linearization sign at the endemic equilibrium (`main.tex:513`): when `0 < N`, `0 < μ`,
`0 ≤ γ`, `0 ≤ ε`, and `1 < fracThreshold N μ γ β`,
`deriv (amrDrift N μ γ β ε) ξ_f = -ξ_f * (β + ε * (γ + μ)) / (1 + ε * ξ_f) < 0`. -/
theorem deriv_amrDrift_fracEndemicEquilibrium_neg {N μ γ β ε : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hK : 1 < fracThreshold N μ γ β) :
    deriv (amrDrift N μ γ β ε) (fracEndemicEquilibrium N μ γ β ε) =
      -fracEndemicEquilibrium N μ γ β ε * (β + ε * (γ + μ)) /
        (1 + ε * fracEndemicEquilibrium N μ γ β ε) ∧
      deriv (amrDrift N μ γ β ε) (fracEndemicEquilibrium N μ γ β ε) < 0 := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : γ + μ < β * N := by rwa [fracThreshold_def, one_lt_div hgm] at hK
  have hβ_pos : 0 < β := pos_of_mul_pos_left (hgm.trans hβN) hN.le
  let ξ_f : ℝ := fracEndemicEquilibrium N μ γ β ε
  have hξ_pos : 0 < ξ_f := (fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ_pos hε hK).1
  have hpole : 0 < 1 + ε * ξ_f := by positivity
  have hden : 0 < β + ε * (γ + μ) := by positivity
  have hd := (frac_hasDerivAt_amrDrift (N := N) (μ := μ) (γ := γ) (β := β) hpole.ne').deriv
  have halg : β * (1 / (1 + ε * ξ_f) ^ 2) * (N - ξ_f) - β * (ξ_f / (1 + ε * ξ_f)) - (γ + μ) =
      -ξ_f * (β + ε * (γ + μ)) / (1 + ε * ξ_f) := by
    have hξ_eq : β * N - γ - μ = ξ_f * (β + ε * (γ + μ)) := by
      dsimp [ξ_f]; rw [fracEndemicEquilibrium_def]; exact (div_mul_cancel₀ _ hden.ne').symm
    apply mul_right_cancel₀ (pow_ne_zero 2 hpole.ne')
    have h1 : (β * (1 / (1 + ε * ξ_f) ^ 2) * (N - ξ_f) -
        β * (ξ_f / (1 + ε * ξ_f)) - (γ + μ)) * (1 + ε * ξ_f) ^ 2 =
        β * (N - ξ_f) - β * ξ_f * (1 + ε * ξ_f) - (γ + μ) * (1 + ε * ξ_f) ^ 2 := by
      field_simp [hpole.ne']
    have h2 : (-ξ_f * (β + ε * (γ + μ)) / (1 + ε * ξ_f)) * (1 + ε * ξ_f) ^ 2 =
        -ξ_f * (β + ε * (γ + μ)) * (1 + ε * ξ_f) := by
      field_simp [hpole.ne']
    rw [h1, h2]
    have hdiff : (β * (N - ξ_f) - β * ξ_f * (1 + ε * ξ_f) - (γ + μ) * (1 + ε * ξ_f) ^ 2) -
        (-ξ_f * (β + ε * (γ + μ)) * (1 + ε * ξ_f)) =
        (β * N - γ - μ) - ξ_f * (β + ε * (γ + μ)) := by ring
    linarith [hξ_eq, hdiff]
  have heq : deriv (amrDrift N μ γ β ε) ξ_f = -ξ_f * (β + ε * (γ + μ)) / (1 + ε * ξ_f) :=
    hd.trans halg
  exact ⟨heq, heq.trans_lt (div_neg_of_neg_of_pos (by nlinarith) hpole)⟩

private lemma exists_nhds_zero_global_stability {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1) :
    ∃ δ₀ > 0, δ₀ ≤ N ∧ ∀ x₀ > -δ₀,
      (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) x₀ x) ∧
      ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) x₀ x →
        (∀ t ∈ Ici 0, |x t| ≤ |x₀|) ∧ Tendsto x atTop (𝓝 0) := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : β * N < γ + μ := by rwa [fracThreshold_def, div_lt_one hgm] at hK
  let m : ℝ := (γ + μ) - β * N
  have hm_pos : 0 < m := by dsimp [m]; linarith
  let δ₀ : ℝ := min N (min (1 / (2 * (ε + 1))) ((m / 2) / (β + ε * (β * N + m / 2) + 1)))
  have hden1 : 0 < 2 * (ε + 1) := by positivity
  have hden2 : 0 < β + ε * (β * N + m / 2) + 1 := by positivity
  have hδ₀_pos : 0 < δ₀ := lt_min hN (lt_min (div_pos one_pos hden1) (div_pos (by linarith) hden2))
  have hδ₀_le_N : δ₀ ≤ N := min_le_left _ _
  have hδ₀_le1 : δ₀ ≤ 1 / (2 * (ε + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le2 : δ₀ ≤ (m / 2) / (β + ε * (β * N + m / 2) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpole_neg : ∀ r ≥ -δ₀, 1 / 2 ≤ 1 + ε * r := fun r hr ↦ by
    rcases le_or_gt 0 r with hr0 | hr_neg
    · linarith [mul_nonneg hε hr0]
    · have hu_le : -r ≤ 1 / (2 * (ε + 1)) := (by linarith : -r ≤ δ₀).trans hδ₀_le1
      have hmul : ε * (-r) ≤ (ε + 1) * (1 / (2 * (ε + 1))) :=
        mul_le_mul (by linarith) hu_le (by linarith) (by positivity)
      have heq : (ε + 1) * (1 / (2 * (ε + 1))) = (1 / 2 : ℝ) := by field_simp
      linarith
  have hg_neg : ∀ r ∈ Icc (-δ₀) 0,
      β * (N - r) / (1 + ε * r) - (γ + μ) ≤ -(m / 2) := fun r hr ↦ by
    have hp : 0 < 1 + ε * r := by linarith [hpole_neg r hr.1]
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    have hu_le : -r ≤ (m / 2) / (β + ε * (β * N + m / 2) + 1) :=
      (by linarith [hr.1] : -r ≤ δ₀).trans hδ₀_le2
    have hmul : (β + ε * (β * N + m / 2)) * (-r) ≤
        (β + ε * (β * N + m / 2) + 1) * ((m / 2) / (β + ε * (β * N + m / 2) + 1)) :=
      mul_le_mul (by linarith) hu_le (by linarith [hr.2]) hden2.le
    rw [mul_div_cancel₀ _ hden2.ne'] at hmul
    have hgm_eq : -(m / 2) + (γ + μ) = β * N + m / 2 := by dsimp [m]; ring
    rw [hgm_eq]
    nlinarith
  have hb_neg_δ : 0 < amrDrift N μ γ β ε (-δ₀) := by
    have hp : 1 + ε * (-δ₀) ≠ 0 := by linarith [hpole_neg (-δ₀) le_rfl]
    have hfac : amrDrift N μ γ β ε (-δ₀) =
        (-δ₀) * (β * (N - -δ₀) / (1 + ε * (-δ₀)) - (γ + μ)) := by
      rw [amrDrift_apply]; ring
    rw [hfac]
    have hg0 := hg_neg (-δ₀) ⟨le_rfl, by linarith⟩
    nlinarith
  refine ⟨δ₀, hδ₀_pos, hδ₀_le_N, fun x₀ hx₀ ↦ ?_⟩
  rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
  · obtain ⟨L, _, hlip⟩ := exists_lipschitzOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ)
      (β := β) (ε := ε) (a := -δ₀) (b := 0) (by linarith)
      fun r hr ↦ by linarith [hpole_neg r hr.1]
    have hb0 : amrDrift N μ γ β ε 0 ≤ 0 := by rw [amrDrift_zero]
    obtain ⟨x_ex, hx_ex, _, _⟩ := ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn
      hα0 hα1 (by linarith : -δ₀ < 0) hlip hb_neg_δ.le hb0 ⟨hx₀, hx₀_neg⟩
    refine ⟨⟨x_ex, hx_ex⟩, fun x hsol ↦ ?_⟩
    have hx_ioo : ∀ t ∈ Ici 0, x t ∈ Ioo (-δ₀) 0 := fun t ht ↦
      hsol.mem_Ioo_of_lipschitzOn hα0 hα1 (by linarith) hlip hb_neg_δ.le hb0 ⟨hx₀, hx₀_neg⟩ ht
    have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ x) (Ici 0) :=
      continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun t ht ↦
        by linarith [hpole_neg (x t) (hx_ioo t ht).1.le]
    have hge : ∀ t ∈ Ici 0, -(m / 2) * (x t - 0) ≤ amrDrift N μ γ β ε (x t) := by
      intro t ht
      have hmem := hx_ioo t ht
      have hg_t := hg_neg (x t) ⟨hmem.1.le, hmem.2.le⟩
      have hfac : amrDrift N μ γ β ε (x t) =
          x t * (β * (N - x t) / (1 + ε * x t) - (γ + μ)) := by rw [amrDrift_apply]; ring
      rw [hfac, sub_zero]
      nlinarith [hmem.2]
    have hlow : ∀ t ∈ Ici 0, x₀ * Real.mittagLefflerOne α (-(m / 2) * t ^ α) ≤ x t := by
      intro t ht
      have h := hsol.mul_mittagLefflerOne_le_sub hα0 hα1 hfx hge ht
      linarith
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hml_le : Real.mittagLefflerOne α (-(m / 2) * t ^ α) ≤ 1 :=
        ODE.mittagLefflerOne_neg_mul_rpow_le_one ⟨hα0, hα1⟩ (by linarith) ht
      rw [abs_of_neg (hx_ioo t ht).2, abs_of_neg hx₀_neg]
      nlinarith [hlow t ht]
    · have htend_ml : Tendsto
          (fun t : ℝ ↦ (-x₀) * Real.mittagLefflerOne α (-(m / 2) * t ^ α)) atTop (𝓝 0) := by
        simpa using (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1
          (by linarith : 0 < m / 2)).const_mul (-x₀)
      refine squeeze_zero_norm' ?_ htend_ml
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_of_neg (hx_ioo t ht).2]
      linarith [hlow t ht]
  · obtain ⟨L, _, hlip⟩ := exists_lipschitzOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ)
      (β := β) (ε := ε) (a := -δ₀) (b := N) (by linarith)
      fun r hr ↦ by linarith [hpole_neg r hr.1]
    have hbN : amrDrift N μ γ β ε N ≤ 0 := by
      rw [amrDrift_at_N]; nlinarith
    obtain ⟨x_ex, hx_ex, _, huniq⟩ := ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn
      hα0 hα1 (by linarith : -δ₀ < N) hlip hb_neg_δ.le hbN ⟨by linarith, hN⟩
    have hconst : ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) 0 (fun _ ↦ 0) :=
      ODE.solvesCaputoIVP_const_of_eq_zero (amrDrift_zero N μ γ β ε)
    refine ⟨⟨fun _ ↦ 0, hconst⟩, fun x hsol ↦ ?_⟩
    have heq0 : EqOn x (fun _ ↦ 0) (Ici 0) := fun t ht ↦
      (huniq x hsol ht).trans (huniq (fun _ ↦ 0) hconst ht).symm
    refine ⟨fun t ht ↦ by simp [heq0 ht], ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (heq0 ht).symm
  · let B : ℝ := max (2 * x₀) (2 * N)
    have hB_gt : N < B := (by linarith : N < 2 * N).trans_le (le_max_right _ _)
    have hx₀_B : x₀ ∈ Ioo 0 B :=
      ⟨hx₀_pos, (by linarith : x₀ < 2 * x₀).trans_le (le_max_left _ _)⟩
    obtain ⟨L, _, hlip⟩ := exists_lipschitzOn_amrDrift_of_pos (N := N) (μ := μ) (γ := γ)
      (β := β) (ε := ε) (a := 0) (b := B) (hN.trans hB_gt).le
      fun r hr ↦ by linarith [mul_nonneg hε hr.1]
    have hb0 : 0 ≤ amrDrift N μ γ β ε 0 := by rw [amrDrift_zero]
    have hbB : amrDrift N μ γ β ε B ≤ 0 := by
      rw [amrDrift_apply]
      have hpB : 0 < 1 + ε * B := by linarith [mul_nonneg hε (hN.trans hB_gt).le]
      have h1 : β * (B / (1 + ε * B)) * (N - B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hβ (div_nonneg (hN.trans hB_gt).le hpB.le)) (by linarith)
      nlinarith [hN.trans hB_gt]
    obtain ⟨x_ex, hx_ex, _, _⟩ := ODE.existsUnique_solvesCaputoIVP_mem_Ioo_of_lipschitzOn
      hα0 hα1 (hN.trans hB_gt) hlip hb0 hbB hx₀_B
    refine ⟨⟨x_ex, hx_ex⟩, fun x hsol ↦ ?_⟩
    have hx_pos : ∀ t ∈ Ici 0, 0 < x t := fun t ht ↦
      (hsol.mem_Ioo_of_lipschitzOn hα0 hα1 (hN.trans hB_gt) hlip hb0 hbB hx₀_B ht).1
    have hfx : ContinuousOn (amrDrift N μ γ β ε ∘ x) (Ici 0) :=
      continuousOn_amrDrift_comp_of_pos hsol.continuousOn fun t ht ↦
        by linarith [mul_nonneg hε (hx_pos t ht).le]
    have hupper : ∀ t ∈ Ici 0, x t ≤ x₀ * Real.mittagLefflerOne α (-m * t ^ α) := by
      intro t ht
      have h := hsol.sub_le_mul_mittagLefflerOne (w := -m) (ξ := 0) hα0 hα1 hfx
        (fun s hs ↦ by
          simpa [m, sub_zero] using
            amrDrift_le_neg_sub_mul_of_nonneg hN hβ hε (hx_pos s hs).le) ht
      linarith
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hml_le : Real.mittagLefflerOne α (-m * t ^ α) ≤ 1 :=
        ODE.mittagLefflerOne_neg_mul_rpow_le_one ⟨hα0, hα1⟩ hm_pos.le ht
      rw [abs_of_pos (hx_pos t ht), abs_of_pos hx₀_pos]
      nlinarith [hupper t ht]
    · have htend_ml : Tendsto
          (fun t : ℝ ↦ x₀ * Real.mittagLefflerOne α (-m * t ^ α)) atTop (𝓝 0) := by
        simpa using (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hm_pos).const_mul x₀
      refine squeeze_zero' ?_ ?_ htend_ml
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_pos t ht).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hupper t ht

private lemma isCaputoGloballyAsymptoticallyStable_zero_of_subset {α N μ γ β ε δ₀ : ℝ}
    {I : Set ℝ} (h0I : 0 ∈ I) (hsub : ∀ x₀ ∈ I, -δ₀ < x₀)
    (hspec : ∀ x₀ > -δ₀,
      (∃ x : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) x₀ x) ∧
      ∀ x : ℝ → ℝ, ODE.SolvesCaputoIVP α (amrDrift N μ γ β ε) x₀ x →
        (∀ t ∈ Ici 0, |x t| ≤ |x₀|) ∧ Tendsto x atTop (𝓝 0)) :
    IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) I 0 := by
  rw [isCaputoGloballyAsymptoticallyStable_iff, isCaputoStable_iff, isCaputoEquilibrium_iff]
  refine ⟨⟨⟨h0I, amrDrift_zero N μ γ β ε⟩,
    fun ε_rad hε_rad ↦ ⟨ε_rad, hε_rad, fun x₀ hx₀ hlt ↦ ?_⟩⟩, fun x₀ hx₀ ↦ ?_⟩
  · obtain ⟨hex, hall⟩ := hspec x₀ (hsub x₀ hx₀)
    refine ⟨hex, fun x hsol t ht ↦ ?_⟩
    rw [sub_zero] at hlt ⊢
    exact ((hall x hsol).1 t ht).trans_lt hlt
  · obtain ⟨hex, hall⟩ := hspec x₀ (hsub x₀ hx₀)
    exact ⟨hex, fun x hsol ↦ (hall x hsol).2⟩

/-- Global Caputo asymptotic stability of `0` on `[0, N)` when `fracThreshold N μ γ β < 1`. -/
theorem frac_globally_asymptotically_stable_zero {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1) :
    IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) (Ico 0 N) 0 := by
  obtain ⟨δ₀, hδ₀_pos, _, hspec⟩ :=
    exists_nhds_zero_global_stability hα0 hα1 hN hμ hγ hβ hε hK
  exact isCaputoGloballyAsymptoticallyStable_zero_of_subset ⟨le_rfl, hN⟩
    (fun _ hx₀ ↦ (neg_neg_of_pos hδ₀_pos).trans_le hx₀.1) hspec

/-- Caputo asymptotic stability of `0` on `[0, N)` when `fracThreshold N μ γ β < 1`
(`main.tex:507-512`). -/
theorem frac_asymptotic_stability_zero {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1) :
    IsCaputoAsymptoticallyStable α (amrDrift N μ γ β ε) (Ico 0 N) 0 := by
  have hglob := frac_globally_asymptotically_stable_zero hα0 hα1 hN hμ hγ hβ hε hK
  rw [isCaputoGloballyAsymptoticallyStable_iff] at hglob
  rw [isCaputoAsymptoticallyStable_iff]
  exact ⟨hglob.1, 1, one_pos, fun x₀ hx₀ _ ↦ hglob.2 x₀ hx₀⟩

/-- Global Caputo asymptotic stability of `0` on `[0, fracThreshold N μ γ β)` when `0 < β` and
`fracThreshold N μ γ β < 1`. -/
theorem frac_globally_asymptotically_stable_zero_fracThreshold {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1) :
    IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε)
      (Ico 0 (fracThreshold N μ γ β)) 0 := by
  have hgm : 0 < γ + μ := by linarith
  have hK_pos : 0 < fracThreshold N μ γ β := by
    rw [fracThreshold_def]
    exact div_pos (mul_pos hβ hN) hgm
  obtain ⟨δ₀, hδ₀_pos, _, hspec⟩ :=
    exists_nhds_zero_global_stability hα0 hα1 hN hμ hγ hβ.le hε hK
  exact isCaputoGloballyAsymptoticallyStable_zero_of_subset ⟨le_rfl, hK_pos⟩
    (fun _ hx₀ ↦ (neg_neg_of_pos hδ₀_pos).trans_le hx₀.1) hspec

/-- Two-sided neighborhood Caputo asymptotic stability of `0` on `(-δ, N)` and `(-δ, δ)` matching
`D = (-δ, δ)` in `main.tex:511` when `fracThreshold N μ γ β < 1`. -/
theorem frac_asymptotic_stability_zero_nhds {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hK : fracThreshold N μ γ β < 1) :
    ∃ δ > 0, δ ≤ N ∧
      IsCaputoAsymptoticallyStable α (amrDrift N μ γ β ε) (Ioo (-δ) N) 0 ∧
      IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) (Ioo (-δ) δ) 0 := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hspec⟩ :=
    exists_nhds_zero_global_stability hα0 hα1 hN hμ hγ hβ hε hK
  have hglob_N : IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) (Ioo (-δ₀) N) 0 :=
    isCaputoGloballyAsymptoticallyStable_zero_of_subset ⟨by linarith, hN⟩ (fun _ hx ↦ hx.1) hspec
  have hglob_d : IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) (Ioo (-δ₀) δ₀) 0 :=
    isCaputoGloballyAsymptoticallyStable_zero_of_subset ⟨by linarith, hδ₀_pos⟩
      (fun _ hx ↦ hx.1) hspec
  rw [isCaputoGloballyAsymptoticallyStable_iff] at hglob_N
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, ?_, hglob_d⟩
  rw [isCaputoAsymptoticallyStable_iff]
  exact ⟨hglob_N.1, 1, one_pos, fun x₀ hx₀ _ ↦ hglob_N.2 x₀ hx₀⟩

private lemma isCaputoGloballyAsymptoticallyStable_endemic_of_subset {α N μ γ β ε : ℝ}
    {I : Set ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β)
    (hξI : fracEndemicEquilibrium N μ γ β ε ∈ I) (hsub : ∀ x₀ ∈ I, 0 < x₀) :
    IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) I
      (fracEndemicEquilibrium N μ γ β ε) := by
  let ξ_f : ℝ := fracEndemicEquilibrium N μ γ β ε
  have hgm : 0 < γ + μ := by linarith
  have hβN : γ + μ < β * N := by rwa [fracThreshold_def, one_lt_div hgm] at hK
  have hξ_pos : 0 < ξ_f := hsub ξ_f hξI
  have hbξ : amrDrift N μ γ β ε ξ_f = 0 := by
    have hpole : 1 + ε * ξ_f ≠ 0 := by linarith [mul_nonneg hε hξ_pos.le]
    have hden : β + ε * (γ + μ) ≠ 0 := by
      have hβ_pos : 0 < β := pos_of_mul_pos_left (hgm.trans hβN) hN.le
      positivity
    rw [amrDrift_eq_mul_sub_fracEndemic hpole hden, sub_self, mul_zero]
  rw [isCaputoGloballyAsymptoticallyStable_iff, isCaputoStable_iff, isCaputoEquilibrium_iff]
  refine ⟨⟨⟨hξI, hbξ⟩, fun ε_rad hε_rad ↦ ⟨ε_rad, hε_rad, fun x₀ hx₀ hlt ↦ ?_⟩⟩,
    fun x₀ hx₀ ↦ ?_⟩
  · obtain ⟨⟨R_ex, hR_ex, _⟩, hall⟩ :=
      existsUnique_and_tendsto_endemic_of_pos hα0 hα1 hN hμ hγ hε hK (hsub x₀ hx₀)
    exact ⟨⟨R_ex, hR_ex⟩, fun x hsol t ht ↦ ((hall x hsol).1 t ht).trans_lt hlt⟩
  · obtain ⟨⟨R_ex, hR_ex, _⟩, hall⟩ :=
      existsUnique_and_tendsto_endemic_of_pos hα0 hα1 hN hμ hγ hε hK (hsub x₀ hx₀)
    exact ⟨⟨R_ex, hR_ex⟩, fun x hsol ↦ (hall x hsol).2⟩

/-- Global Caputo asymptotic stability of `fracEndemicEquilibrium N μ γ β ε` on `(0, N)` when
`1 < fracThreshold N μ γ β`. -/
theorem frac_globally_asymptotically_stable_endemic {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β) :
    IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε) (Ioo 0 N)
      (fracEndemicEquilibrium N μ γ β ε) := by
  have hgm : 0 < γ + μ := by linarith
  have hβN : γ + μ < β * N := by rwa [fracThreshold_def, one_lt_div hgm] at hK
  have hβ_pos : 0 < β := pos_of_mul_pos_left (hgm.trans hβN) hN.le
  exact isCaputoGloballyAsymptoticallyStable_endemic_of_subset hα0 hα1 hN hμ hγ hε hK
    (fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ_pos hε hK) fun _ hx ↦ hx.1

/-- Caputo asymptotic stability of `fracEndemicEquilibrium N μ γ β ε` on `(0, N)` when
`1 < fracThreshold N μ γ β` (`main.tex:508-515`). -/
theorem frac_asymptotic_stability_endemic {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β) :
    IsCaputoAsymptoticallyStable α (amrDrift N μ γ β ε) (Ioo 0 N)
      (fracEndemicEquilibrium N μ γ β ε) := by
  have hglob := frac_globally_asymptotically_stable_endemic hα0 hα1 hN hμ hγ hε hK
  rw [isCaputoGloballyAsymptoticallyStable_iff] at hglob
  rw [isCaputoAsymptoticallyStable_iff]
  exact ⟨hglob.1, 1, one_pos, fun x₀ hx₀ _ ↦ hglob.2 x₀ hx₀⟩

/-- Global Caputo asymptotic stability of `fracEndemicEquilibrium N μ γ β ε` on
`(0, fracThreshold N μ γ β)` when `1 < fracThreshold N μ γ β` and
`(β * N - γ - μ) / (β * N) - β / (γ + μ) < ε` (`main.tex:566`). -/
theorem frac_globally_asymptotically_stable_endemic_fracThreshold {α N μ γ β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hK : 1 < fracThreshold N μ γ β)
    (hε_gt : (β * N - γ - μ) / (β * N) - β / (γ + μ) < ε) :
    IsCaputoGloballyAsymptoticallyStable α (amrDrift N μ γ β ε)
      (Ioo 0 (fracThreshold N μ γ β)) (fracEndemicEquilibrium N μ γ β ε) := by
  have hξ_mem : fracEndemicEquilibrium N μ γ β ε ∈ Ioo 0 (fracThreshold N μ γ β) :=
    ⟨(fracEndemicEquilibrium_mem_Ioo hN hμ hγ hβ hε hK).1,
      (fracEndemicEquilibrium_lt_fracThreshold_iff hN hμ hγ hβ hε).mpr hε_gt⟩
  exact isCaputoGloballyAsymptoticallyStable_endemic_of_subset hα0 hα1 hN hμ hγ hε hK
    hξ_mem fun _ hx ↦ hx.1

end AsymptoticStability

end Papers.arxiv_2411_05235

end
end

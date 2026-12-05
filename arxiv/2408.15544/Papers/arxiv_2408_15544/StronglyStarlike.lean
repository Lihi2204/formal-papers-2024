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

public import Papers.arxiv_2408_15544.RootsAndMeromorphic
public import PaperLib.Analysis.UnivalentFunctions.Dieudonne
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Radius of Concavity for Strongly Starlike Functions of Order $\beta$

This module formalizes Section 4 of Molla Basir Ahamed and Rajesh Hossain, *Sharp radius of
concavity for certain classes of analytic functions* (`arXiv:2408.15544v1`, lines 321–385), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.stronglyStarlikeTarget`,
  `Papers.arxiv_2408_15544.IsStronglyStarlike`: the subordination target
  $((1 + z) / (1 - z))^\beta$ and the class $\tilde{\mathcal{S}}^*(\beta)$ ($0 \le \beta \le 1$)
  of strongly starlike functions of order $\beta$ on `Metric.ball (0 : ℂ) 1`, together with
  starlikeness of order zero (`IsStronglyStarlike.isStarlikeOfOrder_zero`), univalence
  (`IsStronglyStarlike.isSchlicht`), nonvanishing derivative (`IsStronglyStarlike.deriv_ne_zero`),
  and benchmark evaluations (`isStronglyStarlike_id`, `not_isStronglyStarlike_const`).
- `Papers.arxiv_2408_15544.one_add_mul_deriv_deriv_div_eq_of_isStronglyStarlike`,
  `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_le_of_isStronglyStarlike`: the
  logarithmic-derivative differentiation identity and pre-Schwarzian real-part bound on
  $\tilde{\mathcal{S}}^*(\beta)$.
- `Papers.arxiv_2408_15544.stronglyStarlikePhi3`,
  `Papers.arxiv_2408_15544.stronglyStarlikeRadius`,
  `Papers.arxiv_2408_15544.stronglyStarlikeExtremal`: the auxiliary function $\Phi_3(r)$, its
  unique root $R_{\beta, \mathrm{Co}(A)} \in (0, 1)$, and the holomorphic extremal witness
  $f_\beta \in \tilde{\mathcal{S}}^*(\beta)$ satisfying
  $z f_\beta'(z) / f_\beta(z) = ((1 - z) / (1 + z))^\beta$.
- `Papers.arxiv_2408_15544.radiusOfConcavity_stronglyStarlike`,
  `Papers.arxiv_2408_15544.not_isStronglyStarlike_paperWitness`: the sharp radius of concavity
  $R_{\beta, \mathrm{Co}(A)}$ for $\tilde{\mathcal{S}}^*(\beta)$ ($1 < A$, $0 \le \beta \le 1$) and
  the counterexample showing that the candidate function $f_\lambda(z) = \frac{\lambda}{n(n+1)}
  z^{n+1}$ ($n \ge 1$) fails the normalization $f'(0) = 1$ and does not belong to
  $\tilde{\mathcal{S}}^*(\beta)$.

## Source correspondence

In `main.tex` (Section 4, lines 321–385):

- Lines 322–326 (class $\tilde{\mathcal{S}}^*(\beta)$): `stronglyStarlikeTarget`,
  `IsStronglyStarlike`, `IsStronglyStarlike.isStarlikeOfOrder_zero`,
  `IsStronglyStarlike.isSchlicht`, `IsStronglyStarlike.deriv_ne_zero`, `isStronglyStarlike_id`,
  `not_isStronglyStarlike_const`.
- `\label{Eq-4.1}` and lines 336–372 (logarithmic derivative identity, pre-Schwarzian bound,
  $\Phi_3$, and root existence $R_{\beta, \mathrm{Co}(A)}$):
  `one_add_mul_deriv_deriv_div_eq_of_isStronglyStarlike`,
  `re_one_add_mul_deriv_deriv_div_le_of_isStronglyStarlike`, `stronglyStarlikePhi3`,
  `continuousOn_stronglyStarlikePhi3`, `strictAntiOn_stronglyStarlikePhi3`,
  `tendsto_stronglyStarlikePhi3_nhdsLT_one`, `stronglyStarlikeRadius`,
  `stronglyStarlikeRadius_spec`.
- Lines 329–335 and 373–385 (sharp radius of concavity for $\tilde{\mathcal{S}}^*(\beta)$):
  `stronglyStarlikeExtremal`, `isStronglyStarlike_stronglyStarlikeExtremal`,
  `re_concavityFun_stronglyStarlikeExtremal_neg_ofReal`, `radiusOfConcavity_stronglyStarlike`,
  `not_isStronglyStarlike_paperWitness`.

## Formalization Notes

- In `arXiv:2408.15544v1` (Section 4, lines 343–369), line 343 writes $zf''(z)/f(z)$ for
  $zf''(z)/f'(z)$, line 345 writes $|\phi(z)| \le 1$ for $|g(z)| < 1$, line 353 drops the closing
  modulus bar in $|g'(z)|/(1 - |g(z)|^2)$, and line 369 writes $\Phi_3(r)(r)$ for $\Phi_3(r)$.
- On lines 373–376 of `arXiv:2408.15544v1`, sharpness is argued using
  $f_\lambda(z) = \frac{\lambda}{n(n+1)} z^{n+1}$ ($0 < \lambda < n(n+1)$, $n \in \mathbb{N}$),
  which satisfies $f_\lambda'(0) = 0 \ne 1$ and hence does not belong to $\mathcal{A}$ or
  $\tilde{\mathcal{S}}^*(\beta)$ (`not_isStronglyStarlike_paperWitness`); sharpness holds via the
  extremal function `stronglyStarlikeExtremal` in $\tilde{\mathcal{S}}^*(\beta)$ satisfying
  $z f_\beta'(z) / f_\beta(z) = ((1 - z) / (1 + z))^\beta$.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2408_15544

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
  rw [hw1, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  have hneg : ‖-w‖ < 1 := by rwa [norm_neg]
  simpa [sub_neg_eq_add] using one_sub_ne_zero_of_norm_lt_one hneg

/-! ### Strongly starlike target and class $\tilde{\mathcal{S}}^*(\beta)$ -/

section StronglyStarlikeClass

/-- The strongly starlike subordination target $((1 + z) / (1 - z))^\beta$ for
$\beta \in \mathbb{R}$ and $z \in \mathbb{C}$. -/
noncomputable def stronglyStarlikeTarget (β : ℝ) (z : ℂ) : ℂ :=
  ((1 + z) / (1 - z)) ^ (β : ℂ)

/-- Definitional unfolding of `stronglyStarlikeTarget`. -/
theorem stronglyStarlikeTarget_def (β : ℝ) :
    stronglyStarlikeTarget β = fun z ↦ ((1 + z) / (1 - z)) ^ (β : ℂ) := by rfl

/-- Pointwise evaluation of `stronglyStarlikeTarget`. -/
@[simp, grind =]
theorem stronglyStarlikeTarget_apply (β : ℝ) (z : ℂ) :
    stronglyStarlikeTarget β z = ((1 + z) / (1 - z)) ^ (β : ℂ) := by rfl

/-- At the origin, `stronglyStarlikeTarget β 0 = 1`. -/
theorem stronglyStarlikeTarget_zero (β : ℝ) : stronglyStarlikeTarget β 0 = 1 := by simp

private lemma mem_slitPlane_one_add_div_one_sub {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (1 + w) / (1 - w) ∈ Complex.slitPlane := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpos : 0 < ((1 + w) / (1 - w)).re :=
    (div_pos (sub_pos.mpr hw1) (by linarith [norm_nonneg w])).trans_le
      (Complex.re_one_add_div_one_sub_ge hw)
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)

private lemma re_stronglyStarlikeTarget_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : 0 < (stronglyStarlikeTarget β w).re := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let u : ℂ := (1 + w) / (1 - w)
  have hu_re : 0 < u.re :=
    (div_pos (sub_pos.mpr hw1) (by linarith [norm_nonneg w])).trans_le
      (Complex.re_one_add_div_one_sub_ge hw)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hu_re
    exact lt_irrefl 0 hu_re
  have harg_lt : |Complex.arg u| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
  have harg_mul : |Complex.arg u * β| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg hβ0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hβ1).trans_lt harg_lt
  have hcos : 0 < Real.cos (Complex.arg u * β) := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_mul)
  have him_eq : (Complex.log u * (β : ℂ)).im = Complex.arg u * β := by
    rw [Complex.mul_im, Complex.log_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  rw [stronglyStarlikeTarget_apply]
  change 0 < (u ^ (β : ℂ)).re
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.exp_re, him_eq]
  exact mul_pos (Real.exp_pos _) hcos

/-- The class $\tilde{\mathcal{S}}^*(\beta)$ ($0 \le \beta \le 1$) of strongly starlike functions
of order $\beta$ on `Metric.ball (0 : ℂ) 1`: normalized analytic functions $f \in \mathcal{A}$
with nonvanishing `dslope f 0` whose normalized logarithmic derivative is subordinate to
$((1 + z) / (1 - z))^\beta$. -/
def IsStronglyStarlike (β : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    Complex.IsSubordinate (Complex.logDerivNormalized f) (stronglyStarlikeTarget β)

/-- Definitional unfolding of `IsStronglyStarlike`. -/
theorem isStronglyStarlike_def (β : ℝ) (f : ℂ → ℂ) :
    IsStronglyStarlike β f ↔
      0 ≤ β ∧ β ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        Complex.IsSubordinate (Complex.logDerivNormalized f) (stronglyStarlikeTarget β) :=
  Iff.rfl

/-- Simp characterization of `IsStronglyStarlike`. -/
@[simp, grind =]
theorem isStronglyStarlike_iff {β : ℝ} {f : ℂ → ℂ} :
    IsStronglyStarlike β f ↔
      0 ≤ β ∧ β ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        Complex.IsSubordinate (Complex.logDerivNormalized f) (stronglyStarlikeTarget β) :=
  Iff.rfl

/-- Nonnegativity of the order parameter `β` from `IsStronglyStarlike β f`. -/
theorem IsStronglyStarlike.nonneg {β : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlike β f) : 0 ≤ β :=
  hf.1

/-- Upper bound `β ≤ 1` from `IsStronglyStarlike β f`. -/
theorem IsStronglyStarlike.le_one {β : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlike β f) : β ≤ 1 :=
  hf.2.1

/-- Every function in `IsStronglyStarlike β` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsStronglyStarlike.isNormalizedAnalytic {β : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyStarlike β f) : Complex.IsNormalizedAnalytic f :=
  hf.2.2.1

/-- Every function in `IsStronglyStarlike β` has nonvanishing difference quotient `dslope f 0`
on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyStarlike.dslope_ne_zero {β : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlike β f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  hf.2.2.2.1 z hz

/-- Every function in `IsStronglyStarlike β` has `Complex.logDerivNormalized f` subordinate to
`stronglyStarlikeTarget β`. -/
theorem IsStronglyStarlike.isSubordinate {β : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlike β f) :
    Complex.IsSubordinate (Complex.logDerivNormalized f) (stronglyStarlikeTarget β) :=
  hf.2.2.2.2

/-- Membership in `IsStronglyStarlike β` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyStarlike.congr {β : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsStronglyStarlike β f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsStronglyStarlike β f₂ := by
  have hm : Complex.IsMaMindaStarlike (stronglyStarlikeTarget β) f₁ :=
    Complex.isMaMindaStarlike_iff.mpr ⟨hf.isNormalizedAnalytic, hf.2.2.2.1, hf.isSubordinate⟩
  have hm' := hm.congr heq
  exact ⟨hf.nonneg, hf.le_one, hm'.isNormalizedAnalytic,
    fun z hz ↦ hm'.dslope_ne_zero hz, hm'.isSubordinate⟩

/-- Every strongly starlike function of order `β ∈ [0, 1]` is starlike of order zero. -/
theorem IsStronglyStarlike.isStarlikeOfOrder_zero {β : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyStarlike β f) : Complex.IsStarlikeOfOrder 0 f := by
  obtain ⟨g, hg, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  refine Complex.isStarlikeOfOrder_zero_iff.mpr
    ⟨hf.isNormalizedAnalytic, hf.2.2.2.1, fun z hz ↦ ?_⟩
  rw [hsub hz, Function.comp_apply]
  exact re_stronglyStarlikeTarget_pos hf.nonneg hf.le_one (hg.mapsTo hz)

/-- Every strongly starlike function of order `β ∈ [0, 1]` is normalized schlicht. -/
theorem IsStronglyStarlike.isSchlicht {β : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlike β f) :
    Complex.IsSchlicht f :=
  hf.isStarlikeOfOrder_zero.isSchlicht le_rfl

/-- Every strongly starlike function of order `β ∈ [0, 1]` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyStarlike.deriv_ne_zero {β : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlike β f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  hf.isStarlikeOfOrder_zero.deriv_ne_zero le_rfl hz

/-- The identity map belongs to `IsStronglyStarlike β` for every `0 ≤ β ≤ 1`. -/
theorem isStronglyStarlike_id {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsStronglyStarlike β id := by
  have hm := Complex.isMaMindaStarlike_id_of_map_zero_eq_one (stronglyStarlikeTarget_zero β)
  exact ⟨hβ0, hβ1, hm.isNormalizedAnalytic, fun z hz ↦ hm.dslope_ne_zero hz, hm.isSubordinate⟩

/-- No constant function belongs to `IsStronglyStarlike β`. -/
theorem not_isStronglyStarlike_const (β : ℝ) (c : ℂ) :
    ¬ IsStronglyStarlike β (fun _ ↦ c) := fun hf ↦
  Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

end StronglyStarlikeClass

/-! ### Logarithmic-derivative differentiation and pre-Schwarzian distortion bound -/

section StronglyStarlikeDistortion

private lemma hasDerivAt_stronglyStarlikeTarget_comp {β : ℝ} {g : ℂ → ℂ}
    (hg : Complex.IsSchwarzMap g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ ((1 + g w) / (1 - g w)) ^ (β : ℂ))
      (((1 + g z) / (1 - g z)) ^ (β : ℂ) * (2 * (β : ℂ) * deriv g z / (1 - g z ^ 2))) z := by
  have hw_ball : g z ∈ Metric.ball (0 : ℂ) 1 := hg.mapsTo hz
  have hw1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp hw_ball
  have h1sub : 1 - g z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw1
  have h1add : 1 + g z ≠ 0 := one_add_ne_zero_of_norm_lt_one hw1
  have hgz2 : 1 - g z ^ 2 ≠ 0 := by
    rw [show 1 - g z ^ 2 = (1 - g z) * (1 + g z) by ring]
    exact mul_ne_zero h1sub h1add
  have hu_ne : (1 + g z) / (1 - g z) ≠ 0 := div_ne_zero h1add h1sub
  have hu_slit : (1 + g z) / (1 - g z) ∈ Complex.slitPlane :=
    mem_slitPlane_one_add_div_one_sub hw_ball
  have hg_at : HasDerivAt g (deriv g z) z :=
    (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hu_at : HasDerivAt (fun w ↦ (1 + g w) / (1 - g w)) (2 * deriv g z / (1 - g z) ^ 2) z := by
    refine ((hg_at.const_add (1 : ℂ)).fun_div (hg_at.const_sub (1 : ℂ)) h1sub).congr_deriv ?_
    field_simp [h1sub]
    ring
  refine (hu_at.cpow_const hu_slit).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hu_ne, Complex.cpow_one]
  field_simp [h1sub, h1add, hgz2]
  ring

private lemma one_add_mul_deriv_deriv_div_eq_of_logDerivNormalized_eq_cpow {β : ℝ}
    {f g : ℂ → ℂ} (hf_norm : Complex.IsNormalizedAnalytic f) (hf_sch : Complex.IsSchlicht f)
    (hdf : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0) (hg : Complex.IsSchwarzMap g)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      Complex.logDerivNormalized f w = ((1 + g w) / (1 - g w)) ^ (β : ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * (deriv (deriv f) z / deriv f z) =
      ((1 + g z) / (1 - g z)) ^ (β : ℂ) + 2 * (β : ℂ) * (z * deriv g z / (1 - g z ^ 2)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hg.map_zero]
  · have hfz : f z ≠ 0 := fun h0 ↦
      hz0 (hf_sch.injOn hz (mem_ball_self one_pos) (h0.trans hf_norm.map_zero.symm))
    have hdz : deriv f z ≠ 0 := hdf z hz
    let p : ℂ → ℂ := Complex.logDerivNormalized f
    have hp_ev : p =ᶠ[𝓝 z] fun w ↦ ((1 + g w) / (1 - g w)) ^ (β : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq
    have hdp_rhs : deriv p z =
        ((1 + g z) / (1 - g z)) ^ (β : ℂ) * (2 * (β : ℂ) * deriv g z / (1 - g z ^ 2)) :=
      hp_ev.deriv_eq.trans (hasDerivAt_stronglyStarlikeTarget_comp hg hz).deriv
    have hp_quot_ev : p =ᶠ[𝓝 z] fun w ↦ w * deriv f w / f w := by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩] with w hw
      exact hf_sch.logDerivNormalized_eq_mul_deriv_div hw.1 hw.2
    have hf_at : HasDerivAt f (deriv f z) z :=
      (hf_norm.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      ((hf_norm.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdp_lhs : deriv p z =
        ((1 * deriv f z + z * deriv (deriv f) z) * f z - z * deriv f z * deriv f z) / f z ^ 2 :=
      hp_quot_ev.deriv_eq.trans
        ((((hasDerivAt_id' z).fun_mul hdf_at).fun_div hf_at hfz).deriv)
    have hpz_quot : p z = z * deriv f z / f z :=
      hf_sch.logDerivNormalized_eq_mul_deriv_div hz hz0
    have hpz_cpow : p z = ((1 + g z) / (1 - g z)) ^ (β : ℂ) := heq z hz
    have hw_ball : g z ∈ Metric.ball (0 : ℂ) 1 := hg.mapsTo hz
    have hw1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp hw_ball
    have hu_ne : (1 + g z) / (1 - g z) ≠ 0 :=
      div_ne_zero (one_add_ne_zero_of_norm_lt_one hw1) (one_sub_ne_zero_of_norm_lt_one hw1)
    have hpz_ne : p z ≠ 0 := by
      rw [hpz_cpow]
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl hu_ne)
    have hrel : 1 + z * (deriv (deriv f) z / deriv f z) = p z + z * deriv p z / p z := by
      rw [hdp_lhs, hpz_quot]
      field_simp [hfz, hdz, hz]
      ring
    rw [hrel, hpz_cpow, hdp_rhs]
    rw [hpz_cpow] at hpz_ne
    field_simp [hpz_ne]

/-- **Differentiation identity for strongly starlike functions:** if `hf : IsStronglyStarlike β f`
and `Complex.logDerivNormalized f w = ((1 + g w) / (1 - g w)) ^ (β : ℂ)` on
`Metric.ball (0 : ℂ) 1` for a Schwarz map `g`, then for every `z ∈ Metric.ball (0 : ℂ) 1`,
`1 + z * (deriv (deriv f) z / deriv f z) =`
`((1 + g z) / (1 - g z)) ^ (β : ℂ) + 2 * (β : ℂ) * (z * deriv g z / (1 - g z ^ 2))`. -/
theorem one_add_mul_deriv_deriv_div_eq_of_isStronglyStarlike {β : ℝ} {f g : ℂ → ℂ}
    (hf : IsStronglyStarlike β f) (hg : Complex.IsSchwarzMap g)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      Complex.logDerivNormalized f w = ((1 + g w) / (1 - g w)) ^ (β : ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * (deriv (deriv f) z / deriv f z) =
      ((1 + g z) / (1 - g z)) ^ (β : ℂ) + 2 * (β : ℂ) * (z * deriv g z / (1 - g z ^ 2)) :=
  one_add_mul_deriv_deriv_div_eq_of_logDerivNormalized_eq_cpow hf.isNormalizedAnalytic
    hf.isSchlicht (fun _ hw ↦ hf.deriv_ne_zero hw) hg heq hz

/-- **Pre-Schwarzian real-part bound on $\tilde{\mathcal{S}}^*(\beta)$:** for every
`hf : IsStronglyStarlike β f`, `r < 1`, and `‖z‖ = r`,
`(1 + z * (deriv (deriv f) z / deriv f z)).re` is at most
`((1 + r) / (1 - r)) ^ β + 2 * β * r / (1 - r ^ 2)`. -/
theorem re_one_add_mul_deriv_deriv_div_le_of_isStronglyStarlike {β r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : IsStronglyStarlike β f) (hr : r < 1) (hz : ‖z‖ = r) :
    (1 + z * (deriv (deriv f) z / deriv f z)).re ≤
      ((1 + r) / (1 - r)) ^ β + 2 * β * r / (1 - r ^ 2) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨g, hg, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  have hid := one_add_mul_deriv_deriv_div_eq_of_isStronglyStarlike hf hg hsub hz_ball
  have hgz_le : ‖g z‖ ≤ r := hz ▸ hg.norm_le_norm hz_ball
  have h1gz_pos : 0 < 1 - ‖g z‖ := by linarith
  have h1gz2_pos : 0 < 1 - ‖g z‖ ^ 2 := by nlinarith [norm_nonneg (g z)]
  have h1sub_ge : 1 - r ≤ ‖1 - g z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (g z)
    rw [norm_one] at h
    linarith
  have h1add_le : ‖1 + g z‖ ≤ 1 + r := by
    refine (norm_add_le (1 : ℂ) (g z)).trans ?_
    rw [norm_one]
    linarith
  have hu_norm_le : ‖(1 + g z) / (1 - g z)‖ ≤ (1 + r) / (1 - r) := by
    rw [norm_div]
    exact div_le_div₀ (by linarith) h1add_le h1r_pos h1sub_ge
  have hterm1 : (((1 + g z) / (1 - g z)) ^ (β : ℂ)).re ≤ ((1 + r) / (1 - r)) ^ β := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) hu_norm_le hf.nonneg
  have h1gz2_ge : 1 - ‖g z‖ ^ 2 ≤ ‖1 - g z ^ 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (g z ^ 2)
    rw [norm_one, norm_pow] at h
    exact h
  have hsp : ‖deriv g z‖ / (1 - ‖g z‖ ^ 2) ≤ 1 / (1 - r ^ 2) := by
    simpa [hz] using TauCeti.norm_deriv_div_one_sub_norm_sq_le hg.differentiableOn hg.mapsTo hz_ball
  have hquot_le : ‖z * deriv g z / (1 - g z ^ 2)‖ ≤ r / (1 - r ^ 2) := by
    rw [norm_div, norm_mul, hz]
    calc r * ‖deriv g z‖ / ‖1 - g z ^ 2‖
        ≤ r * ‖deriv g z‖ / (1 - ‖g z‖ ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hr0 (norm_nonneg _)) h1gz2_pos h1gz2_ge
      _ = r * (‖deriv g z‖ / (1 - ‖g z‖ ^ 2)) := mul_div_assoc r _ _
      _ ≤ r * (1 / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hsp hr0
      _ = r / (1 - r ^ 2) := by ring
  have hterm2 : (2 * (β : ℂ) * (z * deriv g z / (1 - g z ^ 2))).re ≤ 2 * β * r / (1 - r ^ 2) := by
    have hcast : 2 * (β : ℂ) = ((2 * β : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.re_ofReal_mul]
    calc (2 * β) * (z * deriv g z / (1 - g z ^ 2)).re
        ≤ (2 * β) * ‖z * deriv g z / (1 - g z ^ 2)‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by linarith [hf.nonneg])
      _ ≤ (2 * β) * (r / (1 - r ^ 2)) :=
          mul_le_mul_of_nonneg_left hquot_le (by linarith [hf.nonneg])
      _ = 2 * β * r / (1 - r ^ 2) := by ring
  rw [hid, Complex.add_re]
  linarith

end StronglyStarlikeDistortion

/-! ### Auxiliary function $\Phi_3$, unique root $R_{\beta,\mathrm{Co}(A)}$, and extremal witness -/

section StronglyStarlikeRadiusAndExtremal

/-- The radial auxiliary function
$$\Phi_3(r) = (A + 1)\frac{1 - r}{1 + r} - \frac{4 r \beta}{1 - r^2} -
2\left(\frac{1 + r}{1 - r}\right)^\beta$$
determining the sharp radius of concavity of $\tilde{\mathcal{S}}^*(\beta)$ (Section 4 main
theorem, `main.tex:L329-L335`). -/
noncomputable def stronglyStarlikePhi3 (A β r : ℝ) : ℝ :=
  (A + 1) * ((1 - r) / (1 + r)) - 4 * r * β / (1 - r ^ 2) - 2 * ((1 + r) / (1 - r)) ^ β

/-- Definitional unfolding of `stronglyStarlikePhi3`. -/
theorem stronglyStarlikePhi3_def (A β : ℝ) :
    stronglyStarlikePhi3 A β = fun r ↦
      (A + 1) * ((1 - r) / (1 + r)) - 4 * r * β / (1 - r ^ 2) - 2 * ((1 + r) / (1 - r)) ^ β := by
  rfl

/-- Pointwise evaluation of `stronglyStarlikePhi3`. -/
@[simp, grind =]
theorem stronglyStarlikePhi3_apply (A β r : ℝ) :
    stronglyStarlikePhi3 A β r =
      (A + 1) * ((1 - r) / (1 + r)) - 4 * r * β / (1 - r ^ 2) - 2 * ((1 + r) / (1 - r)) ^ β := by
  rfl

/-- At `r = 0`, `stronglyStarlikePhi3 A β 0 = A - 1`. -/
theorem stronglyStarlikePhi3_zero (A β : ℝ) : stronglyStarlikePhi3 A β 0 = A - 1 := by
  rw [stronglyStarlikePhi3_apply]
  simp only [sub_zero, add_zero, div_one, mul_one, mul_zero, zero_mul, zero_div, Real.one_rpow]
  ring

/-- Continuity of `stronglyStarlikePhi3 A β` on `Set.Ico 0 1`. -/
theorem continuousOn_stronglyStarlikePhi3 (A β : ℝ) :
    ContinuousOn (stronglyStarlikePhi3 A β) (Set.Ico 0 1) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r))) (Set.Ico 0 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add continuousOn_id) fun r hr ↦ by linarith [hr.1])
  have h2 : ContinuousOn (fun r : ℝ ↦ 4 * r * β / (1 - r ^ 2)) (Set.Ico 0 1) :=
    ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun r hr ↦ by
        dsimp
        nlinarith [hr.1, hr.2]
  have hq : ContinuousOn (fun r : ℝ ↦ (1 + r) / (1 - r)) (Set.Ico 0 1) :=
    (continuousOn_const.add continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) fun r hr ↦ by linarith [hr.2]
  have h3 : ContinuousOn (fun r : ℝ ↦ 2 * ((1 + r) / (1 - r)) ^ β) (Set.Ico 0 1) :=
    continuousOn_const.mul (hq.rpow_const fun r hr ↦ Or.inl
      (div_pos (by linarith [hr.1]) (by linarith [hr.2])).ne')
  exact (h1.sub h2).sub h3

/-- Strict antitonicity of `stronglyStarlikePhi3 A β` on `Set.Ico 0 1` for `-1 < A` and
`0 ≤ β ≤ 1`. -/
theorem strictAntiOn_stronglyStarlikePhi3 {A β : ℝ} (hA : -1 < A) (hβ0 : 0 ≤ β) (_hβ1 : β ≤ 1) :
    StrictAntiOn (stronglyStarlikePhi3 A β) (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1r₁_pos : 0 < 1 + r₁ := by linarith [hr₁.1]
  have h1r₂_pos : 0 < 1 + r₂ := by linarith [hr₂.1]
  have h1mr₁_pos : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
  have h1mr₂_pos : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
  have hmoeb1 : (1 - r₂) / (1 + r₂) < (1 - r₁) / (1 + r₁) := by
    rw [div_lt_div_iff₀ h1r₂_pos h1r₁_pos]
    linarith
  have hterm1 : (A + 1) * ((1 - r₂) / (1 + r₂)) < (A + 1) * ((1 - r₁) / (1 + r₁)) :=
    mul_lt_mul_of_pos_left hmoeb1 (by linarith)
  have hden1_pos : 0 < 1 - r₁ ^ 2 := by nlinarith [hr₁.1, hr₁.2]
  have hden2_pos : 0 < 1 - r₂ ^ 2 := by nlinarith [hr₂.1, hr₂.2]
  have hterm2 : 4 * r₁ * β / (1 - r₁ ^ 2) ≤ 4 * r₂ * β / (1 - r₂ ^ 2) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hr₂.1) hβ0)
      (mul_le_mul_of_nonneg_right (by linarith) hβ0) hden2_pos (by nlinarith [hr₁.1, hr₂.1])
  have hmoeb2 : (1 + r₁) / (1 - r₁) ≤ (1 + r₂) / (1 - r₂) := by
    rw [div_le_div_iff₀ h1mr₁_pos h1mr₂_pos]
    linarith
  have hterm3 : 2 * ((1 + r₁) / (1 - r₁)) ^ β ≤ 2 * ((1 + r₂) / (1 - r₂)) ^ β :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (by linarith [hr₁.1]) h1mr₁_pos.le) hmoeb2 hβ0) zero_le_two
  rw [stronglyStarlikePhi3_apply, stronglyStarlikePhi3_apply]
  linarith

/-- Left-hand limit `stronglyStarlikePhi3 A β r → -∞` as `r → 1⁻` for `1 < A` and `0 < β ≤ 1`. -/
theorem tendsto_stronglyStarlikePhi3_nhdsLT_one {A β : ℝ} (_hA : 1 < A) (hβ0 : 0 < β)
    (_hβ1 : β ≤ 1) :
    Tendsto (stronglyStarlikePhi3 A β) (𝓝[<] 1) atBot := by
  have h1 : Tendsto (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r))) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r))) (Set.Iio 1) 1 :=
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num))).continuousWithinAt
    simpa using hc.tendsto
  have hsub_gt : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ ↦ 1 - r) 1 :=
        continuousAt_const.sub continuousAt_id
      simpa using hc.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hinv : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_gt
  have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun r : ℝ ↦ 1 + r) 1 :=
      continuousAt_const.add continuousAt_id
    simpa [one_add_one_eq_two] using hc.continuousWithinAt.tendsto
  have hquot : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
    have hmul := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hnum hinv
    simpa [div_eq_mul_inv] using hmul
  have hrpow : Tendsto (fun r : ℝ ↦ 2 * ((1 + r) / (1 - r)) ^ β) (𝓝[<] 1) atTop :=
    Tendsto.const_mul_atTop zero_lt_two ((tendsto_rpow_atTop hβ0).comp hquot)
  have hdiff : Tendsto
      (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r)) - 2 * ((1 + r) / (1 - r)) ^ β)
      (𝓝[<] 1) atBot := by
    simpa [sub_eq_add_neg] using h1.add_atBot (tendsto_neg_atTop_atBot.comp hrpow)
  refine tendsto_atBot_mono' (𝓝[<] 1) ?_ hdiff
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hden : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hmid : 0 ≤ 4 * r * β / (1 - r ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.1.le) hβ0.le) hden.le
  rw [stronglyStarlikePhi3_apply]
  linarith

/-- At the explicit interior point `A / (A + 1) ∈ (0, 1)` (`1 < A`, `0 ≤ β`),
`stronglyStarlikePhi3 A β (A / (A + 1)) < 0`. -/
theorem stronglyStarlikePhi3_div_lt_zero {A β : ℝ} (hA : 1 < A) (hβ0 : 0 ≤ β) :
    stronglyStarlikePhi3 A β (A / (A + 1)) < 0 := by
  let c : ℝ := A / (A + 1)
  have hA1 : 0 < A + 1 := by linarith
  have hc0 : 0 < c := div_pos (by linarith) hA1
  have hc1 : c < 1 := (div_lt_one hA1).mpr (by linarith)
  have h2A1 : 0 < 2 * A + 1 := by linarith
  have hfirst : (A + 1) * ((1 - c) / (1 + c)) < 1 := by
    have heq : (A + 1) * ((1 - c) / (1 + c)) = (A + 1) / (2 * A + 1) := by
      dsimp [c]
      field_simp [hA1.ne', h2A1.ne']
      ring
    rw [heq, div_lt_one h2A1]
    linarith
  have hmid : 0 ≤ 4 * c * β / (1 - c ^ 2) := by
    have hden : 0 < 1 - c ^ 2 := by nlinarith
    positivity
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have hge1 : 1 ≤ (1 + c) / (1 - c) := (one_le_div h1mc).mpr (by linarith)
  have hrpow_ge : 1 ≤ ((1 + c) / (1 - c)) ^ β := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hge1 hβ0
  change stronglyStarlikePhi3 A β c < 0
  rw [stronglyStarlikePhi3_apply]
  linarith

/-- The root $R_{\beta, \mathrm{Co}(A)} = \inf \{r \in (0, 1) \mid \Phi_3(r) = 0\}$ determining
the sharp radius of concavity of $\tilde{\mathcal{S}}^*(\beta)$ (Section 4 main theorem,
`main.tex:L329-L335`). -/
noncomputable def stronglyStarlikeRadius (A β : ℝ) : ℝ :=
  sInf {r ∈ Set.Ioo 0 1 | stronglyStarlikePhi3 A β r = 0}

/-- Definitional unfolding of `stronglyStarlikeRadius`. -/
theorem stronglyStarlikeRadius_def (A β : ℝ) :
    stronglyStarlikeRadius A β = sInf {r ∈ Set.Ioo 0 1 | stronglyStarlikePhi3 A β r = 0} := by rfl

/-- Existence, uniqueness, least-root property, and strict sign-splitting of
`stronglyStarlikeRadius A β` on `(0, 1)` for all `1 < A` and `0 ≤ β ≤ 1`. -/
theorem stronglyStarlikeRadius_spec {A : ℝ} (hA : 1 < A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    stronglyStarlikeRadius A β ∈ Set.Ioo 0 1 ∧
      IsLeast {r ∈ Set.Ioo 0 1 | stronglyStarlikePhi3 A β r = 0}
        (stronglyStarlikeRadius A β) ∧
      (∀ r ∈ Set.Ioo 0 1, stronglyStarlikePhi3 A β r = 0 ↔ r = stronglyStarlikeRadius A β) ∧
      (∀ r ∈ Set.Ico 0 (stronglyStarlikeRadius A β), 0 < stronglyStarlikePhi3 A β r) ∧
      ∀ r ∈ Set.Ioo (stronglyStarlikeRadius A β) 1, stronglyStarlikePhi3 A β r < 0 := by
  let c : ℝ := A / (A + 1)
  have hc_Ioo : c ∈ Set.Ioo 0 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hΦ0 : 0 < stronglyStarlikePhi3 A β 0 := by
    rw [stronglyStarlikePhi3_zero]
    linarith
  obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ :=
    exists_unique_isLeast_root_Ioo_of_strictAntiOn
      (continuousOn_stronglyStarlikePhi3 A β)
      (strictAntiOn_stronglyStarlikePhi3 (by linarith : -1 < A) hβ0 hβ1)
      hΦ0 ⟨c, hc_Ioo, (stronglyStarlikePhi3_div_lt_zero hA hβ0).le⟩
  have hset_eq : {r ∈ Set.Ioo 0 1 | stronglyStarlikePhi3 A β r = 0} = {r₀} := by
    ext r
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hr, h0⟩ ↦ (huniq r hr).mp h0, fun h ↦ h ▸ ⟨hr₀, hleast.1.2⟩⟩
  have hR_eq : stronglyStarlikeRadius A β = r₀ := by
    rw [stronglyStarlikeRadius_def, hset_eq, csInf_singleton]
  rw [hR_eq]
  exact ⟨hr₀, hset_eq ▸ isLeast_singleton, huniq, hpos, hneg⟩

/-- Evaluation at the sharp radius: `stronglyStarlikePhi3 A β (stronglyStarlikeRadius A β) = 0`
for all `1 < A` and `0 ≤ β ≤ 1`. -/
theorem stronglyStarlikePhi3_stronglyStarlikeRadius {A β : ℝ} (hA : 1 < A)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    stronglyStarlikePhi3 A β (stronglyStarlikeRadius A β) = 0 :=
  (stronglyStarlikeRadius_spec hA hβ0 hβ1).2.1.1.2

/-- `ExistsUnique` characterization of the root of `stronglyStarlikePhi3 A β` in `(0, 1)`. -/
theorem existsUnique_root_stronglyStarlikePhi3 {A : ℝ} (hA : 1 < A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ∃! r, r ∈ Set.Ioo 0 1 ∧ stronglyStarlikePhi3 A β r = 0 := by
  obtain ⟨hmem, hleast, huniq, -, -⟩ := stronglyStarlikeRadius_spec hA hβ0 hβ1
  exact ⟨stronglyStarlikeRadius A β, ⟨hmem, hleast.1.2⟩, fun r hr ↦ (huniq r hr.1).mp hr.2⟩

private lemma differentiableOn_stronglyStarlikeExtremalKernel (β : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ((1 - w) / (1 + w)) ^ (β : ℂ)) (Metric.ball 0 1) := by
  intro w hw
  have hneg : -w ∈ Metric.ball (0 : ℂ) 1 := by simpa using hw
  have hrew : (1 - w) / (1 + w) = (1 + (-w)) / (1 - (-w)) := by ring
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1add : 1 + w ≠ 0 := one_add_ne_zero_of_norm_lt_one hw1
  have hu_at : HasDerivAt (fun u : ℂ ↦ (1 - u) / (1 + u)) (-2 / (1 + w) ^ 2) w := by
    refine (((hasDerivAt_id' w).const_sub 1).fun_div ((hasDerivAt_id' w).const_add 1)
      h1add).congr_deriv ?_
    field_simp [h1add]
    ring
  have hslit : (1 - w) / (1 + w) ∈ Complex.slitPlane := by
    rw [hrew]
    exact mem_slitPlane_one_add_div_one_sub hneg
  exact (hu_at.cpow_const hslit).differentiableAt.differentiableWithinAt

/-- Existence of the holomorphic logarithmic primitive `H` on `Metric.ball (0 : ℂ) 1` with
`H 0 = 0` and derivative `dslope (fun w ↦ ((1 - w) / (1 + w)) ^ β) 0`. -/
theorem exists_stronglyStarlikeExtremalLog (β : ℝ) :
    ∃ H : ℂ → ℂ, H 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt H (dslope (fun w : ℂ ↦ ((1 - w) / (1 + w)) ^ (β : ℂ)) 0 z) z := by
  have hq : DifferentiableOn ℂ (dslope (fun w : ℂ ↦ ((1 - w) / (1 + w)) ^ (β : ℂ)) 0)
      (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (differentiableOn_stronglyStarlikeExtremalKernel β)
  obtain ⟨H₀, hH₀⟩ := hq.isExactOn_ball
  exact ⟨fun z ↦ H₀ z - H₀ 0, sub_self _, fun z hz ↦ (hH₀ z hz).sub_const (H₀ 0)⟩

/-- The extremal witness $f_\beta \in \tilde{\mathcal{S}}^*(\beta)$ constructed via the
holomorphic primitive on `Metric.ball (0 : ℂ) 1` so that $f_\beta(0) = 0$, $f_\beta'(0) = 1$, and
$z f_\beta'(z) / f_\beta(z) = ((1 - z) / (1 + z))^\beta$. -/
noncomputable def stronglyStarlikeExtremal (β : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((exists_stronglyStarlikeExtremalLog β).choose z)

/-- At the origin, `stronglyStarlikeExtremal β 0 = 0`. -/
@[simp]
theorem stronglyStarlikeExtremal_zero (β : ℝ) : stronglyStarlikeExtremal β 0 = 0 := by
  simp [stronglyStarlikeExtremal]

private lemma hasDerivAt_stronglyStarlikeExtremal (β : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (stronglyStarlikeExtremal β)
      (Complex.exp ((exists_stronglyStarlikeExtremalLog β).choose z) *
        ((1 - z) / (1 + z)) ^ (β : ℂ)) z := by
  let H : ℂ → ℂ := (exists_stronglyStarlikeExtremalLog β).choose
  have hH_at : HasDerivAt H (dslope (fun w : ℂ ↦ ((1 - w) / (1 + w)) ^ (β : ℂ)) 0 z) z :=
    (exists_stronglyStarlikeExtremalLog β).choose_spec.2 z hz
  let φ : ℂ → ℂ := fun w ↦ ((1 - w) / (1 + w)) ^ (β : ℂ)
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hmul : z * dslope φ 0 z = φ z - 1 := by
    have hs := sub_smul_dslope φ 0 z
    rwa [sub_zero, smul_eq_mul, hφ0] at hs
  have hd : HasDerivAt (stronglyStarlikeExtremal β)
      (1 * Complex.exp (H z) + z * (Complex.exp (H z) * dslope φ 0 z)) z :=
    (hasDerivAt_id' z).fun_mul hH_at.cexp
  refine hd.congr_deriv ?_
  calc 1 * Complex.exp (H z) + z * (Complex.exp (H z) * dslope φ 0 z)
      = Complex.exp (H z) * (1 + z * dslope φ 0 z) := by ring
    _ = Complex.exp (H z) * φ z := by
        rw [hmul]
        ring

/-- `stronglyStarlikeExtremal β` belongs to `Complex.IsNormalizedAnalytic` for all `β : ℝ`. -/
theorem isNormalizedAnalytic_stronglyStarlikeExtremal (β : ℝ) :
    Complex.IsNormalizedAnalytic (stronglyStarlikeExtremal β) := by
  refine Complex.isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦
    (hasDerivAt_stronglyStarlikeExtremal β hz).differentiableAt.differentiableWithinAt,
    stronglyStarlikeExtremal_zero β, ?_⟩
  rw [(hasDerivAt_stronglyStarlikeExtremal β (mem_ball_self one_pos)).deriv,
    (exists_stronglyStarlikeExtremalLog β).choose_spec.1]
  simp

/-- Exact normalized logarithmic derivative of `stronglyStarlikeExtremal β` on
`Metric.ball (0 : ℂ) 1`:
`Complex.logDerivNormalized (stronglyStarlikeExtremal β) z = ((1 - z) / (1 + z)) ^ (β : ℂ)`. -/
theorem logDerivNormalized_stronglyStarlikeExtremal (β : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.logDerivNormalized (stronglyStarlikeExtremal β) z = ((1 - z) / (1 + z)) ^ (β : ℂ) := by
  have hnorm := isNormalizedAnalytic_stronglyStarlikeExtremal β
  have hdslope : dslope (stronglyStarlikeExtremal β) 0 z =
      Complex.exp ((exists_stronglyStarlikeExtremalLog β).choose z) := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hnorm.dslope_zero, (exists_stronglyStarlikeExtremalLog β).choose_spec.1,
        Complex.exp_zero]
    · rw [hnorm.dslope_eq_div hz0]
      simp [stronglyStarlikeExtremal, mul_div_cancel_left₀ _ hz0]
  have hdslope_ne : dslope (stronglyStarlikeExtremal β) 0 z ≠ 0 := by
    rw [hdslope]
    exact Complex.exp_ne_zero _
  rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz hdslope_ne,
    (hasDerivAt_stronglyStarlikeExtremal β hz).deriv, hdslope,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- For `0 ≤ β ≤ 1`, `stronglyStarlikeExtremal β` belongs to `IsStronglyStarlike β`. -/
theorem isStronglyStarlike_stronglyStarlikeExtremal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsStronglyStarlike β (stronglyStarlikeExtremal β) := by
  have hnorm := isNormalizedAnalytic_stronglyStarlikeExtremal β
  refine ⟨hβ0, hβ1, hnorm, fun z hz ↦ ?_,
    Complex.isSubordinate_iff.mpr ⟨-id, Complex.isSchwarzMap_neg_id, fun z hz ↦ ?_⟩⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · rw [hnorm.dslope_zero]
      exact one_ne_zero
    · rw [hnorm.dslope_eq_div hz0]
      exact div_ne_zero (mul_ne_zero hz0 (Complex.exp_ne_zero _)) hz0
  · rw [logDerivNormalized_stronglyStarlikeExtremal β hz, Function.comp_apply,
      stronglyStarlikeTarget_apply]
    simp only [Pi.neg_apply, id_eq]
    congr 1
    ring

/-- Radial evaluation of `(concavityFun A (stronglyStarlikeExtremal β) (-(r : ℂ))).re` for
`0 ≤ r < 1`: it equals `stronglyStarlikePhi3 A β r / (A - 1)`. -/
theorem re_concavityFun_stronglyStarlikeExtremal_neg_ofReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {A β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (concavityFun A (stronglyStarlikeExtremal β) (-(r : ℂ))).re =
      stronglyStarlikePhi3 A β r / (A - 1) := by
  let f := stronglyStarlikeExtremal β
  have hnorm := isNormalizedAnalytic_stronglyStarlikeExtremal β
  have hz_ball : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hsch : Complex.IsSchlicht f := by
    refine Complex.isSchlicht_of_re_logDerivNormalized_pos hnorm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rcases eq_or_ne z 0 with rfl | hz0
      · rw [hnorm.dslope_zero]
        exact one_ne_zero
      · rw [hnorm.dslope_eq_div hz0]
        exact div_ne_zero (mul_ne_zero hz0 (Complex.exp_ne_zero _)) hz0
    · rw [logDerivNormalized_stronglyStarlikeExtremal β hz]
      have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
      have hrew : (1 - z) / (1 + z) = (1 + (-z)) / (1 - (-z)) := by ring
      rw [hrew]
      exact re_stronglyStarlikeTarget_pos hβ0 hβ1 hneg
  have hdf : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 := fun w hw ↦ by
    rw [(hasDerivAt_stronglyStarlikeExtremal β hw).deriv]
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hu_ne : (1 - w) / (1 + w) ≠ 0 :=
      div_ne_zero (one_sub_ne_zero_of_norm_lt_one hw1) (one_add_ne_zero_of_norm_lt_one hw1)
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hu_ne))
  have hid := one_add_mul_deriv_deriv_div_eq_of_logDerivNormalized_eq_cpow hnorm hsch hdf
    Complex.isSchwarzMap_neg_id
    (fun w hw ↦ by
      rw [logDerivNormalized_stronglyStarlikeExtremal β hw]
      simp only [Pi.neg_apply, id_eq]
      congr 1
      ring)
    hz_ball
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hquot_real : (1 + (-id) (-(r : ℂ))) / (1 - (-id) (-(r : ℂ))) =
      (((1 + r) / (1 - r) : ℝ) : ℂ) := by
    simp only [Pi.neg_apply, id_eq, neg_neg]
    push_cast
    field_simp [h1r_pos.ne']
  have hcpow_real : ((1 + (-id) (-(r : ℂ))) / (1 - (-id) (-(r : ℂ)))) ^ (β : ℂ) =
      ((((1 + r) / (1 - r)) ^ β : ℝ) : ℂ) := by
    rw [hquot_real, Complex.ofReal_cpow (div_nonneg h1pr_pos.le h1r_pos.le) β]
  have hd_neg_id : deriv (-id : ℂ → ℂ) (-(r : ℂ)) = -1 := ((hasDerivAt_id (-(r : ℂ))).neg).deriv
  have hsecond_real : 2 * (β : ℂ) * (-(r : ℂ) * deriv (-id) (-(r : ℂ)) /
      (1 - (-id) (-(r : ℂ)) ^ 2)) = ((2 * β * r / (1 - r ^ 2) : ℝ) : ℂ) := by
    rw [hd_neg_id]
    simp only [Pi.neg_apply, id_eq, neg_neg]
    push_cast
    field_simp [h1r2_ne]
  have hre_id : (1 + (-(r : ℂ)) * (deriv (deriv f) (-(r : ℂ)) / deriv f (-(r : ℂ)))).re =
      ((1 + r) / (1 - r)) ^ β + 2 * β * r / (1 - r ^ 2) := by
    change (1 + (-(r : ℂ)) * (deriv (deriv (stronglyStarlikeExtremal β)) (-(r : ℂ)) /
      deriv (stronglyStarlikeExtremal β) (-(r : ℂ)))).re = _
    rw [hid, hcpow_real, hsecond_real, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  rw [re_concavityFun_neg_ofReal hr0 hr1, hre_id, stronglyStarlikePhi3_apply]
  field_simp [h1r2_ne]
  ring

/-- Strict negativity of `(concavityFun A (stronglyStarlikeExtremal β) (-(r : ℂ))).re` on
`Set.Ioo (stronglyStarlikeRadius A β) 1` for `1 < A` and `0 ≤ β ≤ 1`. -/
theorem re_concavityFun_stronglyStarlikeExtremal_neg_lt_zero {A β r : ℝ} (hA : 1 < A)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr : r ∈ Set.Ioo (stronglyStarlikeRadius A β) 1) :
    (concavityFun A (stronglyStarlikeExtremal β) (-(r : ℂ))).re < 0 := by
  obtain ⟨hR, -, -, -, hneg⟩ := stronglyStarlikeRadius_spec hA hβ0 hβ1
  rw [re_concavityFun_stronglyStarlikeExtremal_neg_ofReal (hR.1.trans hr.1).le hr.2 hβ0 hβ1]
  exact div_neg_of_neg_of_pos (hneg r hr) (sub_pos.mpr hA)

end StronglyStarlikeRadiusAndExtremal

/-! ### Sharp radius of concavity for $\tilde{\mathcal{S}}^*(\beta)$ and source counterexample -/

section StronglyStarlikeMain

/-- **Sharp radius of concavity for strongly starlike functions of order $\beta$** (Section 4 main
theorem, `main.tex:L329-L335`). For every `1 < A` and `0 ≤ β ≤ 1`, the radius of concavity
`radiusOfConcavity A {f | IsStronglyStarlike β f}` equals `stronglyStarlikeRadius A β`, every
`f ∈ IsStronglyStarlike β` satisfies `IsConcaveAtRadius A f (stronglyStarlikeRadius A β)`, and no
larger radius in `Set.Ioc (stronglyStarlikeRadius A β) 1` is admissible. -/
theorem radiusOfConcavity_stronglyStarlike {A : ℝ} (hA : 1 < A) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    radiusOfConcavity A {f | IsStronglyStarlike β f} = stronglyStarlikeRadius A β ∧
      (∀ f, IsStronglyStarlike β f → IsConcaveAtRadius A f (stronglyStarlikeRadius A β)) ∧
      ∀ r ∈ Set.Ioc (stronglyStarlikeRadius A β) 1,
        ¬ ∀ f, IsStronglyStarlike β f → IsConcaveAtRadius A f r := by
  let R : ℝ := stronglyStarlikeRadius A β
  obtain ⟨hR, -, -, hpos, -⟩ := stronglyStarlikeRadius_spec hA hβ0 hβ1
  have hconc : ∀ f ∈ {f | IsStronglyStarlike β f}, IsConcaveAtRadius A f R := by
    intro f hf
    refine isConcaveAtRadius_of_upper_bound
      (U := fun s ↦ ((1 + s) / (1 - s)) ^ β + 2 * β * s / (1 - s ^ 2))
      hA hR.2.le
      (fun _ hz ↦ hf.deriv_ne_zero (Metric.ball_subset_ball hR.2.le hz))
      (fun _ hz ↦ re_one_add_mul_deriv_deriv_div_le_of_isStronglyStarlike hf
        ((mem_ball_zero_iff.mp hz).trans hR.2) rfl)
      (fun s hs ↦ ?_)
    have hΦs := hpos s hs
    rw [stronglyStarlikePhi3_apply] at hΦs
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2.trans hR.2]
    have h4 : 4 * s * β / (1 - s ^ 2) = 2 * (2 * β * s / (1 - s ^ 2)) := by ring
    linarith
  simpa only [Set.mem_ofPred_eq] using
    radiusOfConcavity_eq_of_extremal_neg_radial hR le_rfl hconc
      (isStronglyStarlike_stronglyStarlikeExtremal hβ0 hβ1)
      fun s hs ↦ re_concavityFun_stronglyStarlikeExtremal_neg_lt_zero hA hβ0 hβ1 hs

/-- **Counterexample to the source sharpness witness $f_\lambda$:** for every `1 ≤ n`, `β : ℝ`,
and `lam : ℝ`, the monomial $f_\lambda(z) = \frac{\lambda}{n(n+1)} z^{n+1}$ has vanishing
derivative at `0` and therefore does not belong to `IsStronglyStarlike β`. -/
theorem not_isStronglyStarlike_paperWitness {n : ℕ} (hn : 1 ≤ n) (β lam : ℝ) :
    ¬ IsStronglyStarlike β
      (fun z : ℂ ↦ ((lam / ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * z ^ (n + 1)) := by
  intro hf
  have hd0 := hf.isNormalizedAnalytic.deriv_zero
  let c : ℂ := ((lam / ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hd : HasDerivAt (fun z : ℂ ↦ c * z ^ (n + 1)) (c * ((n + 1 : ℕ) * (0 : ℂ) ^ n)) 0 :=
    ((hasDerivAt_pow (n + 1) (0 : ℂ)).const_mul c)
  rw [hd.deriv, zero_pow (by omega), mul_zero, mul_zero] at hd0
  exact one_ne_zero hd0.symm

end StronglyStarlikeMain

end Papers.arxiv_2408_15544

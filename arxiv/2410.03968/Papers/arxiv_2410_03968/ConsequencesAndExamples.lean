module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v3), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_03968.GameFormulation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log Characterization, Temperature Scaling, Game Sampling, and Errata (`arXiv:2410.03968v3`)

This module formalizes the consequences of the general $f$-Decoding Game, the temperature-scaling
family, the Game sampling procedure, and the genuine-carrier counterexamples accompanying the
errata notes for *Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies*
by Sijin Chen, Omar Hagrass, and Jason M. Klusowski (`arXiv:2410.03968v3`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2410_03968.inv_deriv_eq_id_iff_eq_log_add_const`,
  `Papers.arxiv_2410_03968.inv_deriv_eq_id_on_Ioi_iff_eq_log_add_const`,
  `Papers.arxiv_2410_03968.inv_deriv_eq_mul_id_iff_eq_inv_mul_log_add_const`:
  characterizations of `Real.log` (up to constants and positive scale) from the reciprocal
  derivative identity $1 / f'(x) = x$.
- `Papers.arxiv_2410_03968.tempObjective`,
  `Papers.arxiv_2410_03968.hasDerivAt_tempObjective`,
  `Papers.arxiv_2410_03968.inv_deriv_tempObjective_eq_exp`,
  `Papers.arxiv_2410_03968.inv_deriv_tempObjective`,
  `Papers.arxiv_2410_03968.strictMonoOn_tempObjective`,
  `Papers.arxiv_2410_03968.strictConcaveOn_tempObjective`,
  `Papers.arxiv_2410_03968.tendsto_tempObjective_nhdsNE_one`,
  `Papers.arxiv_2410_03968.tendsto_tempObjective_nhdsGT_zero_atBot`,
  `Papers.arxiv_2410_03968.satisfiesGenObjectiveAss_tempObjective_of_lt_one`:
  analytic properties of $f_\tau(x) = \frac{x^{1 - 1/\tau} - 1}{1 - 1/\tau}$ and its $\tau \to 1$
  logarithmic limit.
- `Papers.arxiv_2410_03968.gameSamplingThresholdSum`,
  `Papers.arxiv_2410_03968.gameSamplingCutoff`,
  `Papers.arxiv_2410_03968.gameSamplingDist`,
  `Papers.arxiv_2410_03968.gameSamplingThresholdSum_eq_firstOrderSum`,
  `Papers.arxiv_2410_03968.tendsto_gameSamplingThresholdSum_nhdsNE_one`:
  Game sampling threshold sum, cutoff, output simplex distribution, exact match with the
  first-order temperature-scaling threshold sum, and continuity as $\tau \to 1$.
- `Papers.arxiv_2410_03968.printedAlg1ThresholdSum`,
  `Papers.arxiv_2410_03968.printedGameSamplingSum_neg`,
  `Papers.arxiv_2410_03968.errataSimplex`,
  `Papers.arxiv_2410_03968.flatTopLog`,
  `Papers.arxiv_2410_03968.errata_flatTopLog_zero_denom`,
  `Papers.arxiv_2410_03968.smoothCappedLog`,
  `Papers.arxiv_2410_03968.errata_smoothFlatTop_zero_deriv`:
  compiling counterexamples on genuine probability-simplex carriers.

## Source correspondence

- `theory.tex:116–118`: exclusive connection between log-likelihood and probability rescaling
  via $1 / f'(x) = x$.
- `theory.tex:120` (and Footnote 3): temperature-scaling objective
  $f(x) = \frac{x^{1 - 1/\tau} - 1}{1 - 1/\tau}$, reciprocal derivative $x^{1/\tau}$, and limit
  $\lim_{\tau \to 1} f(x) = \log x$.
- `experiments.tex:3–19` (`\label{alg:game_sampling}`, Algorithm 1): Game sampling cutoff and
  truncated temperature-rescaled distribution.

## Formalization Notes

- `experiments.tex:12`: the printed temperature-branch sum writes $(\hat p_i / \hat p_I)^{1-1/\tau}$
  with inverted ratio, which is strictly negative whenever $\hat p_1 > \hat p_2 > 0$ and
  $\tau \in (0, 1) \cup (1, \infty)$ (`printedGameSamplingSum_neg`); the derivation from
  Corollary 3.8 gives $(\hat p_I / \hat p_i)^{1-1/\tau}$ (`gameSamplingThresholdSum`).
- `theory.tex:73–88` (Assumption 3.6 and Theorem 3.7): non-decreasing concave objectives with a
  flat plateau can satisfy Assumption 3.6 literally while $f(\hat p_1) - f(\hat p_1 - \epsilon) = 0$
  (`errata_flatTopLog_zero_denom`).
- `theory.tex:89–92` (Corollary 3.8): smooth non-decreasing concave objectives can have strictly
  positive finite differences $f(\hat p_i) - f(\hat p_i - \epsilon) > 0$ at all active coordinates
  while $f'(\hat p_1) = 0$ (`errata_smoothFlatTop_zero_deriv`).
See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set
open scoped Topology

/-! ### Exclusive Advantage of Log-Likelihood -/

section LogCharacterization

/-- On `(0, ∞)`, a function `f` has nonzero derivative satisfying `(deriv f x)⁻¹ = c * x` for a
positive constant `c` if and only if `f x = c⁻¹ * Real.log x + C` for some constant `C`. -/
theorem inv_deriv_eq_mul_id_iff_eq_inv_mul_log_add_const (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∀ x ∈ Set.Ioi 0, deriv f x ≠ 0 ∧ (deriv f x)⁻¹ = c * x) ↔
      ∃ C : ℝ, ∀ x ∈ Set.Ioi 0, f x = c⁻¹ * Real.log x + C := by
  constructor
  · intro h
    let g : ℝ → ℝ := fun x ↦ f x - c⁻¹ * Real.log x
    have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := by
      intro x hx
      have hx_pos : 0 < x := hx
      obtain ⟨hne, hinv⟩ := h x hx
      have hdf : deriv f x = c⁻¹ * x⁻¹ := by
        have h1 : deriv f x = (c * x)⁻¹ := inv_eq_iff_eq_inv.mp hinv
        rw [h1, mul_inv]
      have hf_at : HasDerivAt f (c⁻¹ * x⁻¹) x := by
        rw [← hdf]
        exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
      have hlog_at : HasDerivAt (fun y ↦ c⁻¹ * Real.log y) (c⁻¹ * x⁻¹) x :=
        (Real.hasDerivAt_log hx_pos.ne').const_mul c⁻¹
      have hsub := hf_at.fun_sub hlog_at
      rw [sub_self] at hsub
      exact hsub
    have hg_diff : DifferentiableOn ℝ g (Set.Ioi 0) :=
      fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
    have hg_zero : Set.EqOn (deriv g) 0 (Set.Ioi 0) :=
      fun x hx ↦ (hg_deriv x hx).deriv
    refine ⟨f 1, fun x hx ↦ ?_⟩
    have heq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff hg_zero hx
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    simp only [g, Real.log_one, mul_zero, sub_zero] at heq
    linarith
  · rintro ⟨C, hC⟩ x hx
    have hx_pos : 0 < x := hx
    have hev : f =ᶠ[𝓝 x] fun y ↦ c⁻¹ * Real.log y + C :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun y hy ↦ hC y hy
    have hderiv : HasDerivAt f (c⁻¹ * x⁻¹) x := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      simpa using ((Real.hasDerivAt_log hx_pos.ne').const_mul c⁻¹).add_const C
    rw [hderiv.deriv]
    refine ⟨mul_ne_zero (inv_ne_zero hc.ne') (inv_ne_zero hx_pos.ne'), ?_⟩
    rw [mul_inv, inv_inv, inv_inv]

/-- On `(0, ∞)`, a function `f` has nonzero derivative satisfying `(deriv f x)⁻¹ = x` if and only
if `f` equals `Real.log` up to an additive constant. -/
theorem inv_deriv_eq_id_on_Ioi_iff_eq_log_add_const (f : ℝ → ℝ) :
    (∀ x ∈ Set.Ioi 0, deriv f x ≠ 0 ∧ (deriv f x)⁻¹ = x) ↔
      ∃ C : ℝ, ∀ x ∈ Set.Ioi 0, f x = Real.log x + C := by
  simpa using inv_deriv_eq_mul_id_iff_eq_inv_mul_log_add_const f zero_lt_one

/-- On the probability domain `(0, 1]`, a differentiable function `f` has nonzero derivative
satisfying `(deriv f x)⁻¹ = c * x` for `c > 0` if and only if `f x = c⁻¹ * Real.log x + C` on
`(0, 1]` for some constant `C`. -/
theorem inv_deriv_eq_mul_id_on_Ioc_iff_eq_inv_mul_log_add_const {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ Set.Ioc 0 1, DifferentiableAt ℝ f x) :
    (∀ x ∈ Set.Ioc 0 1, deriv f x ≠ 0 ∧ (deriv f x)⁻¹ = c * x) ↔
      ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 1, f x = c⁻¹ * Real.log x + C := by
  constructor
  · intro h
    let g : ℝ → ℝ := fun x ↦ f x - c⁻¹ * Real.log x
    have hg_at : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt g 0 x := by
      intro x hx
      obtain ⟨_, hinv⟩ := h x hx
      have hdf : deriv f x = c⁻¹ * x⁻¹ := by
        rw [inv_eq_iff_eq_inv.mp hinv, mul_inv]
      have hf_at : HasDerivAt f (c⁻¹ * x⁻¹) x := by
        rw [← hdf]
        exact (hf x hx).hasDerivAt
      have hlog_at : HasDerivAt (fun y ↦ c⁻¹ * Real.log y) (c⁻¹ * x⁻¹) x :=
        (Real.hasDerivAt_log hx.1.ne').const_mul c⁻¹
      have hsub := hf_at.fun_sub hlog_at
      rw [sub_self] at hsub
      exact hsub
    have hg_cont : ContinuousOn g (Set.Ioc 0 1) :=
      fun x hx ↦ (hg_at x hx).continuousAt.continuousWithinAt
    have hint_sub : interior (Set.Ioc (0 : ℝ) 1) ⊆ Set.Ioc 0 1 := interior_subset
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ioc 0 1)) :=
      fun x hx ↦ (hg_at x (hint_sub hx)).differentiableAt.differentiableWithinAt
    have hg_le : ∀ x ∈ interior (Set.Ioc (0 : ℝ) 1), deriv g x ≤ 0 :=
      fun x hx ↦ le_of_eq (hg_at x (hint_sub hx)).deriv
    have hg_ge : ∀ x ∈ interior (Set.Ioc (0 : ℝ) 1), 0 ≤ deriv g x :=
      fun x hx ↦ ge_of_eq (hg_at x (hint_sub hx)).deriv
    have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    refine ⟨f 1, fun x hx ↦ ?_⟩
    have hle1 := (convex_Ioc 0 1).image_sub_le_mul_sub_of_deriv_le hg_cont hg_diff hg_le
      x hx 1 h1_mem hx.2
    have hle2 := (convex_Ioc 0 1).mul_sub_le_image_sub_of_le_deriv hg_cont hg_diff hg_ge
      x hx 1 h1_mem hx.2
    have hgx : g 1 - g x = 0 := by linarith
    simp only [g, Real.log_one, mul_zero, sub_zero] at hgx
    linarith
  · rintro ⟨C, hC⟩ x hx
    have hu : UniqueDiffWithinAt ℝ (Set.Ioc 0 1) x := uniqueDiffOn_Ioc 0 1 x hx
    have hlog_within : HasDerivWithinAt (fun y ↦ c⁻¹ * Real.log y + C) (c⁻¹ * x⁻¹)
        (Set.Ioc 0 1) x := by
      simpa using (((Real.hasDerivAt_log hx.1.ne').const_mul c⁻¹).add_const C).hasDerivWithinAt
    have hf_within : HasDerivWithinAt f (c⁻¹ * x⁻¹) (Set.Ioc 0 1) x :=
      hlog_within.congr (fun y hy ↦ hC y hy) (hC x hx)
    have hderiv_eq : deriv f x = c⁻¹ * x⁻¹ :=
      (((hf x hx).hasDerivAt.hasDerivWithinAt).derivWithin hu).symm.trans
        (hf_within.derivWithin hu)
    rw [hderiv_eq]
    refine ⟨mul_ne_zero (inv_ne_zero hc.ne') (inv_ne_zero hx.1.ne'), ?_⟩
    rw [mul_inv, inv_inv, inv_inv]

/-- On the probability domain `(0, 1]`, a differentiable function `f` has nonzero derivative
satisfying `(deriv f x)⁻¹ = x` if and only if `f` equals `Real.log` up to an additive constant. -/
theorem inv_deriv_eq_id_iff_eq_log_add_const {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioc 0 1, DifferentiableAt ℝ f x) :
    (∀ x ∈ Set.Ioc 0 1, deriv f x ≠ 0 ∧ (deriv f x)⁻¹ = x) ↔
      ∃ C : ℝ, ∀ x ∈ Set.Ioc 0 1, f x = Real.log x + C := by
  simpa using inv_deriv_eq_mul_id_on_Ioc_iff_eq_inv_mul_log_add_const zero_lt_one hf

end LogCharacterization

/-! ### Temperature Scaling Objective -/

section TemperatureScaling

/-- Tsallis / Box–Cox temperature-scaling objective
$f_\tau(x) = \frac{x^{1 - 1/\tau} - 1}{1 - 1/\tau}$. -/
noncomputable def tempObjective (τ x : ℝ) : ℝ :=
  (x ^ (1 - 1 / τ) - 1) / (1 - 1 / τ)

lemma tempObjective_def (τ x : ℝ) :
    tempObjective τ x = (x ^ (1 - 1 / τ) - 1) / (1 - 1 / τ) := by
  rfl

@[simp]
lemma tempObjective_one (τ : ℝ) : tempObjective τ 1 = 0 := by
  simp [tempObjective]

private lemma one_sub_one_div_ne_zero {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    1 - 1 / τ ≠ 0 := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  intro hsub
  have hdiv : 1 / τ = 1 := by linarith
  rw [one_div] at hdiv
  exact hτ1 (inv_eq_one.mp hdiv)

/-- At every `x > 0`, the derivative of `tempObjective τ` for `0 < τ` and `τ ≠ 1` is
`x ^ (-1 / τ)`. -/
theorem hasDerivAt_tempObjective {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tempObjective τ) (x ^ (-1 / τ)) x := by
  have hp : 1 - 1 / τ ≠ 0 := one_sub_one_div_ne_zero hτ hτ1
  have hrpow :=
    ((Real.hasDerivAt_rpow_const (p := 1 - 1 / τ) (Or.inl hx.ne')).sub_const 1).div_const
      (1 - 1 / τ)
  have hval : (1 - 1 / τ) * x ^ (1 - 1 / τ - 1) / (1 - 1 / τ) = x ^ (-1 / τ) := by
    rw [mul_div_cancel_left₀ _ hp]
    congr 1
    ring
  rw [hval] at hrpow
  exact hrpow

/-- Explicit derivative formula `deriv (tempObjective τ) x = x ^ (-1 / τ)` on `(0, ∞)`. -/
theorem deriv_tempObjective {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) {x : ℝ} (hx : 0 < x) :
    deriv (tempObjective τ) x = x ^ (-1 / τ) :=
  (hasDerivAt_tempObjective hτ hτ1 hx).deriv

/-- The derivative of `tempObjective τ` is strictly positive on `(0, ∞)`. -/
theorem deriv_tempObjective_pos {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) {x : ℝ} (hx : 0 < x) :
    0 < deriv (tempObjective τ) x := by
  rw [deriv_tempObjective hτ hτ1 hx]
  exact Real.rpow_pos_of_pos hx (-1 / τ)

/-- Exponential form `(deriv (tempObjective τ) x)⁻¹ = Real.exp (Real.log x / τ)` of the reciprocal
derivative on `(0, ∞)`. -/
theorem inv_deriv_tempObjective_eq_exp {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1)
    {x : ℝ} (hx : 0 < x) :
    (deriv (tempObjective τ) x)⁻¹ = Real.exp (Real.log x / τ) := by
  rw [deriv_tempObjective hτ hτ1 hx, Real.rpow_def_of_pos hx, ← Real.exp_neg]
  congr 1
  ring

/-- Power form `(deriv (tempObjective τ) x)⁻¹ = x ^ (1 / τ)` of the reciprocal derivative on
`(0, ∞)`, recovering temperature-scaled weights. -/
theorem inv_deriv_tempObjective {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) {x : ℝ} (hx : 0 < x) :
    (deriv (tempObjective τ) x)⁻¹ = x ^ (1 / τ) := by
  rw [inv_deriv_tempObjective_eq_exp hτ hτ1 hx, Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- For `0 < τ` and `τ ≠ 1`, `tempObjective τ` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_tempObjective {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    StrictMonoOn (tempObjective τ) (Set.Ioi 0) := by
  have hcont : ContinuousOn (tempObjective τ) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_tempObjective hτ hτ1 hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx
  exact deriv_tempObjective_pos hτ hτ1 hx

/-- For `0 < τ` and `τ ≠ 1`, `tempObjective τ` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_tempObjective {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (tempObjective τ) := by
  have hcont : ContinuousOn (tempObjective τ) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_tempObjective hτ hτ1 hx).continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  rw [deriv_tempObjective hτ hτ1 hx_pos, deriv_tempObjective hτ hτ1 hy_pos]
  have hneg : (-1 : ℝ) / τ = -(1 / τ) := neg_div τ 1
  rw [hneg, Real.rpow_neg hx_pos.le, Real.rpow_neg hy_pos.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx_pos (1 / τ))
    (Real.rpow_lt_rpow hx_pos.le hxy (one_div_pos.mpr hτ))

private lemma tendsto_one_sub_one_div_nhdsNE_one :
    Tendsto (fun τ : ℝ ↦ 1 - 1 / τ) (𝓝[≠] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun τ : ℝ ↦ 1 - 1 / τ) 1 :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
    have hlim : Tendsto (fun τ : ℝ ↦ 1 - 1 / τ) (𝓝 1) (𝓝 0) := by
      simpa using hcont.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hne0 : ∀ᶠ τ : ℝ in 𝓝[≠] 1, τ ≠ 0 :=
      (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne0, self_mem_nhdsWithin] with τ hτ0 hτ1
    simp only [mem_compl_iff, mem_singleton_iff] at hτ1 ⊢
    intro hsub
    have hdiv : 1 / τ = 1 := by linarith
    rw [one_div] at hdiv
    exact hτ1 (inv_eq_one.mp hdiv)

/-- For every `x > 0`, `tempObjective τ x` converges to `Real.log x` as `τ → 1` (`τ ≠ 1`). -/
theorem tendsto_tempObjective_nhdsNE_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun τ ↦ tempObjective τ x) (𝓝[≠] 1) (𝓝 (Real.log x)) := by
  have hderiv : HasDerivAt (fun p : ℝ ↦ x ^ p) (Real.log x) 0 := by
    have hexp : HasDerivAt (fun p : ℝ ↦ Real.exp (Real.log x * p)) (Real.log x) 0 := by
      have hraw := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log x)).exp
      rw [mul_zero, Real.exp_zero, one_mul, mul_one] at hraw
      exact hraw
    refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    exact Real.rpow_def_of_pos hx p
  have hslope : Tendsto (slope (fun p : ℝ ↦ x ^ p) 0) (𝓝[≠] 0) (𝓝 (Real.log x)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hcomp := hslope.comp tendsto_one_sub_one_div_nhdsNE_one
  refine hcomp.congr fun τ ↦ ?_
  simp [Function.comp_apply, slope_def_field, tempObjective]

/-- When `0 < τ < 1`, `tempObjective τ x → -∞` as `x → 0⁺`. -/
theorem tendsto_tempObjective_nhdsGT_zero_atBot {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    Tendsto (tempObjective τ) (𝓝[>] 0) atBot := by
  have hdiv_gt : 1 < 1 / τ := one_lt_one_div hτ hτ1
  have hp_neg : 1 - 1 / τ < 0 := by linarith
  have hinv_neg : (1 - 1 / τ)⁻¹ < 0 := inv_lt_zero.mpr hp_neg
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (1 - 1 / τ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hp_neg
  have hsub : Tendsto (fun x : ℝ ↦ x ^ (1 - 1 / τ) - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-1) hrpow
  have hmul : Tendsto (fun x : ℝ ↦ (x ^ (1 - 1 / τ) - 1) * (1 - 1 / τ)⁻¹) (𝓝[>] 0) atBot :=
    Filter.Tendsto.atTop_mul_const_of_neg hinv_neg hsub
  refine hmul.congr fun x ↦ ?_
  rw [tempObjective_def]
  ring

/-- For `0 < τ < 1`, `tempObjective τ` satisfies the general-objective hypothesis
`SatisfiesGenObjectiveAss` in regime (i) whenever `SatisfiesLogBudget pHat ε` holds. -/
theorem satisfiesGenObjectiveAss_tempObjective_of_lt_one {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} {ε τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hbud : SatisfiesLogBudget pHat ε) :
    SatisfiesGenObjectiveAss (tempObjective τ) pHat ε := by
  rw [satisfiesLogBudget_iff] at hbud
  rw [satisfiesGenObjectiveAss_def]
  exact ⟨(strictMonoOn_tempObjective hτ hτ1.ne).monotoneOn,
    (strictConcaveOn_tempObjective hτ hτ1.ne).concaveOn,
    Or.inl ⟨hbud.1, hbud.2, tendsto_tempObjective_nhdsGT_zero_atBot hτ hτ1⟩⟩

end TemperatureScaling

/-! ### Game Sampling Procedure and Printed-Ratio Counterexample -/

section GameSampling

/-- Cumulative truncation sum $S_I$ for Game sampling:
$\sum_{i < I} \hat p_i \log(\hat p_i / \hat p_I)$ at $\tau = 1$, and
$(1 - 1/\tau)^{-1} \sum_{i < I} \hat p_i (1 - (\hat p_I / \hat p_i)^{1 - 1/\tau})$ for
$\tau \neq 1$. -/
noncomputable def gameSamplingThresholdSum {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (τ : ℝ)
    (I : Fin d) : ℝ :=
  if τ = 1 then
    ∑ i ∈ Finset.univ.filter (· < I),
      pHat.weights i * Real.log (pHat.weights i / pHat.weights I)
  else
    (1 - 1 / τ)⁻¹ * ∑ i ∈ Finset.univ.filter (· < I),
      pHat.weights i * (1 - (pHat.weights I / pHat.weights i) ^ (1 - 1 / τ))

lemma gameSamplingThresholdSum_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (τ : ℝ) (I : Fin d) :
    gameSamplingThresholdSum pHat τ I =
      if τ = 1 then
        ∑ i ∈ Finset.univ.filter (· < I),
          pHat.weights i * Real.log (pHat.weights i / pHat.weights I)
      else
        (1 - 1 / τ)⁻¹ * ∑ i ∈ Finset.univ.filter (· < I),
          pHat.weights i * (1 - (pHat.weights I / pHat.weights i) ^ (1 - 1 / τ)) := by
  rfl

@[simp]
lemma gameSamplingThresholdSum_one {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) :
    gameSamplingThresholdSum pHat 1 I =
      ∑ i ∈ Finset.univ.filter (· < I),
        pHat.weights i * Real.log (pHat.weights i / pHat.weights I) := by
  simp [gameSamplingThresholdSum]

lemma gameSamplingThresholdSum_of_ne_one {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {τ : ℝ}
    (hτ1 : τ ≠ 1) (I : Fin d) :
    gameSamplingThresholdSum pHat τ I =
      (1 - 1 / τ)⁻¹ * ∑ i ∈ Finset.univ.filter (· < I),
        pHat.weights i * (1 - (pHat.weights I / pHat.weights i) ^ (1 - 1 / τ)) := by
  rw [gameSamplingThresholdSum_def, ite_eq_right_iff.mpr fun h ↦ (hτ1 h).elim]

@[simp]
lemma gameSamplingThresholdSum_zero {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (τ : ℝ) :
    gameSamplingThresholdSum pHat τ 0 = 0 := by
  simp [gameSamplingThresholdSum]

/-- Support cutoff $\hat I = \max\{I : S_I \le \epsilon\}$ of Game sampling. -/
noncomputable def gameSamplingCutoff {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    (ε τ : ℝ) : Fin d :=
  if h : (Finset.univ.filter fun I : Fin d ↦
      gameSamplingThresholdSum pHat τ I ≤ ε).Nonempty then
    (Finset.univ.filter fun I : Fin d ↦
      gameSamplingThresholdSum pHat τ I ≤ ε).max' h
  else 0

lemma gameSamplingCutoff_def {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε τ : ℝ) :
    gameSamplingCutoff pHat ε τ =
      if h : (Finset.univ.filter fun I : Fin d ↦
          gameSamplingThresholdSum pHat τ I ≤ ε).Nonempty then
        (Finset.univ.filter fun I : Fin d ↦
          gameSamplingThresholdSum pHat τ I ≤ ε).max' h
      else 0 := by
  rfl

/-- For any nonnegative budget `0 ≤ ε`, `gameSamplingCutoff pHat ε τ` satisfies the threshold
bound and is the greatest index doing so. -/
theorem gameSamplingCutoff_spec {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) {ε : ℝ}
    (hε : 0 ≤ ε) (τ : ℝ) :
    gameSamplingThresholdSum pHat τ (gameSamplingCutoff pHat ε τ) ≤ ε ∧
      ∀ I : Fin d, gameSamplingThresholdSum pHat τ I ≤ ε → I ≤ gameSamplingCutoff pHat ε τ := by
  let S := Finset.univ.filter fun I : Fin d ↦ gameSamplingThresholdSum pHat τ I ≤ ε
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨mem_univ 0, by simp [hε]⟩⟩
  have hcut : gameSamplingCutoff pHat ε τ = S.max' hne := by
    simp [gameSamplingCutoff_def, S, hne]
  rw [hcut]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem S hne)).2,
    fun I hI ↦ Finset.le_max' S I (Finset.mem_filter.mpr ⟨mem_univ I, hI⟩)⟩

/-- Output probability distribution of Game sampling in `StdSimplex ℝ (Fin d)`, supported on
`{i | i ≤ gameSamplingCutoff pHat ε τ}` with weights proportional to `pHat.weights i` when `τ = 1`
and `(pHat.weights i) ^ (1 / τ)` when `τ ≠ 1`. -/
noncomputable def gameSamplingDist {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    (ε τ : ℝ) (hp : ∀ i : Fin d, 0 < pHat.weights i) : StdSimplex ℝ (Fin d) :=
  prefixNormalizedSimplex
    (fun i ↦ if τ = 1 then pHat.weights i else (pHat.weights i) ^ (1 / τ))
    (gameSamplingCutoff pHat ε τ)
    (fun i _ ↦ by
      by_cases hτ : τ = 1
      · simp [hτ, hp i]
      · simp [hτ, Real.rpow_pos_of_pos (hp i)])

lemma gameSamplingDist_def {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    (ε τ : ℝ) (hp : ∀ i : Fin d, 0 < pHat.weights i) :
    gameSamplingDist pHat ε τ hp =
      prefixNormalizedSimplex
        (fun i ↦ if τ = 1 then pHat.weights i else (pHat.weights i) ^ (1 / τ))
        (gameSamplingCutoff pHat ε τ)
        (fun i _ ↦ by
          by_cases hτ : τ = 1
          · simp [hτ, hp i]
          · simp [hτ, Real.rpow_pos_of_pos (hp i)]) := by
  rfl

/-- `gameSamplingDist` satisfies `IsPrefixProportional` with respect to the temperature-scaled
weights up to `gameSamplingCutoff pHat ε τ`. -/
theorem gameSamplingDist_isPrefixProportional {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    (ε τ : ℝ) (hp : ∀ i : Fin d, 0 < pHat.weights i) :
    IsPrefixProportional (gameSamplingDist pHat ε τ hp)
      (fun i ↦ if τ = 1 then pHat.weights i else (pHat.weights i) ^ (1 / τ))
      (gameSamplingCutoff pHat ε τ) :=
  prefixNormalizedSimplex_isPrefixProportional _ _ _

/-- At `τ = 1` on any strictly positive probability vector, `gameSamplingThresholdSum pHat 1 I`
equals the first-order threshold sum
$\sum_{i < I} \frac{\log \hat p_i - \log \hat p_I}{\log'(\hat p_i)}$ of `Real.log`. -/
theorem gameSamplingThresholdSum_one_eq_firstOrderLogSum {d : ℕ}
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i) (I : Fin d) :
    gameSamplingThresholdSum pHat 1 I =
      ∑ i ∈ Finset.univ.filter (· < I),
        (Real.log (pHat.weights i) - Real.log (pHat.weights I)) /
          deriv Real.log (pHat.weights i) := by
  rw [gameSamplingThresholdSum_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.deriv_log, div_inv_eq_mul, mul_comm,
    Real.log_div (hp i).ne' (hp I).ne']

/-- For `0 < τ` and `τ ≠ 1` on any strictly positive probability vector,
`gameSamplingThresholdSum pHat τ I` equals the first-order threshold sum
$\sum_{i < I} \frac{f_\tau(\hat p_i) - f_\tau(\hat p_I)}{f_\tau'(\hat p_i)}$
of `tempObjective τ`. -/
theorem gameSamplingThresholdSum_eq_firstOrderSum {d : ℕ}
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) (I : Fin d) :
    gameSamplingThresholdSum pHat τ I =
      ∑ i ∈ Finset.univ.filter (· < I),
        (tempObjective τ (pHat.weights i) - tempObjective τ (pHat.weights I)) /
          deriv (tempObjective τ) (pHat.weights i) := by
  rw [gameSamplingThresholdSum_of_ne_one pHat hτ1 I, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 0 < pHat.weights i := hp i
  have hI : 0 < pHat.weights I := hp I
  conv_rhs =>
    rw [div_eq_mul_inv, inv_deriv_tempObjective hτ hτ1 hi, tempObjective_def, tempObjective_def]
  have hdiv : (pHat.weights I / pHat.weights i) ^ (1 - 1 / τ) =
      (pHat.weights I) ^ (1 - 1 / τ) / (pHat.weights i) ^ (1 - 1 / τ) :=
    Real.div_rpow hI.le hi.le (1 - 1 / τ)
  have hpow2 : (pHat.weights i) ^ (1 - 1 / τ) * (pHat.weights i) ^ (1 / τ) = pHat.weights i := by
    rw [← Real.rpow_add hi]
    have hexp : 1 - 1 / τ + 1 / τ = (1 : ℝ) := by ring
    rw [hexp, Real.rpow_one]
  have hpow1 : pHat.weights i * ((pHat.weights i) ^ (1 - 1 / τ))⁻¹ =
      (pHat.weights i) ^ (1 / τ) :=
    (mul_inv_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hi _).ne').mpr (by linarith [hpow2])
  rw [hdiv]
  calc
    (1 - 1 / τ)⁻¹ * (pHat.weights i *
        (1 - (pHat.weights I) ^ (1 - 1 / τ) / (pHat.weights i) ^ (1 - 1 / τ)))
      = (1 - 1 / τ)⁻¹ * (pHat.weights i -
          (pHat.weights I) ^ (1 - 1 / τ) *
            (pHat.weights i * ((pHat.weights i) ^ (1 - 1 / τ))⁻¹)) := by
          ring
    _ = (1 - 1 / τ)⁻¹ * ((pHat.weights i) ^ (1 - 1 / τ) * (pHat.weights i) ^ (1 / τ) -
          (pHat.weights I) ^ (1 - 1 / τ) * (pHat.weights i) ^ (1 / τ)) := by
          rw [hpow1, hpow2]
    _ = (((pHat.weights i) ^ (1 - 1 / τ) - 1) / (1 - 1 / τ) -
          ((pHat.weights I) ^ (1 - 1 / τ) - 1) / (1 - 1 / τ)) *
          (pHat.weights i) ^ (1 / τ) := by
          ring

/-- Under `IsSortedPosSimplex pHat` and `0 < τ`, `gameSamplingThresholdSum pHat τ I` is
nonnegative for every cutoff candidate `I`. -/
theorem gameSamplingThresholdSum_nonneg {d : ℕ} {pHat : StdSimplex ℝ (Fin d)}
    (hp : IsSortedPosSimplex pHat) {τ : ℝ} (hτ : 0 < τ) (I : Fin d) :
    0 ≤ gameSamplingThresholdSum pHat τ I := by
  rw [isSortedPosSimplex_iff] at hp
  by_cases hτ1 : τ = 1
  · subst hτ1
    rw [gameSamplingThresholdSum_one]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp.1 i).le ?_
    have hle : pHat.weights I ≤ pHat.weights i := hp.2 (Finset.mem_filter.mp hi).2.le
    exact Real.log_nonneg ((one_le_div (hp.1 I)).mpr hle)
  · rw [gameSamplingThresholdSum_eq_firstOrderSum hp.1 hτ hτ1 I]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hle : pHat.weights I ≤ pHat.weights i := hp.2 (Finset.mem_filter.mp hi).2.le
    have hmono := (strictMonoOn_tempObjective hτ hτ1).monotoneOn (hp.1 I) (hp.1 i) hle
    exact div_nonneg (sub_nonneg.mpr hmono) (deriv_tempObjective_pos hτ hτ1 (hp.1 i)).le

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As `τ → 1` (`τ ≠ 1`), `gameSamplingThresholdSum pHat τ I` converges to the logarithmic
threshold sum `gameSamplingThresholdSum pHat 1 I`. -/
theorem tendsto_gameSamplingThresholdSum_nhdsNE_one {d : ℕ}
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i) (I : Fin d) :
    Tendsto (fun τ ↦ gameSamplingThresholdSum pHat τ I)
      (𝓝[≠] 1) (𝓝 (gameSamplingThresholdSum pHat 1 I)) := by
  rw [gameSamplingThresholdSum_one]
  have hsum : Tendsto
      (fun τ : ℝ ↦ ∑ i ∈ Finset.univ.filter (· < I),
        pHat.weights i * (-tempObjective τ (pHat.weights I / pHat.weights i)))
      (𝓝[≠] 1)
      (𝓝 (∑ i ∈ Finset.univ.filter (· < I),
        pHat.weights i * Real.log (pHat.weights i / pHat.weights I))) := by
    refine tendsto_sum_finset _ fun i _ ↦ ?_
    have hpos : 0 < pHat.weights I / pHat.weights i := div_pos (hp I) (hp i)
    have hlim := (tendsto_tempObjective_nhdsNE_one hpos).neg.const_mul (pHat.weights i)
    have hlog : pHat.weights i * (-Real.log (pHat.weights I / pHat.weights i)) =
        pHat.weights i * Real.log (pHat.weights i / pHat.weights I) := by
      rw [← Real.log_inv, inv_div]
    rwa [hlog] at hlim
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ1
  simp only [mem_compl_iff, mem_singleton_iff] at hτ1
  rw [gameSamplingThresholdSum_of_ne_one pHat hτ1 I, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tempObjective_def]
  ring

/-- Literally printed temperature-branch expression
$(1 - 1/\tau)^{-1} \sum_{i < I} \hat p_i (1 - (\hat p_i / \hat p_I)^{1 - 1/\tau})$, in which the
ratio inside the power is inverted relative to `gameSamplingThresholdSum`. -/
noncomputable def printedAlg1ThresholdSum {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (τ : ℝ)
    (I : Fin d) : ℝ :=
  (1 - 1 / τ)⁻¹ * ∑ i ∈ Finset.univ.filter (· < I),
    pHat.weights i * (1 - (pHat.weights i / pHat.weights I) ^ (1 - 1 / τ))

lemma printedAlg1ThresholdSum_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (τ : ℝ) (I : Fin d) :
    printedAlg1ThresholdSum pHat τ I =
      (1 - 1 / τ)⁻¹ * ∑ i ∈ Finset.univ.filter (· < I),
        pHat.weights i * (1 - (pHat.weights i / pHat.weights I) ^ (1 - 1 / τ)) := by
  rfl

private lemma inv_one_sub_one_div_mul_one_sub_rpow_nonpos {r τ : ℝ} (hr : 1 ≤ r)
    (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    (1 - 1 / τ)⁻¹ * (1 - r ^ (1 - 1 / τ)) ≤ 0 := by
  rcases lt_or_gt_of_ne hτ1 with hlt | hgt
  · have hp : 1 - 1 / τ < 0 := by
      have h1 : 1 < 1 / τ := one_lt_one_div hτ hlt
      linarith
    have hrpow : r ^ (1 - 1 / τ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr hp.le
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hp.le) (sub_nonneg.mpr hrpow)
  · have hp : 0 < 1 - 1 / τ := by
      have h1 : 1 / τ < 1 := (div_lt_one hτ).mpr hgt
      linarith
    have hrpow : 1 ≤ r ^ (1 - 1 / τ) := Real.one_le_rpow hr hp.le
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr hrpow)

private lemma inv_one_sub_one_div_mul_one_sub_rpow_neg {r τ : ℝ} (hr : 1 < r)
    (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    (1 - 1 / τ)⁻¹ * (1 - r ^ (1 - 1 / τ)) < 0 := by
  rcases lt_or_gt_of_ne hτ1 with hlt | hgt
  · have hp : 1 - 1 / τ < 0 := by
      have h1 : 1 < 1 / τ := one_lt_one_div hτ hlt
      linarith
    have hrpow : r ^ (1 - 1 / τ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr hp
    exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr hp) (sub_pos.mpr hrpow)
  · have hp : 0 < 1 - 1 / τ := by
      have h1 : 1 / τ < 1 := (div_lt_one hτ).mpr hgt
      linarith
    have hrpow : 1 < r ^ (1 - 1 / τ) := Real.one_lt_rpow hr hp
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hp) (sub_neg.mpr hrpow)

/-- For any sorted positive simplex `pHat`, any index `I` strictly less probable than the top
token, and any `0 < τ` with `τ ≠ 1`, `printedAlg1ThresholdSum pHat τ I` is strictly negative. -/
theorem printedAlg1ThresholdSum_neg_of_lt_first {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} (hp : IsSortedPosSimplex pHat) {I : Fin d}
    (hlt : pHat.weights I < pHat.weights 0) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    printedAlg1ThresholdSum pHat τ I < 0 := by
  rw [isSortedPosSimplex_iff] at hp
  rw [printedAlg1ThresholdSum_def, Finset.mul_sum]
  have hI_pos : 0 < I := by
    by_contra hle
    have hI0 : I = 0 := Fin.ext (Nat.eq_zero_of_le_zero (not_lt.mp hle))
    subst hI0
    exact lt_irrefl _ hlt
  have hmem0 : (0 : Fin d) ∈ Finset.univ.filter (· < I) :=
    Finset.mem_filter.mpr ⟨mem_univ 0, hI_pos⟩
  rw [← Finset.add_sum_erase _ _ hmem0]
  have hterm0 : (1 - 1 / τ)⁻¹ *
      (pHat.weights 0 * (1 - (pHat.weights 0 / pHat.weights I) ^ (1 - 1 / τ))) < 0 := by
    have hr : 1 < pHat.weights 0 / pHat.weights I := (one_lt_div (hp.1 I)).mpr hlt
    have hneg := inv_one_sub_one_div_mul_one_sub_rpow_neg hr hτ hτ1
    have hpos0 : 0 < pHat.weights 0 := hp.1 0
    nlinarith
  have hrest : ∑ i ∈ (Finset.univ.filter (· < I)).erase 0,
      (1 - 1 / τ)⁻¹ *
        (pHat.weights i * (1 - (pHat.weights i / pHat.weights I) ^ (1 - 1 / τ))) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi_lt : i < I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    have hr : 1 ≤ pHat.weights i / pHat.weights I :=
      (one_le_div (hp.1 I)).mpr (hp.2 hi_lt.le)
    have hnonpos := inv_one_sub_one_div_mul_one_sub_rpow_nonpos hr hτ hτ1
    have hposi : 0 ≤ pHat.weights i := (hp.1 i).le
    nlinarith
  linarith

/-- For any sorted positive simplex `pHat` with `d ≥ 2`, strict top gap `pHat 1 < pHat 0`, and any
`0 < τ` with `τ ≠ 1`, the literally printed sum `printedAlg1ThresholdSum` at index `⟨1, hd⟩` is
strictly negative. -/
theorem printedGameSamplingSum_neg {d : ℕ} (hd : 2 ≤ d)
    {pHat : StdSimplex ℝ (Fin d)} (hp : IsSortedPosSimplex pHat)
    (hlt : pHat.weights ⟨1, hd⟩ < pHat.weights ⟨0, by omega⟩)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    printedAlg1ThresholdSum pHat τ ⟨1, hd⟩ < 0 :=
  @printedAlg1ThresholdSum_neg_of_lt_first d ⟨by omega⟩ pHat hp ⟨1, hd⟩ hlt τ hτ hτ1

end GameSampling

/-! ### Source Discrepancy Counterexamples on the Three-Token Simplex -/

section ErrataCounterexamples

/-- Concrete sorted positive probability vector `(6/10, 3/10, 1/10) ∈ StdSimplex ℝ (Fin 3)`. -/
noncomputable def errataSimplex : StdSimplex ℝ (Fin 3) :=
  mkStdSimplex ![6 / 10, 3 / 10, 1 / 10]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

lemma errataSimplex_def :
    errataSimplex =
      mkStdSimplex ![6 / 10, 3 / 10, 1 / 10]
        (fun i ↦ by fin_cases i <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num) := by
  rfl

@[simp]
lemma errataSimplex_weights_zero : errataSimplex.weights 0 = 6 / 10 := by
  simp [errataSimplex]

@[simp]
lemma errataSimplex_weights_one : errataSimplex.weights 1 = 3 / 10 := by
  simp [errataSimplex]

@[simp]
lemma errataSimplex_weights_two : errataSimplex.weights 2 = 1 / 10 := by
  simp [errataSimplex]

/-- `errataSimplex` has strictly positive, non-increasing weights. -/
theorem isSortedPosSimplex_errataSimplex : IsSortedPosSimplex errataSimplex := by
  rw [isSortedPosSimplex_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- `errataSimplex` satisfies `SatisfiesLogBudget` at radius `ε = 1 / 10`. -/
theorem satisfiesLogBudget_errataSimplex : SatisfiesLogBudget errataSimplex (1 / 10) := by
  rw [satisfiesLogBudget_iff]
  have hrev : Fin.rev (0 : Fin 3) = 2 := by decide
  rw [hrev]
  simp
  norm_num

/-- Non-decreasing concave objective `min (Real.log x) (Real.log (3 / 10))` with a flat plateau
above `3 / 10`. -/
noncomputable def flatTopLog (x : ℝ) : ℝ :=
  min (Real.log x) (Real.log (3 / 10))

lemma flatTopLog_def (x : ℝ) : flatTopLog x = min (Real.log x) (Real.log (3 / 10)) := by
  rfl

private lemma monotoneOn_flatTopLog : MonotoneOn flatTopLog (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact min_le_min_right (Real.log (3 / 10)) (Real.log_le_log hx hxy)

private lemma concaveOn_flatTopLog : ConcaveOn ℝ (Set.Ioi 0) flatTopLog :=
  (strictConcaveOn_log_Ioi.concaveOn).inf (concaveOn_const (Real.log (3 / 10)) (convex_Ioi 0))

private lemma tendsto_flatTopLog_nhdsGT_zero : Tendsto flatTopLog (𝓝[>] 0) atBot :=
  tendsto_atBot_mono (fun x ↦ min_le_left (Real.log x) (Real.log (3 / 10)))
    Real.tendsto_log_nhdsGT_zero

/-- `flatTopLog` satisfies `SatisfiesGenObjectiveAss` on `errataSimplex` at `ε = 1 / 10`. -/
theorem satisfiesGenObjectiveAss_flatTopLog :
    SatisfiesGenObjectiveAss flatTopLog errataSimplex (1 / 10) := by
  have hbud := satisfiesLogBudget_errataSimplex
  rw [satisfiesLogBudget_iff] at hbud
  rw [satisfiesGenObjectiveAss_def]
  exact ⟨monotoneOn_flatTopLog, concaveOn_flatTopLog,
    Or.inl ⟨hbud.1, hbud.2, tendsto_flatTopLog_nhdsGT_zero⟩⟩

/-- At the top coordinate `0 : Fin 3` of `errataSimplex` with `ε = 1 / 10`, the finite difference
`flatTopLog (pHat 0) - flatTopLog (pHat 0 - ε)` vanishes, making `genRegWeight` and the `I = 1`
denominator of `genThresholdSum` degenerate. -/
theorem flatTopLog_denom_zero :
    flatTopLog (errataSimplex.weights 0) - flatTopLog (errataSimplex.weights 0 - 1 / 10) = 0 ∧
      genRegWeight flatTopLog errataSimplex (1 / 10) 0 = 0 ∧
      genThresholdSum flatTopLog errataSimplex (1 / 10) 1 = 0 := by
  have h6 : flatTopLog (6 / 10) = Real.log (3 / 10) :=
    min_eq_right (Real.log_le_log (by norm_num) (by norm_num))
  have h5 : flatTopLog (6 / 10 - 1 / 10) = Real.log (3 / 10) :=
    min_eq_right (Real.log_le_log (by norm_num) (by norm_num))
  have hdiff : flatTopLog (errataSimplex.weights 0) -
      flatTopLog (errataSimplex.weights 0 - 1 / 10) = 0 := by
    rw [errataSimplex_weights_zero, h6, h5, sub_self]
  refine ⟨hdiff, ?_, ?_⟩
  · rw [genRegWeight_def, hdiff, div_zero]
  · have hfilt : (Finset.univ.filter (· < (1 : Fin 3))) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [genThresholdSum_def, hfilt, Finset.sum_singleton, hdiff, div_zero]

private noncomputable def errataAdversary : StdSimplex ℝ (Fin 3) :=
  mkStdSimplex ![7 / 10, 2 / 10, 1 / 10]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

private lemma errataAdversary_weights_zero : errataAdversary.weights 0 = 7 / 10 := by
  simp [errataAdversary]

private lemma errataAdversary_weights_one : errataAdversary.weights 1 = 2 / 10 := by
  simp [errataAdversary]

private lemma errataAdversary_weights_two : errataAdversary.weights 2 = 1 / 10 := by
  simp [errataAdversary]

private lemma errataAdversary_mem_tvBall : errataAdversary ∈ tvBall errataSimplex (1 / 10) := by
  rw [mem_tvBall_iff, tvDist_def, Fin.sum_univ_three, errataAdversary_weights_zero,
    errataAdversary_weights_one, errataAdversary_weights_two, errataSimplex_weights_zero,
    errataSimplex_weights_one, errataSimplex_weights_two]
  norm_num

private lemma oneStepObjWorstCase_flatTopLog_single_zero :
    oneStepObjWorstCase flatTopLog (StdSimplex.single 0) errataSimplex (1 / 10) =
      Real.toEReal (Real.log (3 / 10)) := by
  let q0 : StdSimplex ℝ (Fin 3) := StdSimplex.single 0
  have hval : ∀ p ∈ tvBall errataSimplex (1 / 10),
      oneStepObjPayoff flatTopLog q0 p = Real.toEReal (Real.log (3 / 10)) := by
    intro p hp
    have htv : tvDist p errataSimplex ≤ 1 / 10 := mem_tvBall_iff.mp hp
    have habs : |p.weights 0 - 6 / 10| ≤ 1 / 10 := by
      simpa using (abs_sub_le_tvDist p errataSimplex 0).trans htv
    have hp0_ge : 5 / 10 ≤ p.weights 0 := by linarith [(abs_le.mp habs).1]
    have hpos : ∀ i : Fin 3, q0.weights i ≠ 0 → 0 < p.weights i := by
      intro i hi
      fin_cases i
      · change 0 < p.weights 0
        linarith
      · exact (hi (by simp [q0])).elim
      · exact (hi (by simp [q0])).elim
    rw [oneStepObjPayoff_eq_sum_real flatTopLog q0 p hpos, Fin.sum_univ_three]
    have hflat : flatTopLog (p.weights 0) = Real.log (3 / 10) :=
      min_eq_right (Real.log_le_log (by norm_num) (by linarith))
    simp [q0, hflat]
  rw [oneStepObjWorstCase_def]
  refine le_antisymm ?_ ?_
  · have hmem := self_mem_tvBall errataSimplex (ε := 1 / 10) (by norm_num)
    exact (iInf₂_le errataSimplex hmem).trans (le_of_eq (hval errataSimplex hmem))
  · exact le_iInf₂ fun p hp ↦ le_of_eq (hval p hp).symm

/-- Despite the vanishing denominator at `i = 0`, `StdSimplex.single (0 : Fin 3)` is the unique
optimal Strategist distribution for `(f-ODG)` with `flatTopLog`, `errataSimplex`, and
`ε = 1 / 10`. -/
theorem errata_flatTopLog_zero_denom :
    IsSortedPosSimplex errataSimplex ∧
      SatisfiesGenObjectiveAss flatTopLog errataSimplex (1 / 10) ∧
      flatTopLog (errataSimplex.weights 0) -
        flatTopLog (errataSimplex.weights 0 - 1 / 10) = 0 ∧
      (∀ q : StdSimplex ℝ (Fin 3),
        oneStepObjWorstCase flatTopLog q errataSimplex (1 / 10) ≤
          oneStepObjWorstCase flatTopLog (StdSimplex.single 0) errataSimplex (1 / 10)) ∧
      (∀ q : StdSimplex ℝ (Fin 3),
        oneStepObjWorstCase flatTopLog q errataSimplex (1 / 10) =
          oneStepObjWorstCase flatTopLog (StdSimplex.single 0) errataSimplex (1 / 10) ↔
          q = StdSimplex.single 0) := by
  have hpay_adv : ∀ q : StdSimplex ℝ (Fin 3),
      oneStepObjPayoff flatTopLog q errataAdversary =
        Real.toEReal (q.weights 0 * Real.log (3 / 10) +
          q.weights 1 * Real.log (2 / 10) + q.weights 2 * Real.log (1 / 10)) := by
    intro q
    have hpos : ∀ i : Fin 3, q.weights i ≠ 0 → 0 < errataAdversary.weights i := by
      intro i _
      fin_cases i
      · dsimp
        rw [errataAdversary_weights_zero]
        norm_num
      · dsimp
        rw [errataAdversary_weights_one]
        norm_num
      · dsimp
        rw [errataAdversary_weights_two]
        norm_num
    rw [oneStepObjPayoff_eq_sum_real flatTopLog q errataAdversary hpos, Fin.sum_univ_three,
      errataAdversary_weights_zero, errataAdversary_weights_one, errataAdversary_weights_two]
    have h7 : flatTopLog (7 / 10) = Real.log (3 / 10) :=
      min_eq_right (Real.log_le_log (by norm_num) (by norm_num))
    have h2 : flatTopLog (2 / 10) = Real.log (2 / 10) :=
      min_eq_left (Real.log_le_log (by norm_num) (by norm_num))
    have h1 : flatTopLog (1 / 10) = Real.log (1 / 10) :=
      min_eq_left (Real.log_le_log (by norm_num) (by norm_num))
    rw [h7, h2, h1, add_assoc]
  have hlog2 : Real.log (2 / 10) < Real.log (3 / 10) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlog1 : Real.log (1 / 10) < Real.log (3 / 10) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hident : ∀ q : StdSimplex ℝ (Fin 3),
      q.weights 0 * Real.log (3 / 10) + q.weights 1 * Real.log (2 / 10) +
        q.weights 2 * Real.log (1 / 10) =
      Real.log (3 / 10) - q.weights 1 * (Real.log (3 / 10) - Real.log (2 / 10)) -
        q.weights 2 * (Real.log (3 / 10) - Real.log (1 / 10)) := by
    intro q
    have hsum : q.weights 0 + q.weights 1 + q.weights 2 = 1 := by
      rw [← q.total_of_fintype, Fin.sum_univ_three, add_assoc]
    have hq0 : q.weights 0 = 1 - q.weights 1 - q.weights 2 := by linarith
    rw [hq0]
    ring
  have hopt : ∀ q : StdSimplex ℝ (Fin 3),
      oneStepObjWorstCase flatTopLog q errataSimplex (1 / 10) ≤
        oneStepObjWorstCase flatTopLog (StdSimplex.single 0) errataSimplex (1 / 10) := by
    intro q
    rw [oneStepObjWorstCase_flatTopLog_single_zero, oneStepObjWorstCase_def]
    refine (iInf₂_le errataAdversary errataAdversary_mem_tvBall).trans ?_
    rw [hpay_adv q, hident q]
    have hterm1 : 0 ≤ q.weights 1 * (Real.log (3 / 10) - Real.log (2 / 10)) :=
      mul_nonneg (q.weights_nonneg 1) (sub_nonneg.mpr hlog2.le)
    have hterm2 : 0 ≤ q.weights 2 * (Real.log (3 / 10) - Real.log (1 / 10)) :=
      mul_nonneg (q.weights_nonneg 2) (sub_nonneg.mpr hlog1.le)
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine ⟨isSortedPosSimplex_errataSimplex, satisfiesGenObjectiveAss_flatTopLog,
    flatTopLog_denom_zero.1, hopt, fun q ↦ ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq]⟩⟩
  have hle_adv : oneStepObjWorstCase flatTopLog q errataSimplex (1 / 10) ≤
      oneStepObjPayoff flatTopLog q errataAdversary := by
    rw [oneStepObjWorstCase_def]
    exact iInf₂_le errataAdversary errataAdversary_mem_tvBall
  rw [heq, oneStepObjWorstCase_flatTopLog_single_zero, hpay_adv q, hident q] at hle_adv
  have hreal_ge : Real.log (3 / 10) ≤
      Real.log (3 / 10) - q.weights 1 * (Real.log (3 / 10) - Real.log (2 / 10)) -
        q.weights 2 * (Real.log (3 / 10) - Real.log (1 / 10)) :=
    EReal.coe_le_coe_iff.mp hle_adv
  have hterm1 : 0 ≤ q.weights 1 * (Real.log (3 / 10) - Real.log (2 / 10)) :=
    mul_nonneg (q.weights_nonneg 1) (sub_nonneg.mpr hlog2.le)
  have hterm2 : 0 ≤ q.weights 2 * (Real.log (3 / 10) - Real.log (1 / 10)) :=
    mul_nonneg (q.weights_nonneg 2) (sub_nonneg.mpr hlog1.le)
  have hmul1 : q.weights 1 * (Real.log (3 / 10) - Real.log (2 / 10)) = 0 := by linarith
  have hmul2 : q.weights 2 * (Real.log (3 / 10) - Real.log (1 / 10)) = 0 := by linarith
  have hq1_zero : q.weights 1 = 0 :=
    (mul_eq_zero.mp hmul1).resolve_right (sub_pos.mpr hlog2).ne'
  have hq2_zero : q.weights 2 = 0 :=
    (mul_eq_zero.mp hmul2).resolve_right (sub_pos.mpr hlog1).ne'
  have hsum : q.weights 0 + q.weights 1 + q.weights 2 = 1 := by
    rw [← q.total_of_fintype, Fin.sum_univ_three, add_assoc]
  have hq0_one : q.weights 0 = 1 := by linarith
  apply stdSimplex_ext
  intro i
  fin_cases i
  · simpa using hq0_one
  · simpa using hq1_zero
  · simpa using hq2_zero

/-- Continuously differentiable non-decreasing concave objective on `(0, ∞)` given by
`Real.log (x / (6 / 10)) - (x - 6 / 10) / (6 / 10)` for `x ≤ 6 / 10` and `0` above `6 / 10`. -/
noncomputable def smoothCappedLog (x : ℝ) : ℝ :=
  if x ≤ 6 / 10 then Real.log (x / (6 / 10)) - (x - 6 / 10) / (6 / 10) else 0

lemma smoothCappedLog_def (x : ℝ) :
    smoothCappedLog x =
      if x ≤ 6 / 10 then Real.log (x / (6 / 10)) - (x - 6 / 10) / (6 / 10) else 0 := by
  rfl

private noncomputable def smoothCappedDeriv (x : ℝ) : ℝ :=
  if x ≤ 6 / 10 then x⁻¹ - (6 / 10)⁻¹ else 0

private lemma hasDerivAt_smoothCappedBranch {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (y / (6 / 10)) - (y - 6 / 10) / (6 / 10))
      (x⁻¹ - (6 / 10)⁻¹) x := by
  have hdiv_ne : x / (6 / 10) ≠ 0 := div_ne_zero hx.ne' (by norm_num)
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / (6 / 10)))
      ((1 / (6 / 10)) / (x / (6 / 10))) x :=
    ((hasDerivAt_id' x).div_const (6 / 10)).log hdiv_ne
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - 6 / 10) / (6 / 10)) (1 / (6 / 10)) x :=
    ((hasDerivAt_id' x).sub_const (6 / 10)).div_const (6 / 10)
  have hcomb := hlog.fun_sub hlin
  have hval : (1 / (6 / 10)) / (x / (6 / 10)) - 1 / (6 / 10) = x⁻¹ - (6 / 10)⁻¹ := by
    field_simp [hx.ne']
  rwa [hval] at hcomb

private lemma hasDerivAt_smoothCappedLog {x : ℝ} (hx : 0 < x) :
    HasDerivAt smoothCappedLog (smoothCappedDeriv x) x := by
  rcases lt_trichotomy x (6 / 10) with hlt | rfl | hgt
  · have hev : smoothCappedLog =ᶠ[𝓝 x]
        fun y : ℝ ↦ Real.log (y / (6 / 10)) - (y - 6 / 10) / (6 / 10) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (le_of_lt hy)).elim
    have hd : smoothCappedDeriv x = x⁻¹ - (6 / 10)⁻¹ :=
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt.le).elim
    rw [hd]
    exact (hasDerivAt_smoothCappedBranch hx).congr_of_eventuallyEq hev
  · have hd : smoothCappedDeriv (6 / 10) = 0 := by
      simp [smoothCappedDeriv]
    rw [hd]
    have hleft_branch : HasDerivWithinAt
        (fun y : ℝ ↦ Real.log (y / (6 / 10)) - (y - 6 / 10) / (6 / 10)) 0
        (Set.Iic (6 / 10)) (6 / 10) := by
      have hb := (hasDerivAt_smoothCappedBranch (x := 6 / 10) (by norm_num)).hasDerivWithinAt
        (s := Set.Iic (6 / 10))
      simpa using hb
    have hleft : HasDerivWithinAt smoothCappedLog 0 (Set.Iic (6 / 10)) (6 / 10) :=
      hleft_branch.congr
        (fun y hy ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hy).elim)
        (by simp [smoothCappedLog])
    have hright : HasDerivWithinAt smoothCappedLog 0 (Set.Ici (6 / 10)) (6 / 10) := by
      refine (hasDerivWithinAt_const (6 / 10) (Set.Ici (6 / 10)) (0 : ℝ)).congr ?_ ?_
      · intro y hy
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy_gt
        · simp [smoothCappedLog]
        · exact ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hy_gt).elim
      · simp [smoothCappedLog]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hev : smoothCappedLog =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hy).elim
    have hd : smoothCappedDeriv x = 0 :=
      ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hgt).elim
    rw [hd]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- `smoothCappedLog` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_smoothCappedLog : DifferentiableOn ℝ smoothCappedLog (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_smoothCappedLog hx).differentiableAt.differentiableWithinAt

private lemma monotoneOn_smoothCappedLog : MonotoneOn smoothCappedLog (Set.Ioi 0) := by
  have hcont : ContinuousOn smoothCappedLog (Set.Ioi 0) :=
    differentiableOn_smoothCappedLog.continuousOn
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact differentiableOn_smoothCappedLog
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(hasDerivAt_smoothCappedLog hx).deriv]
    by_cases hle : x ≤ 6 / 10
    · rw [smoothCappedDeriv, ite_eq_left_iff.mpr fun h ↦ (h hle).elim, sub_nonneg]
      exact inv_anti₀ hx hle
    · rw [smoothCappedDeriv, ite_eq_right_iff.mpr fun h ↦ (hle h).elim]

private lemma concaveOn_smoothCappedLog : ConcaveOn ℝ (Set.Ioi 0) smoothCappedLog := by
  have hcont : ContinuousOn smoothCappedLog (Set.Ioi 0) :=
    differentiableOn_smoothCappedLog.continuousOn
  have hdiff : DifferentiableOn ℝ smoothCappedLog (interior (Set.Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    exact differentiableOn_smoothCappedLog
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) hcont hdiff ?_
  rw [isOpen_Ioi.interior_eq]
  have hmax : ∀ z : ℝ, 0 < z → smoothCappedDeriv z = max (z⁻¹ - (6 / 10)⁻¹) 0 := by
    intro z hz
    by_cases hle : z ≤ 6 / 10
    · have hge : 0 ≤ z⁻¹ - (6 / 10)⁻¹ := sub_nonneg.mpr (inv_anti₀ hz hle)
      rw [smoothCappedDeriv, ite_eq_left_iff.mpr fun h ↦ (h hle).elim, max_eq_left hge]
    · have hgt : 6 / 10 < z := not_le.mp hle
      have hnonpos : z⁻¹ - (6 / 10)⁻¹ ≤ 0 :=
        sub_nonpos.mpr (inv_anti₀ (by norm_num) hgt.le)
      rw [smoothCappedDeriv, ite_eq_right_iff.mpr fun h ↦ (hle h).elim, max_eq_right hnonpos]
  intro x hx y hy hxy
  rw [(hasDerivAt_smoothCappedLog hx).deriv, (hasDerivAt_smoothCappedLog hy).deriv,
    hmax x hx, hmax y hy]
  exact max_le_max_right 0 (sub_le_sub_right (inv_anti₀ hx hxy) (6 / 10)⁻¹)

private lemma tendsto_smoothCappedLog_nhdsGT_zero : Tendsto smoothCappedLog (𝓝[>] 0) atBot := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x + (1 - Real.log (6 / 10))) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_right _ (1 - Real.log (6 / 10)) Real.tendsto_log_nhdsGT_zero
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 6 / 10 by norm_num)] with x hx
  have hle : x ≤ 6 / 10 := hx.2.le
  rw [smoothCappedLog_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim,
    Real.log_div hx.1.ne' (by norm_num)]
  have hx_pos : 0 < x := hx.1
  linarith [div_pos hx_pos (show (0 : ℝ) < 6 / 10 by norm_num)]

private lemma strictMonoOn_smoothCappedLog_Ioc :
    StrictMonoOn smoothCappedLog (Set.Ioc 0 (6 / 10)) := by
  have hcont : ContinuousOn smoothCappedLog (Set.Ioc 0 (6 / 10)) :=
    differentiableOn_smoothCappedLog.continuousOn.mono Ioc_subset_Ioi_self
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (6 / 10)) hcont ?_
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hmid_mem : x + δ / 2 ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ
  have hmid_Ioc : x + δ / 2 ∈ Set.Ioc (0 : ℝ) (6 / 10) := hball hmid_mem
  have hx_Ioc : x ∈ Set.Ioc (0 : ℝ) (6 / 10) := interior_subset hx
  have hx_lt : x < 6 / 10 := by linarith [hmid_Ioc.2]
  rw [(hasDerivAt_smoothCappedLog hx_Ioc.1).deriv, smoothCappedDeriv,
    ite_eq_left_iff.mpr fun h ↦ (h hx_Ioc.2).elim, sub_pos]
  exact inv_strictAnti₀ hx_Ioc.1 hx_lt

/-- `smoothCappedLog` satisfies `SatisfiesGenObjectiveAss` on `errataSimplex` at `ε = 1 / 10`. -/
theorem satisfiesGenObjectiveAss_smoothCappedLog :
    SatisfiesGenObjectiveAss smoothCappedLog errataSimplex (1 / 10) := by
  have hbud := satisfiesLogBudget_errataSimplex
  rw [satisfiesLogBudget_iff] at hbud
  rw [satisfiesGenObjectiveAss_def]
  exact ⟨monotoneOn_smoothCappedLog, concaveOn_smoothCappedLog,
    Or.inl ⟨hbud.1, hbud.2, tendsto_smoothCappedLog_nhdsGT_zero⟩⟩

/-- Smooth flat-top counterexample: `smoothCappedLog` satisfies `SatisfiesGenObjectiveAss`, is
differentiable on `(0, ∞)`, and has strictly positive finite differences
`smoothCappedLog (pHat i - ε) < smoothCappedLog (pHat i)` at all active coordinates, yet its
derivative at `errataSimplex.weights 0` equals `0`. -/
theorem errata_smoothFlatTop_zero_deriv :
    IsSortedPosSimplex errataSimplex ∧
      SatisfiesGenObjectiveAss smoothCappedLog errataSimplex (1 / 10) ∧
      (∀ i : Fin 3, 1 / 10 < errataSimplex.weights i →
        smoothCappedLog (errataSimplex.weights i - 1 / 10) <
          smoothCappedLog (errataSimplex.weights i)) ∧
      smoothCappedLog (errataSimplex.weights 0 - 1 / 10) <
        smoothCappedLog (errataSimplex.weights 0) ∧
      DifferentiableOn ℝ smoothCappedLog (Set.Ioi 0) ∧
      deriv smoothCappedLog (errataSimplex.weights 0) = 0 := by
  have hactive : ∀ i : Fin 3, 1 / 10 < errataSimplex.weights i →
      smoothCappedLog (errataSimplex.weights i - 1 / 10) <
        smoothCappedLog (errataSimplex.weights i) := by
    intro i hi
    fin_cases i
    · dsimp
      rw [errataSimplex_weights_zero]
      exact strictMonoOn_smoothCappedLog_Ioc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
    · dsimp
      rw [errataSimplex_weights_one]
      exact strictMonoOn_smoothCappedLog_Ioc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
    · dsimp at hi
      rw [errataSimplex_weights_two] at hi
      norm_num at hi
  have hderiv0 : deriv smoothCappedLog (errataSimplex.weights 0) = 0 := by
    rw [errataSimplex_weights_zero,
      (hasDerivAt_smoothCappedLog (x := 6 / 10) (by norm_num)).deriv]
    simp [smoothCappedDeriv]
  exact ⟨isSortedPosSimplex_errataSimplex, satisfiesGenObjectiveAss_smoothCappedLog, hactive,
    hactive 0 (by simp; norm_num), differentiableOn_smoothCappedLog, hderiv0⟩

end ErrataCounterexamples

end Papers.arxiv_2410_03968

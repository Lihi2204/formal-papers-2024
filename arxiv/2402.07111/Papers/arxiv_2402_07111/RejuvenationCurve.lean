module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-Analysis Properties of the Rejuvenation Curve

This module develops the real-analytic theory of the rejuvenation curve
$\varphi_\alpha(y) = y - y^{1+\alpha}$ on $[0, 1]$ for $\alpha > 0$, including its unique interior
maximum, strict unimodality, exact root characterization for $\varphi_\alpha(y) = c$, strict
monotonicity of the roots in both $c$ and $\alpha$, integer-point interval characterization for
rejuvenation states, a boundary counterexample when $n y_1$ or $n y_2$ is an integer, and the
explicit numerical example $(n, m, p, \alpha) = (100, 15, 1/2, 2)$.

## Main declarations

* `Papers.arxiv_2402_07111.rejuvCurve`: the rejuvenation curve
  $\varphi_\alpha(y) = y - y^{1+\alpha}$.
* `Papers.arxiv_2402_07111.rejuvCurvePeak`: the unique maximizer
  $(1 / (1 + \alpha))^{1/\alpha} \in (0, 1)$.
* `Papers.arxiv_2402_07111.rejuvCurveMax`: the maximum value
  $\varphi_\alpha(\mathrm{rejuvCurvePeak}\,\alpha)$.
* `Papers.arxiv_2402_07111.rejuvLowerRoot` and
  `Papers.arxiv_2402_07111.rejuvUpperRoot`: the unique roots in $(0, \text{peak})$ and
  $(\text{peak}, 1)$ of $\varphi_\alpha(y) = c$ for $0 < c < \mathrm{rejuvCurveMax}\,\alpha$.
* `Papers.arxiv_2402_07111.rejuvCurve_gt_iff_mem_Ioo` and
  `Papers.arxiv_2402_07111.rejuvCurve_ge_iff_mem_Icc`: superlevel characterizations.
* `Papers.arxiv_2402_07111.rejuvRoots_strictMono_c` and
  `Papers.arxiv_2402_07111.rejuvRoots_strictMono_alpha`: strict monotonicity of the
  roots in $c$ and $\alpha$.
* `Papers.arxiv_2402_07111.rejuvStates_eq_Icc`,
  `Papers.arxiv_2402_07111.rejuvStates_empty_or_Icc`, and
  `Papers.arxiv_2402_07111.rejuvStates_eq_Icc_of_not_int`: exact integer-interval
  characterization of rejuvenation states.
* `Papers.arxiv_2402_07111.counterexample_integer_roots`: counterexample at integer
  roots $(n, m, p, \alpha) = (10, 1, 3/8, 1)$.
* `Papers.arxiv_2402_07111.example_roots_bounds` and
  `Papers.arxiv_2402_07111.example_rejuv_set`: the numerical example
  $(n, m, p, \alpha) = (100, 15, 1/2, 2)$ yielding the interval $[19, 63]$.

## Source correspondence

Supports the analytic root characterization and monotonicity statements underlying
`\label{prog}`, and the worked numerical example in `arXiv:2402.07111`.

## Formalization Notes

In `\label{prog}`, the paper states the endpoints of the rejuvenation interval as
$i_1 = \lceil n y_1 \rceil - m$ and $i_2 = \lfloor n y_2 \rfloor - m$. Because rejuvenation requires
the strict inequality $\varphi_\alpha((i + m)/n) > c$, this formula holds whenever neither $n y_1$
nor $n y_2$ is an integer (`rejuvStates_eq_Icc_of_not_int`), whereas in general the exact endpoints
are $\lfloor n y_1 \rfloor + 1 - m$ and $\lceil n y_2 \rceil - 1 - m$ (`rejuvStates_eq_Icc`), as
shown by the boundary counterexample `counterexample_integer_roots`.
-/

namespace Papers.arxiv_2402_07111

@[expose] public section

/-! ### Definition and Unimodality of the Rejuvenation Curve -/

/-- The rejuvenation curve $\varphi_\alpha(y) = y - y^{1+\alpha}$. -/
noncomputable def rejuvCurve (α y : ℝ) : ℝ :=
  y - y ^ (1 + α)

theorem rejuvCurve_def (α : ℝ) : rejuvCurve α = fun y ↦ y - y ^ (1 + α) :=
  rfl

@[simp, grind =]
theorem rejuvCurve_apply (α y : ℝ) : rejuvCurve α y = y - y ^ (1 + α) :=
  rfl

/-- The rejuvenation curve vanishes at `y = 0` for positive `α`. -/
theorem rejuvCurve_zero {α : ℝ} (hα : 0 < α) : rejuvCurve α 0 = 0 := by
  have h : (1 : ℝ) + α ≠ 0 := by linarith
  simp [Real.zero_rpow h]

/-- The rejuvenation curve vanishes at `y = 1`. -/
theorem rejuvCurve_one (α : ℝ) : rejuvCurve α 1 = 0 := by
  simp

/-- The unique interior maximizer $(1 / (1 + \alpha))^{1 / \alpha}$ of `rejuvCurve α` on
`[0, 1]`. -/
noncomputable def rejuvCurvePeak (α : ℝ) : ℝ :=
  (1 / (1 + α)) ^ (1 / α)

theorem rejuvCurvePeak_def (α : ℝ) : rejuvCurvePeak α = (1 / (1 + α)) ^ (1 / α) :=
  rfl

/-- The maximum value of `rejuvCurve α` on `[0, 1]`, achieved at `rejuvCurvePeak α`. -/
noncomputable def rejuvCurveMax (α : ℝ) : ℝ :=
  rejuvCurve α (rejuvCurvePeak α)

theorem rejuvCurveMax_def (α : ℝ) : rejuvCurveMax α = rejuvCurve α (rejuvCurvePeak α) :=
  rfl

/-- For `α > 0`, raising `rejuvCurvePeak α` to the power `α` recovers `1 / (1 + α)`. -/
theorem rejuvCurvePeak_rpow {α : ℝ} (hα : 0 < α) :
    (rejuvCurvePeak α) ^ α = 1 / (1 + α) := by
  rw [rejuvCurvePeak_def, ← Real.rpow_mul (by positivity)]
  have hmul : (1 / α) * α = 1 := one_div_mul_cancel hα.ne'
  rw [hmul, Real.rpow_one]

/-- For `α > 0`, the maximizer `rejuvCurvePeak α` lies strictly between `0` and `1`. -/
theorem rejuvCurvePeak_mem_Ioo {α : ℝ} (hα : 0 < α) :
    rejuvCurvePeak α ∈ Set.Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [rejuvCurvePeak_def]
    positivity
  · rw [rejuvCurvePeak_def]
    have hlt : 1 / (1 + α) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact Real.rpow_lt_one (by positivity) hlt (by positivity)

/-- Closed-form expression for `rejuvCurveMax α` in terms of `rejuvCurvePeak α`. -/
theorem rejuvCurveMax_eq {α : ℝ} (hα : 0 < α) :
    rejuvCurveMax α = (α / (1 + α)) * rejuvCurvePeak α := by
  have hp_pos : 0 < rejuvCurvePeak α := (rejuvCurvePeak_mem_Ioo hα).1
  rw [rejuvCurveMax_def, rejuvCurve_apply, Real.rpow_add hp_pos, Real.rpow_one,
    rejuvCurvePeak_rpow hα]
  have h1α : (1 : ℝ) + α ≠ 0 := by linarith
  field_simp [h1α]
  ring

/-- The derivative of `rejuvCurve α` at any positive point `y` is `1 - (1 + α) * y ^ α`. -/
theorem hasDerivAt_rejuvCurve {α y : ℝ} (hy : 0 < y) :
    HasDerivAt (rejuvCurve α) (1 - (1 + α) * y ^ α) y := by
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 + α)) ((1 + α) * y ^ (1 + α - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hsub : 1 + α - 1 = α := by ring
  rw [hsub] at hrpow
  rw [rejuvCurve_def]
  exact (hasDerivAt_id' y).sub hrpow

/-- For `α > 0`, `rejuvCurve α` is continuous on `ℝ`. -/
theorem continuous_rejuvCurve {α : ℝ} (hα : 0 < α) : Continuous (rejuvCurve α) := by
  rw [rejuvCurve_def]
  exact continuous_id.sub (Real.continuous_rpow_const (by linarith))

/-- For `α > 0`, `rejuvCurve α` is strictly increasing on `[0, rejuvCurvePeak α]`. -/
theorem rejuvCurve_strictMonoOn_Icc_left {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (rejuvCurve α) (Set.Icc 0 (rejuvCurvePeak α)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (rejuvCurvePeak α))
    (continuous_rejuvCurve hα).continuousOn
  intro y hy
  rw [interior_Icc] at hy
  have hd : deriv (rejuvCurve α) y = 1 - (1 + α) * y ^ α :=
    (hasDerivAt_rejuvCurve hy.1).deriv
  rw [hd]
  have hrpow : y ^ α < (rejuvCurvePeak α) ^ α :=
    Real.rpow_lt_rpow hy.1.le hy.2 hα
  rw [rejuvCurvePeak_rpow hα] at hrpow
  have hmul : (1 + α) * y ^ α < 1 := by
    have h1 : (1 + α) * y ^ α < (1 + α) * (1 / (1 + α)) :=
      mul_lt_mul_of_pos_left hrpow (by linarith)
    have h2 : (1 + α) * (1 / (1 + α)) = 1 := mul_one_div_cancel (by linarith)
    linarith
  linarith

/-- For `α > 0`, `rejuvCurve α` is strictly decreasing on `[rejuvCurvePeak α, 1]`. -/
theorem rejuvCurve_strictAntiOn_Icc_right {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (rejuvCurve α) (Set.Icc (rejuvCurvePeak α) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (rejuvCurvePeak α) 1)
    (continuous_rejuvCurve hα).continuousOn
  intro y hy
  rw [interior_Icc] at hy
  have hp_pos : 0 < rejuvCurvePeak α := (rejuvCurvePeak_mem_Ioo hα).1
  have hy_pos : 0 < y := hp_pos.trans hy.1
  have hd : deriv (rejuvCurve α) y = 1 - (1 + α) * y ^ α :=
    (hasDerivAt_rejuvCurve hy_pos).deriv
  rw [hd]
  have hrpow : (rejuvCurvePeak α) ^ α < y ^ α :=
    Real.rpow_lt_rpow hp_pos.le hy.1 hα
  rw [rejuvCurvePeak_rpow hα] at hrpow
  have hmul : 1 < (1 + α) * y ^ α := by
    have h1 : (1 + α) * (1 / (1 + α)) < (1 + α) * y ^ α :=
      mul_lt_mul_of_pos_left hrpow (by linarith)
    have h2 : (1 + α) * (1 / (1 + α)) = 1 := mul_one_div_cancel (by linarith)
    linarith
  linarith

/-- For `α > 0`, every value of `rejuvCurve α` on `[0, 1]` is bounded above by `rejuvCurveMax α`. -/
theorem rejuvCurve_le_max {α y : ℝ} (hα : 0 < α) (hy : y ∈ Set.Icc 0 1) :
    rejuvCurve α y ≤ rejuvCurveMax α := by
  have hp := rejuvCurvePeak_mem_Ioo hα
  rw [rejuvCurveMax_def]
  rcases le_total y (rejuvCurvePeak α) with hle | hge
  · exact (rejuvCurve_strictMonoOn_Icc_left hα).monotoneOn ⟨hy.1, hle⟩ ⟨hp.1.le, le_rfl⟩ hle
  · exact (rejuvCurve_strictAntiOn_Icc_right hα).antitoneOn ⟨le_rfl, hp.2.le⟩ ⟨hge, hy.2⟩ hge

/-- For `α > 0`, `rejuvCurve α y` is strictly below `rejuvCurveMax α` at every `y ∈ [0, 1]` other
than `rejuvCurvePeak α`. -/
theorem rejuvCurve_lt_max_of_ne {α y : ℝ} (hα : 0 < α) (hy : y ∈ Set.Icc 0 1)
    (hne : y ≠ rejuvCurvePeak α) : rejuvCurve α y < rejuvCurveMax α := by
  have hp := rejuvCurvePeak_mem_Ioo hα
  rw [rejuvCurveMax_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact rejuvCurve_strictMonoOn_Icc_left hα ⟨hy.1, hlt.le⟩ ⟨hp.1.le, le_rfl⟩ hlt
  · exact rejuvCurve_strictAntiOn_Icc_right hα ⟨le_rfl, hp.2.le⟩ ⟨hgt.le, hy.2⟩ hgt

/-- For `α > 0`, the maximum value `rejuvCurveMax α` is strictly positive. -/
theorem rejuvCurveMax_pos {α : ℝ} (hα : 0 < α) : 0 < rejuvCurveMax α := by
  rw [rejuvCurveMax_eq hα]
  have hp_pos : 0 < rejuvCurvePeak α := (rejuvCurvePeak_mem_Ioo hα).1
  positivity

/-! ### Exact Root Characterization -/

/-- For `α > 0` and `0 < c < rejuvCurveMax α`, there is a unique root of `rejuvCurve α y = c` in
`(0, rejuvCurvePeak α)`. -/
theorem existsUnique_rejuvLowerRoot {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) :
    ∃! y : ℝ, y ∈ Set.Ioo 0 (rejuvCurvePeak α) ∧ rejuvCurve α y = c := by
  have hp := rejuvCurvePeak_mem_Ioo hα
  have hmem : c ∈ Set.Icc (rejuvCurve α 0) (rejuvCurve α (rejuvCurvePeak α)) := by
    rw [rejuvCurve_zero hα, ← rejuvCurveMax_def]
    exact ⟨hc0.le, hc.le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc hp.1.le (continuous_rejuvCurve hα).continuousOn hmem
  have hy0 : 0 < y := lt_of_le_of_ne hy_mem.1 (by
    intro h0
    rw [← h0, rejuvCurve_zero hα] at hy_eq
    linarith)
  have hyp : y < rejuvCurvePeak α := lt_of_le_of_ne hy_mem.2 (by
    intro h1
    rw [h1, ← rejuvCurveMax_def] at hy_eq
    linarith)
  refine ⟨y, ⟨⟨hy0, hyp⟩, hy_eq⟩, ?_⟩
  intro z ⟨hz_mem, hz_eq⟩
  exact (rejuvCurve_strictMonoOn_Icc_left hα).injOn
    ⟨hz_mem.1.le, hz_mem.2.le⟩ hy_mem (hz_eq.trans hy_eq.symm)

/-- For `α > 0` and `0 < c < rejuvCurveMax α`, there is a unique root of `rejuvCurve α y = c` in
`(rejuvCurvePeak α, 1)`. -/
theorem existsUnique_rejuvUpperRoot {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) :
    ∃! y : ℝ, y ∈ Set.Ioo (rejuvCurvePeak α) 1 ∧ rejuvCurve α y = c := by
  have hp := rejuvCurvePeak_mem_Ioo hα
  have hmem : c ∈ Set.Icc (rejuvCurve α 1) (rejuvCurve α (rejuvCurvePeak α)) := by
    rw [rejuvCurve_one α, ← rejuvCurveMax_def]
    exact ⟨hc0.le, hc.le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc' hp.2.le (continuous_rejuvCurve hα).continuousOn hmem
  have hyp : rejuvCurvePeak α < y := lt_of_le_of_ne hy_mem.1 (by
    intro h0
    rw [← h0, ← rejuvCurveMax_def] at hy_eq
    linarith)
  have hy1 : y < 1 := lt_of_le_of_ne hy_mem.2 (by
    intro h1
    rw [h1, rejuvCurve_one α] at hy_eq
    linarith)
  refine ⟨y, ⟨⟨hyp, hy1⟩, hy_eq⟩, ?_⟩
  intro z ⟨hz_mem, hz_eq⟩
  exact (rejuvCurve_strictAntiOn_Icc_right hα).injOn
    ⟨hz_mem.1.le, hz_mem.2.le⟩ hy_mem (hz_eq.trans hy_eq.symm)

/-- The unique lower root of `rejuvCurve α y = c` in `(0, rejuvCurvePeak α)` when `α > 0` and
`0 < c < rejuvCurveMax α` (and `0` outside that domain). -/
noncomputable def rejuvLowerRoot (α c : ℝ) : ℝ := by
  classical
  exact if h : 0 < α ∧ 0 < c ∧ c < rejuvCurveMax α then
    (existsUnique_rejuvLowerRoot h.1 h.2.1 h.2.2).exists.choose
  else 0

theorem rejuvLowerRoot_def (α c : ℝ) :
    rejuvLowerRoot α c = by
      classical
      exact if h : 0 < α ∧ 0 < c ∧ c < rejuvCurveMax α then
        (existsUnique_rejuvLowerRoot h.1 h.2.1 h.2.2).exists.choose
      else 0 :=
  rfl

/-- The unique upper root of `rejuvCurve α y = c` in `(rejuvCurvePeak α, 1)` when `α > 0` and
`0 < c < rejuvCurveMax α` (and `0` outside that domain). -/
noncomputable def rejuvUpperRoot (α c : ℝ) : ℝ := by
  classical
  exact if h : 0 < α ∧ 0 < c ∧ c < rejuvCurveMax α then
    (existsUnique_rejuvUpperRoot h.1 h.2.1 h.2.2).exists.choose
  else 0

theorem rejuvUpperRoot_def (α c : ℝ) :
    rejuvUpperRoot α c = by
      classical
      exact if h : 0 < α ∧ 0 < c ∧ c < rejuvCurveMax α then
        (existsUnique_rejuvUpperRoot h.1 h.2.1 h.2.2).exists.choose
      else 0 :=
  rfl

/-- Defining specification of `rejuvLowerRoot α c`. -/
theorem rejuvLowerRoot_spec {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α) :
    rejuvLowerRoot α c ∈ Set.Ioo 0 (rejuvCurvePeak α) ∧
      rejuvCurve α (rejuvLowerRoot α c) = c := by
  have h : 0 < α ∧ 0 < c ∧ c < rejuvCurveMax α := ⟨hα, hc0, hc⟩
  unfold rejuvLowerRoot
  simp only [h]
  exact (existsUnique_rejuvLowerRoot hα hc0 hc).exists.choose_spec

/-- `rejuvLowerRoot α c` lies strictly in `(0, rejuvCurvePeak α)`. -/
theorem rejuvLowerRoot_mem_Ioo {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α) :
    rejuvLowerRoot α c ∈ Set.Ioo 0 (rejuvCurvePeak α) :=
  (rejuvLowerRoot_spec hα hc0 hc).1

/-- `rejuvLowerRoot α c` solves `rejuvCurve α y = c`. -/
theorem rejuvCurve_rejuvLowerRoot {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) : rejuvCurve α (rejuvLowerRoot α c) = c :=
  (rejuvLowerRoot_spec hα hc0 hc).2

/-- Uniqueness characterization of `rejuvLowerRoot α c`. -/
theorem rejuvLowerRoot_unique {α c y : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α)
    (hy : y ∈ Set.Ioo 0 (rejuvCurvePeak α)) (hcy : rejuvCurve α y = c) :
    y = rejuvLowerRoot α c :=
  (existsUnique_rejuvLowerRoot hα hc0 hc).unique ⟨hy, hcy⟩ (rejuvLowerRoot_spec hα hc0 hc)

/-- Defining specification of `rejuvUpperRoot α c`. -/
theorem rejuvUpperRoot_spec {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α) :
    rejuvUpperRoot α c ∈ Set.Ioo (rejuvCurvePeak α) 1 ∧
      rejuvCurve α (rejuvUpperRoot α c) = c := by
  have h : 0 < α ∧ 0 < c ∧ c < rejuvCurveMax α := ⟨hα, hc0, hc⟩
  unfold rejuvUpperRoot
  simp only [h]
  exact (existsUnique_rejuvUpperRoot hα hc0 hc).exists.choose_spec

/-- `rejuvUpperRoot α c` lies strictly in `(rejuvCurvePeak α, 1)`. -/
theorem rejuvUpperRoot_mem_Ioo {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α) :
    rejuvUpperRoot α c ∈ Set.Ioo (rejuvCurvePeak α) 1 :=
  (rejuvUpperRoot_spec hα hc0 hc).1

/-- `rejuvUpperRoot α c` solves `rejuvCurve α y = c`. -/
theorem rejuvCurve_rejuvUpperRoot {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) : rejuvCurve α (rejuvUpperRoot α c) = c :=
  (rejuvUpperRoot_spec hα hc0 hc).2

/-- Uniqueness characterization of `rejuvUpperRoot α c`. -/
theorem rejuvUpperRoot_unique {α c y : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α)
    (hy : y ∈ Set.Ioo (rejuvCurvePeak α) 1) (hcy : rejuvCurve α y = c) :
    y = rejuvUpperRoot α c :=
  (existsUnique_rejuvUpperRoot hα hc0 hc).unique ⟨hy, hcy⟩ (rejuvUpperRoot_spec hα hc0 hc)

/-- The lower root is strictly smaller than the upper root. -/
theorem rejuvLowerRoot_lt_upperRoot {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) : rejuvLowerRoot α c < rejuvUpperRoot α c :=
  (rejuvLowerRoot_mem_Ioo hα hc0 hc).2.trans (rejuvUpperRoot_mem_Ioo hα hc0 hc).1

/-- Strict superlevel characterization of `rejuvCurve α` on `[0, 1]`: for `0 < c < rejuvCurveMax α`
and `y ∈ [0, 1]`, `c < rejuvCurve α y` holds if and only if `y` lies strictly between the lower and
upper roots. -/
theorem rejuvCurve_gt_iff_mem_Ioo {α c y : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) (hy : y ∈ Set.Icc 0 1) :
    c < rejuvCurve α y ↔ rejuvLowerRoot α c < y ∧ y < rejuvUpperRoot α c := by
  have hy1 := rejuvLowerRoot_mem_Ioo hα hc0 hc
  have hy2 := rejuvUpperRoot_mem_Ioo hα hc0 hc
  rcases le_total y (rejuvCurvePeak α) with hle | hge
  · have hmono := rejuvCurve_strictMonoOn_Icc_left hα
    have hlt : c < rejuvCurve α y ↔ rejuvLowerRoot α c < y := by
      have := hmono.lt_iff_lt ⟨hy1.1.le, hy1.2.le⟩ ⟨hy.1, hle⟩
      rwa [rejuvCurve_rejuvLowerRoot hα hc0 hc] at this
    rw [hlt]
    exact ⟨fun h ↦ ⟨h, lt_of_le_of_lt hle hy2.1⟩, fun h ↦ h.1⟩
  · have hanti := rejuvCurve_strictAntiOn_Icc_right hα
    have hlt : c < rejuvCurve α y ↔ y < rejuvUpperRoot α c := by
      have := hanti.lt_iff_gt ⟨hy2.1.le, hy2.2.le⟩ ⟨hge, hy.2⟩
      rwa [rejuvCurve_rejuvUpperRoot hα hc0 hc] at this
    rw [hlt]
    exact ⟨fun h ↦ ⟨lt_of_lt_of_le hy1.2 hge, h⟩, fun h ↦ h.2⟩

/-- Weak superlevel characterization of `rejuvCurve α` on `[0, 1]`: for `0 < c < rejuvCurveMax α`
and `y ∈ [0, 1]`, `c ≤ rejuvCurve α y` holds if and only if `y` lies in the closed interval between
the lower and upper roots. -/
theorem rejuvCurve_ge_iff_mem_Icc {α c y : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hc : c < rejuvCurveMax α) (hy : y ∈ Set.Icc 0 1) :
    c ≤ rejuvCurve α y ↔ rejuvLowerRoot α c ≤ y ∧ y ≤ rejuvUpperRoot α c := by
  have hy1 := rejuvLowerRoot_mem_Ioo hα hc0 hc
  have hy2 := rejuvUpperRoot_mem_Ioo hα hc0 hc
  rcases le_total y (rejuvCurvePeak α) with hle | hge
  · have hmono := rejuvCurve_strictMonoOn_Icc_left hα
    have hle' : c ≤ rejuvCurve α y ↔ rejuvLowerRoot α c ≤ y := by
      have := hmono.le_iff_le ⟨hy1.1.le, hy1.2.le⟩ ⟨hy.1, hle⟩
      rwa [rejuvCurve_rejuvLowerRoot hα hc0 hc] at this
    rw [hle']
    exact ⟨fun h ↦ ⟨h, hle.trans hy2.1.le⟩, fun h ↦ h.1⟩
  · have hanti := rejuvCurve_strictAntiOn_Icc_right hα
    have hle' : c ≤ rejuvCurve α y ↔ y ≤ rejuvUpperRoot α c := by
      have := hanti.le_iff_ge ⟨hy2.1.le, hy2.2.le⟩ ⟨hge, hy.2⟩
      rwa [rejuvCurve_rejuvUpperRoot hα hc0 hc] at this
    rw [hle']
    exact ⟨fun h ↦ ⟨hy1.2.le.trans hge, h⟩, fun h ↦ h.2⟩

/-- When `rejuvCurveMax α ≤ c`, no point in `[0, 1]` satisfies `c < rejuvCurve α y`. -/
theorem not_lt_rejuvCurve_of_max_le {α c : ℝ} (hα : 0 < α) (hc : rejuvCurveMax α ≤ c) :
    ∀ y ∈ Set.Icc 0 1, ¬ (c < rejuvCurve α y) := by
  intro y hy
  exact not_lt.mpr ((rejuvCurve_le_max hα hy).trans hc)

/-! ### Strict Monotonicity of the Roots in `c` and `α` -/

/-- Strict contraction of the root interval `(rejuvLowerRoot α c, rejuvUpperRoot α c)` as the level
`c` increases. -/
theorem rejuvRoots_strictMono_c {α c₁ c₂ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < rejuvCurveMax α) :
    rejuvLowerRoot α c₁ < rejuvLowerRoot α c₂ ∧
      rejuvLowerRoot α c₂ < rejuvUpperRoot α c₂ ∧
      rejuvUpperRoot α c₂ < rejuvUpperRoot α c₁ := by
  have hc₁_max : c₁ < rejuvCurveMax α := hc₁₂.trans hc₂
  have hc₂_pos : 0 < c₂ := hc₁.trans hc₁₂
  have hl₁ := rejuvLowerRoot_mem_Ioo hα hc₁ hc₁_max
  have hl₂ := rejuvLowerRoot_mem_Ioo hα hc₂_pos hc₂
  have hu₁ := rejuvUpperRoot_mem_Ioo hα hc₁ hc₁_max
  have hu₂ := rejuvUpperRoot_mem_Ioo hα hc₂_pos hc₂
  refine ⟨?_, rejuvLowerRoot_lt_upperRoot hα hc₂_pos hc₂, ?_⟩
  · have hmono := rejuvCurve_strictMonoOn_Icc_left hα
    rw [← hmono.lt_iff_lt ⟨hl₁.1.le, hl₁.2.le⟩ ⟨hl₂.1.le, hl₂.2.le⟩,
      rejuvCurve_rejuvLowerRoot hα hc₁ hc₁_max, rejuvCurve_rejuvLowerRoot hα hc₂_pos hc₂]
    exact hc₁₂
  · have hanti := rejuvCurve_strictAntiOn_Icc_right hα
    rw [← hanti.lt_iff_gt ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩,
      rejuvCurve_rejuvUpperRoot hα hc₁ hc₁_max, rejuvCurve_rejuvUpperRoot hα hc₂_pos hc₂]
    exact hc₁₂

/-- For every interior point `y ∈ (0, 1)`, `rejuvCurve α y` is strictly increasing in `α`. -/
theorem rejuvCurve_strictMono_alpha {α₁ α₂ y : ℝ} (hα : α₁ < α₂) (hy : y ∈ Set.Ioo 0 1) :
    rejuvCurve α₁ y < rejuvCurve α₂ y := by
  simp only [rejuvCurve_apply]
  have hrpow : y ^ (1 + α₂) < y ^ (1 + α₁) :=
    Real.rpow_lt_rpow_of_exponent_gt hy.1 hy.2 (by linarith)
  linarith

/-- The maximum value `rejuvCurveMax α` is strictly increasing in `α > 0`. -/
theorem rejuvCurveMax_strictMono {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂) :
    rejuvCurveMax α₁ < rejuvCurveMax α₂ := by
  have hp₁ := rejuvCurvePeak_mem_Ioo hα₁
  have hα₂ : 0 < α₂ := hα₁.trans hα
  calc
    rejuvCurveMax α₁ = rejuvCurve α₁ (rejuvCurvePeak α₁) := rejuvCurveMax_def α₁
    _ < rejuvCurve α₂ (rejuvCurvePeak α₁) := rejuvCurve_strictMono_alpha hα hp₁
    _ ≤ rejuvCurveMax α₂ := rejuvCurve_le_max hα₂ ⟨hp₁.1.le, hp₁.2.le⟩

/-- Strict expansion of the root interval `(rejuvLowerRoot α c, rejuvUpperRoot α c)` as the exponent
`α` increases. -/
theorem rejuvRoots_strictMono_alpha {α₁ α₂ c : ℝ} (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    (hc0 : 0 < c) (hc : c < rejuvCurveMax α₁) :
    rejuvLowerRoot α₂ c < rejuvLowerRoot α₁ c ∧
      rejuvLowerRoot α₁ c < rejuvUpperRoot α₁ c ∧
      rejuvUpperRoot α₁ c < rejuvUpperRoot α₂ c := by
  have hα₂ : 0 < α₂ := hα₁.trans hα
  have hc₂ : c < rejuvCurveMax α₂ := hc.trans (rejuvCurveMax_strictMono hα₁ hα)
  have hp₁ := rejuvCurvePeak_mem_Ioo hα₁
  have hl₁ := rejuvLowerRoot_mem_Ioo hα₁ hc0 hc
  have hu₁ := rejuvUpperRoot_mem_Ioo hα₁ hc0 hc
  have hl₁_Ioo : rejuvLowerRoot α₁ c ∈ Set.Ioo 0 1 := ⟨hl₁.1, hl₁.2.trans hp₁.2⟩
  have hu₁_Ioo : rejuvUpperRoot α₁ c ∈ Set.Ioo 0 1 := ⟨hp₁.1.trans hu₁.1, hu₁.2⟩
  have hl_gt : c < rejuvCurve α₂ (rejuvLowerRoot α₁ c) := by
    have := rejuvCurve_strictMono_alpha hα hl₁_Ioo
    rwa [rejuvCurve_rejuvLowerRoot hα₁ hc0 hc] at this
  have hu_gt : c < rejuvCurve α₂ (rejuvUpperRoot α₁ c) := by
    have := rejuvCurve_strictMono_alpha hα hu₁_Ioo
    rwa [rejuvCurve_rejuvUpperRoot hα₁ hc0 hc] at this
  have hl_mem := (rejuvCurve_gt_iff_mem_Ioo hα₂ hc0 hc₂ ⟨hl₁_Ioo.1.le, hl₁_Ioo.2.le⟩).mp hl_gt
  have hu_mem := (rejuvCurve_gt_iff_mem_Ioo hα₂ hc0 hc₂ ⟨hu₁_Ioo.1.le, hu₁_Ioo.2.le⟩).mp hu_gt
  exact ⟨hl_mem.1, rejuvLowerRoot_lt_upperRoot hα₁ hc0 hc, hu_mem.2⟩

/-! ### Integer-Point Characterization of Rejuvenation States -/

/-- Every level `c ∈ (0, rejuvCurveMax α)` is strictly less than the corresponding lower root. -/
theorem lt_rejuvLowerRoot {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc : c < rejuvCurveMax α) :
    c < rejuvLowerRoot α c := by
  have hy1_pos : 0 < rejuvLowerRoot α c := (rejuvLowerRoot_mem_Ioo hα hc0 hc).1
  have hrpow_pos : 0 < (rejuvLowerRoot α c) ^ (1 + α) := Real.rpow_pos_of_pos hy1_pos (1 + α)
  have heq : rejuvLowerRoot α c - (rejuvLowerRoot α c) ^ (1 + α) = c := by
    simpa [rejuvCurve_apply] using rejuvCurve_rejuvLowerRoot hα hc0 hc
  linarith

/-- For `0 < m < n`, `0 ≤ p < 1`, `0 < α`, and `c = m / ((1 - p) * n) < rejuvCurveMax α`, the
threshold `m / n` is strictly smaller than the lower root `rejuvLowerRoot α c`. -/
theorem div_lt_rejuvLowerRoot {m n : ℕ} {p α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - p) * n) < rejuvCurveMax α) :
    (m : ℝ) / n < rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hc0 : 0 < (m : ℝ) / ((1 - p) * n) := by positivity
  have hle : (m : ℝ) / n ≤ (m : ℝ) / ((1 - p) * n) := by
    rw [div_le_div_iff₀ hn_pos (mul_pos h1p_pos hn_pos)]
    have h1p_le : 1 - p ≤ 1 := by linarith
    nlinarith [mul_pos hm_pos hn_pos]
  exact hle.trans_lt (lt_rejuvLowerRoot hα hc0 hc)

/-- The exact lower endpoint `⌊n * y₁⌋₊ + 1 - m` is strictly positive whenever `m / n < y₁`. -/
theorem rejuvStates_lower_pos {m n : ℕ} {p α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - p) * n) < rejuvCurveMax α) :
    0 < ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ + 1 - m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hlt := div_lt_rejuvLowerRoot hm hmn hp0 hp1 hα hc
  have hmul : (m : ℝ) < (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n)) := by
    rwa [div_lt_iff₀ hn_pos, mul_comm] at hlt
  have hle : m ≤ ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ :=
    Nat.le_floor hmul.le
  omega

/-- The exact upper endpoint `⌈n * y₂⌉₊ - 1 - m` is strictly less than `n - m`. -/
theorem rejuvStates_upper_lt {m n : ℕ} {p α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : p < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - p) * n) < rejuvCurveMax α) :
    ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ - 1 - m < n - m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hc0 : 0 < (m : ℝ) / ((1 - p) * n) := by positivity
  have hu := rejuvUpperRoot_mem_Ioo hα hc0 hc
  have hmul : (n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n)) < n := by
    nlinarith [hu.2]
  have hceil : ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ ≤ n :=
    Nat.ceil_le.mpr hmul.le
  omega

/-- Exact integer-interval characterization of the rejuvenation states when
`c = m / ((1 - p) * n) < rejuvCurveMax α`: the set equals
`Set.Icc (⌊n * y₁⌋₊ + 1 - m) (⌈n * y₂⌉₊ - 1 - m)`, which is empty when the lower endpoint exceeds
the upper endpoint. -/
theorem rejuvStates_eq_Icc {m n : ℕ} {p α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - p) * n) < rejuvCurveMax α) :
    {i : ℕ | i < n - m ∧ (m : ℝ) / ((1 - p) * n) < rejuvCurve α ((i + m : ℝ) / n)} =
      Set.Icc (⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ + 1 - m)
        (⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ - 1 - m) := by
  set c : ℝ := (m : ℝ) / ((1 - p) * n)
  set y₁ : ℝ := rejuvLowerRoot α c
  set y₂ : ℝ := rejuvUpperRoot α c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hc0 : 0 < c := by positivity
  have hy1_pos : 0 < y₁ := (rejuvLowerRoot_mem_Ioo hα hc0 hc).1
  have hy1_lt_y2 : y₁ < y₂ := rejuvLowerRoot_lt_upperRoot hα hc0 hc
  have hm_lt_ny1 : (m : ℝ) < (n : ℝ) * y₁ := by
    have hlt := div_lt_rejuvLowerRoot hm hmn hp0 hp1 hα hc
    rwa [div_lt_iff₀ hn_pos, mul_comm] at hlt
  have hm_le_floor : m ≤ ⌊(n : ℝ) * y₁⌋₊ := Nat.le_floor hm_lt_ny1.le
  have hm_lt_ny2 : (m : ℝ) < (n : ℝ) * y₂ :=
    hm_lt_ny1.trans (mul_lt_mul_of_pos_left hy1_lt_y2 hn_pos)
  have hm_lt_ceil : m < ⌈(n : ℝ) * y₂⌉₊ := Nat.lt_ceil.mpr hm_lt_ny2
  have hupper_lt : ⌈(n : ℝ) * y₂⌉₊ - 1 - m < n - m := rejuvStates_upper_lt hm hmn hp1 hα hc
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hi_lt, hgt⟩
    have hy_mem : ((i + m : ℝ) / n) ∈ Set.Icc 0 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn_pos]
      have hsum : i + m ≤ n := by omega
      exact_mod_cast hsum
    have hroots := (rejuvCurve_gt_iff_mem_Ioo hα hc0 hc hy_mem).mp hgt
    have h1 : (n : ℝ) * y₁ < ((i + m : ℕ) : ℝ) := by
      have := (lt_div_iff₀ hn_pos).mp hroots.1
      push_cast
      linarith
    have h2 : ((i + m : ℕ) : ℝ) < (n : ℝ) * y₂ := by
      have := (div_lt_iff₀ hn_pos).mp hroots.2
      push_cast
      linarith
    have h1' : ⌊(n : ℝ) * y₁⌋₊ < i + m := (Nat.floor_lt (by positivity)).mpr h1
    have h2' : i + m < ⌈(n : ℝ) * y₂⌉₊ := Nat.lt_ceil.mpr h2
    omega
  · rintro ⟨hi1, hi2⟩
    have hi_lt : i < n - m := lt_of_le_of_lt hi2 hupper_lt
    refine ⟨hi_lt, ?_⟩
    have hy_mem : ((i + m : ℝ) / n) ∈ Set.Icc 0 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn_pos]
      have hsum : i + m ≤ n := by omega
      exact_mod_cast hsum
    rw [rejuvCurve_gt_iff_mem_Ioo hα hc0 hc hy_mem]
    have h1' : ⌊(n : ℝ) * y₁⌋₊ < i + m := by omega
    have h2' : i + m < ⌈(n : ℝ) * y₂⌉₊ := by omega
    have h1 : (n : ℝ) * y₁ < ((i + m : ℕ) : ℝ) := (Nat.floor_lt (by positivity)).mp h1'
    have h2 : ((i + m : ℕ) : ℝ) < (n : ℝ) * y₂ := Nat.lt_ceil.mp h2'
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hn_pos]
      push_cast at h1
      linarith
    · rw [div_lt_iff₀ hn_pos]
      push_cast at h2
      linarith

/-- For any parameters `0 < m < n`, `0 ≤ p < 1`, and `0 < α`, the set of rejuvenation states is
either empty or a nonempty discrete interval `Set.Icc i₁ i₂` with `0 < i₁ ≤ i₂ < n - m`, where
`i₁ = ⌊n * y₁⌋₊ + 1 - m` and `i₂ = ⌈n * y₂⌉₊ - 1 - m`. -/
theorem rejuvStates_empty_or_Icc {m n : ℕ} {p α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 0 < α) :
    {i : ℕ | i < n - m ∧ (m : ℝ) / ((1 - p) * n) < rejuvCurve α ((i + m : ℝ) / n)} = ∅ ∨
      ((m : ℝ) / ((1 - p) * n) < rejuvCurveMax α ∧
        let i₁ := ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ + 1 - m
        let i₂ := ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ - 1 - m
        0 < i₁ ∧ i₁ ≤ i₂ ∧ i₂ < n - m ∧
          {i : ℕ | i < n - m ∧ (m : ℝ) / ((1 - p) * n) < rejuvCurve α ((i + m : ℝ) / n)} =
            Set.Icc i₁ i₂) := by
  by_cases hc : (m : ℝ) / ((1 - p) * n) < rejuvCurveMax α
  · set i₁ := ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ + 1 - m
    set i₂ := ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ - 1 - m
    have heq := rejuvStates_eq_Icc hm hmn hp0 hp1 hα hc
    by_cases hle : i₁ ≤ i₂
    · exact Or.inr ⟨hc, rejuvStates_lower_pos hm hmn hp0 hp1 hα hc, hle,
        rejuvStates_upper_lt hm hmn hp1 hα hc, heq⟩
    · left
      rw [heq, Set.Icc_eq_empty hle]
  · left
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hi_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
    have hy_mem : ((i + m : ℝ) / n) ∈ Set.Icc 0 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn_pos]
      have hsum : i + m ≤ n := by omega
      exact_mod_cast hsum
    exact not_lt_rejuvCurve_of_max_le hα (not_lt.mp hc) _ hy_mem

private lemma nat_ceil_eq_floor_add_one_of_not_int {x : ℝ} (hx : 0 ≤ x)
    (hnot : ∀ k : ℤ, (k : ℝ) ≠ x) : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
  have hlt : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) (by
    intro heq
    exact hnot (⌊x⌋₊ : ℤ) (by exact_mod_cast heq))
  have hle : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one x).le
  exact le_antisymm (Nat.ceil_le.mpr hle) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt))

/-- When neither `n * y₁` nor `n * y₂` is an integer, the exact rejuvenation interval has endpoints
`⌈n * y₁⌉₊ - m` and `⌊n * y₂⌋₊ - m`. -/
theorem rejuvStates_eq_Icc_of_not_int {m n : ℕ} {p α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - p) * n) < rejuvCurveMax α)
    (h1 : ∀ k : ℤ, (k : ℝ) ≠ (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n)))
    (h2 : ∀ k : ℤ, (k : ℝ) ≠ (n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))) :
    {i : ℕ | i < n - m ∧ (m : ℝ) / ((1 - p) * n) < rejuvCurve α ((i + m : ℝ) / n)} =
      Set.Icc (⌈(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ - m)
        (⌊(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ - m) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hc0 : 0 < (m : ℝ) / ((1 - p) * n) := by positivity
  have hy1_pos : 0 < rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n)) :=
    (rejuvLowerRoot_mem_Ioo hα hc0 hc).1
  have hy2_pos : 0 < rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n)) :=
    (rejuvCurvePeak_mem_Ioo hα).1.trans (rejuvUpperRoot_mem_Ioo hα hc0 hc).1
  have hc1 : ⌈(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ =
      ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ + 1 :=
    nat_ceil_eq_floor_add_one_of_not_int (by positivity) h1
  have hc2 : ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌉₊ =
      ⌊(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - p) * n))⌋₊ + 1 :=
    nat_ceil_eq_floor_add_one_of_not_int (by positivity) h2
  rw [rejuvStates_eq_Icc hm hmn hp0 hp1 hα hc, hc1, hc2, Nat.add_sub_cancel]

/-! ### Boundary Counterexample at Integer Roots -/

/-- Exact roots `y₁ = 1 / 5` and `y₂ = 4 / 5` for `α = 1` and `c = 1 / ((1 - 3 / 8) * 10)`. -/
theorem counterexample_roots :
    rejuvLowerRoot 1 ((1 : ℝ) / ((1 - 3 / 8) * 10)) = 1 / 5 ∧
      rejuvUpperRoot 1 ((1 : ℝ) / ((1 - 3 / 8) * 10)) = 4 / 5 := by
  have hα : (0 : ℝ) < 1 := by norm_num
  have hpeak : rejuvCurvePeak 1 = 1 / 2 := by
    rw [rejuvCurvePeak_def]
    norm_num
  have hmax : rejuvCurveMax 1 = 1 / 4 := by
    rw [rejuvCurveMax_def, hpeak, rejuvCurve_apply]
    have hpow : ((1 : ℝ) / 2) ^ (1 + (1 : ℝ)) = ((1 : ℝ) / 2) ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    rw [hpow]
    norm_num
  have hc0 : (0 : ℝ) < (1 : ℝ) / ((1 - 3 / 8) * 10) := by norm_num
  have hc : (1 : ℝ) / ((1 - 3 / 8) * 10) < rejuvCurveMax 1 := by
    rw [hmax]
    norm_num
  have hv1 : rejuvCurve 1 (1 / 5) = (1 : ℝ) / ((1 - 3 / 8) * 10) := by
    rw [rejuvCurve_apply]
    have hpow : ((1 : ℝ) / 5) ^ (1 + (1 : ℝ)) = ((1 : ℝ) / 5) ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    rw [hpow]
    norm_num
  have hv2 : rejuvCurve 1 (4 / 5) = (1 : ℝ) / ((1 - 3 / 8) * 10) := by
    rw [rejuvCurve_apply]
    have hpow : ((4 : ℝ) / 5) ^ (1 + (1 : ℝ)) = ((4 : ℝ) / 5) ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    rw [hpow]
    norm_num
  refine ⟨(rejuvLowerRoot_unique hα hc0 hc ?_ hv1).symm,
    (rejuvUpperRoot_unique hα hc0 hc ?_ hv2).symm⟩
  · rw [hpeak]
    constructor <;> norm_num
  · rw [hpeak]
    constructor <;> norm_num

/-- Counterexample showing that when `n * y₁` and `n * y₂` are integers (`n = 10`, `m = 1`,
`p = 3 / 8`, `α = 1`), the naive formula `[⌈n * y₁⌉₊ - m, ⌊n * y₂⌋₊ - m]` yields `[1, 7]`,
whereas `i = 1` and `i = 7` satisfy equality rather than strict inequality and the true
rejuvenation set is `Set.Icc 2 6`. -/
theorem counterexample_integer_roots :
    let c : ℝ := (1 : ℝ) / ((1 - 3 / 8) * 10)
    ⌈(10 : ℝ) * rejuvLowerRoot 1 c⌉₊ - 1 = 1 ∧
      ⌊(10 : ℝ) * rejuvUpperRoot 1 c⌋₊ - 1 = 7 ∧
      rejuvCurve 1 ((1 + 1 : ℝ) / 10) = c ∧
      rejuvCurve 1 ((7 + 1 : ℝ) / 10) = c ∧
      {i : ℕ | i < 9 ∧ c < rejuvCurve 1 ((i + 1 : ℝ) / 10)} = Set.Icc 2 6 := by
  intro c
  obtain ⟨hy1, hy2⟩ := counterexample_roots
  have hα : (0 : ℝ) < 1 := by norm_num
  have hpeak : rejuvCurvePeak 1 = 1 / 2 := by
    rw [rejuvCurvePeak_def]
    norm_num
  have hmax : rejuvCurveMax 1 = 1 / 4 := by
    rw [rejuvCurveMax_def, hpeak, rejuvCurve_apply]
    have hpow : ((1 : ℝ) / 2) ^ (1 + (1 : ℝ)) = ((1 : ℝ) / 2) ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    rw [hpow]
    norm_num
  have hc : ((1 : ℕ) : ℝ) / ((1 - 3 / 8) * (10 : ℕ)) < rejuvCurveMax 1 := by
    rw [hmax]
    norm_num
  have h10y1 : (10 : ℝ) * rejuvLowerRoot 1 c = ((2 : ℕ) : ℝ) := by
    rw [hy1]
    norm_num
  have h10y2 : (10 : ℝ) * rejuvUpperRoot 1 c = ((8 : ℕ) : ℝ) := by
    rw [hy2]
    norm_num
  have hceil1 : ⌈(10 : ℝ) * rejuvLowerRoot 1 c⌉₊ = 2 := by
    rw [h10y1, Nat.ceil_natCast]
  have hfloor1 : ⌊(10 : ℝ) * rejuvLowerRoot 1 c⌋₊ = 2 := by
    rw [h10y1, Nat.floor_natCast]
  have hfloor2 : ⌊(10 : ℝ) * rejuvUpperRoot 1 c⌋₊ = 8 := by
    rw [h10y2, Nat.floor_natCast]
  have hceil2 : ⌈(10 : ℝ) * rejuvUpperRoot 1 c⌉₊ = 8 := by
    rw [h10y2, Nat.ceil_natCast]
  have heq1 : rejuvCurve 1 ((1 + 1 : ℝ) / 10) = c := by
    have harg : (1 + 1 : ℝ) / 10 = 1 / 5 := by norm_num
    rw [harg, ← hy1]
    exact rejuvCurve_rejuvLowerRoot hα (by norm_num) (by simpa [c] using hc)
  have heq7 : rejuvCurve 1 ((7 + 1 : ℝ) / 10) = c := by
    have harg : (7 + 1 : ℝ) / 10 = 4 / 5 := by norm_num
    rw [harg, ← hy2]
    exact rejuvCurve_rejuvUpperRoot hα (by norm_num) (by simpa [c] using hc)
  have hset := rejuvStates_eq_Icc (m := 1) (n := 10) (p := 3 / 8) (α := 1)
    (by decide) (by decide) (by norm_num) (by norm_num) hα hc
  have hset' : {i : ℕ | i < 9 ∧ c < rejuvCurve 1 ((i + 1 : ℝ) / 10)} = Set.Icc 2 6 := by
    have hcast : ((1 : ℕ) : ℝ) / ((1 - 3 / 8) * (10 : ℕ)) = c := by
      simp [c]
    have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
    have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hcast, h10, h1, hfloor1, hceil2] at hset
    exact hset
  exact ⟨by omega, by omega, heq1, heq7, hset'⟩

/-! ### Worked Numerical Example (`n = 100, m = 15, p = 1 / 2, α = 2`) -/

private lemma rejuvCurve_two_eq (y : ℝ) : rejuvCurve 2 y = y - y ^ (3 : ℕ) := by
  rw [rejuvCurve_apply]
  have h12 : (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) := by norm_num
  rw [h12, Real.rpow_natCast]

/-- Tight rational bounds on the two roots of `y - y ^ 3 = 3 / 10`: the lower root lies in
`(0.33, 0.34)` and the upper root lies in `(0.78, 0.79)`. -/
theorem example_roots_bounds :
    (33 / 100 < rejuvLowerRoot 2 (3 / 10) ∧ rejuvLowerRoot 2 (3 / 10) < 34 / 100) ∧
      (78 / 100 < rejuvUpperRoot 2 (3 / 10) ∧ rejuvUpperRoot 2 (3 / 10) < 79 / 100) := by
  have hα : (0 : ℝ) < 2 := by norm_num
  have hc0 : (0 : ℝ) < 3 / 10 := by norm_num
  have h33 : rejuvCurve 2 (33 / 100) < 3 / 10 := by
    rw [rejuvCurve_two_eq]; norm_num
  have h34 : 3 / 10 < rejuvCurve 2 (34 / 100) := by
    rw [rejuvCurve_two_eq]; norm_num
  have h78 : 3 / 10 < rejuvCurve 2 (78 / 100) := by
    rw [rejuvCurve_two_eq]; norm_num
  have h79 : rejuvCurve 2 (79 / 100) < 3 / 10 := by
    rw [rejuvCurve_two_eq]; norm_num
  have hc : (3 : ℝ) / 10 < rejuvCurveMax 2 :=
    h34.trans_le (rejuvCurve_le_max hα ⟨by norm_num, by norm_num⟩)
  have h34_mem :=
    (rejuvCurve_gt_iff_mem_Ioo hα hc0 hc ⟨by norm_num, by norm_num⟩).mp h34
  have h78_mem :=
    (rejuvCurve_gt_iff_mem_Ioo hα hc0 hc ⟨by norm_num, by norm_num⟩).mp h78
  have h33_not : ¬ (rejuvLowerRoot 2 (3 / 10) ≤ 33 / 100 ∧ 33 / 100 ≤ rejuvUpperRoot 2 (3 / 10)) :=
    (rejuvCurve_ge_iff_mem_Icc hα hc0 hc ⟨by norm_num, by norm_num⟩).not.mp (not_le.mpr h33)
  have h79_not : ¬ (rejuvLowerRoot 2 (3 / 10) ≤ 79 / 100 ∧ 79 / 100 ≤ rejuvUpperRoot 2 (3 / 10)) :=
    (rejuvCurve_ge_iff_mem_Icc hα hc0 hc ⟨by norm_num, by norm_num⟩).not.mp (not_le.mpr h79)
  have h33_lt : 33 / 100 < rejuvLowerRoot 2 (3 / 10) := by
    by_contra hle
    exact h33_not ⟨not_lt.mp hle, by linarith [h78_mem.2]⟩
  have h79_gt : rejuvUpperRoot 2 (3 / 10) < 79 / 100 := by
    by_contra hle
    exact h79_not ⟨by linarith [h34_mem.1], not_lt.mp hle⟩
  exact ⟨⟨h33_lt, h34_mem.1⟩, ⟨h78_mem.2, h79_gt⟩⟩

/-- For the example parameters `n = 100`, `m = 15`, `p = 1 / 2`, and `α = 2` (so `c = 3 / 10`),
the set of rejuvenation states is precisely `Set.Icc 19 63`. -/
theorem example_rejuv_set :
    {i : ℕ | i < 85 ∧ (3 : ℝ) / 10 < rejuvCurve 2 ((i + 15 : ℝ) / 100)} = Set.Icc 19 63 := by
  have hα : (0 : ℝ) < 2 := by norm_num
  have h34 : (3 : ℝ) / 10 < rejuvCurve 2 (34 / 100) := by
    rw [rejuvCurve_two_eq]; norm_num
  have hc_eq : ((15 : ℕ) : ℝ) / ((1 - 1 / 2) * (100 : ℕ)) = (3 : ℝ) / 10 := by norm_num
  have hc : ((15 : ℕ) : ℝ) / ((1 - 1 / 2) * (100 : ℕ)) < rejuvCurveMax 2 := by
    rw [hc_eq]
    exact h34.trans_le (rejuvCurve_le_max hα ⟨by norm_num, by norm_num⟩)
  have hset := rejuvStates_eq_Icc (m := 15) (n := 100) (p := 1 / 2) (α := 2)
    (by decide) (by decide) (by norm_num) (by norm_num) hα hc
  obtain ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩ := example_roots_bounds
  have hfloor1 : ⌊(100 : ℝ) * rejuvLowerRoot 2 (3 / 10)⌋₊ = 33 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> linarith
  have hceil2 : ⌈(100 : ℝ) * rejuvUpperRoot 2 (3 / 10)⌉₊ = 79 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by linarith)
    · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith))
  have h100 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  have h15 : ((15 : ℕ) : ℝ) = 15 := by norm_num
  rw [hc_eq, h100, h15, hfloor1, hceil2] at hset
  exact hset

end

end Papers.arxiv_2402_07111

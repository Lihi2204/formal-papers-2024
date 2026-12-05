module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Representation of Linear
   Waves in Inhomogeneous Media", arXiv:2410.13197 (v1), https://arxiv.org/abs/2410.13197v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13197/README.md.
-/

public import Papers.arxiv_2410_13197.Defs
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Riccati Reduction and Explicit Parameter Families for First-Rank Cascade Solutions

Inverse-function reduction of $a'(x) = r / (m x + m_1 - (c_1 x + c_2) a)^2$ to the
Riccati equation and analysis of the four parameter families in Section 3 of
O. V. Kaptsov, *Representation of Linear Waves in Inhomogeneous Media* (`arXiv:2410.13197v1`).

## Main declarations

* `Papers.arxiv_2410_13197.deriv_eq_riccati_inv_iff`: local inverse-function equivalence between
  `\label{a'=}` on $U$ and `IsRiccatiCascadeSolutionOn` on $V$.
* `Papers.arxiv_2410_13197.riccatiEx1`, `Papers.arxiv_2410_13197.riccatiTanhCoord`,
  `riccatiTanhInv`: first Riccati family, coordinate $x = y - \tanh y$, global inverse $a(x)$,
  smoothness on $\mathbb{R} \setminus \{0\}$, blow-up at
  $x = 0$, and oblique asymptotes.
* `Papers.arxiv_2410_13197.riccatiTanCoord`, `Papers.arxiv_2410_13197.riccatiTanInv`: second
  Riccati family $x = y - \tan(y + b)$ and its strictly decreasing inverse onto
  $(-b - \pi / 2, -b + \pi / 2)$, horizontal asymptotes, smoothness on
  $\mathbb{R} \setminus \{-b\}$, non-differentiability at $x = -b$, and $K^2(x) \to +\infty$.
* `Papers.arxiv_2410_13197.riccatiEx3Printed`, `Papers.arxiv_2410_13197.riccatiEx3`: third
  Riccati family, counterexample to the printed sign, and verified general solution.
* `Papers.arxiv_2410_13197.riccatiEx4S1`, `Papers.arxiv_2410_13197.riccatiEx4S2`,
  `Papers.arxiv_2410_13197.riccatiEx4Printed`, `Papers.arxiv_2410_13197.riccatiEx4`: fourth
  Riccati family, counterexample to the printed expression, and verified general rational solution
  $x(y) = 1 + 3 / ((1 - y)^3 + b)$ plus equilibrium $x(y) = 1$.

## Source correspondence

* `main.tex`, lines 248–284,
  `\label{x=y}` (`arXiv:2410.13197v1`).

## Formalization Notes

* **Section 3, lines 263 and 265 (`\label{x=y}` oblique asymptotes)**: Since
  $\lim_{y \to \pm\infty} (x(y) - y) = \mp 1 \neq 0$ and $\lim_{x \to \pm\infty} (a(x) - x) =
  \pm 1 \neq 0$, the oblique asymptotes are $x = y \mp 1$ ($y = x \pm 1$) rather than $x = y$.
* **Section 3, line 271 ($x = y - \tan(y + b)$ inverse smoothness)**: Since
  $\frac{dx}{dy}(-b) = -\tan^2(0) = 0$, the global inverse $a_b(x)$ satisfies $a_b(-b) = -b$ and
  is not differentiable at $x = -b$, while it is $C^\infty$ on $\mathbb{R} \setminus \{-b\}$.
* **Section 3, line 277 (third Riccati example sign)**: The printed formula omits an overall minus
  sign (`not_isRiccatiEx3Printed`); `riccatiEx3` solves `\label{Ric}` for all $b \in \mathbb{R}$.
* **Section 3, lines 281–283 (fourth Riccati example)**: For $r = c_1 = m = 1, c_2 = m_1 = -1$,
  `\label{Ric}` reduces to $x' = (x - 1)^2 (1 - y)^2$; the printed $S_1, S_2$ formula fails
  (`not_isRiccatiEx4Printed`), whereas $x(y) = 1 + 3 / ((1 - y)^3 + b)$ and $x(y) = 1$ solve it.
-/

public section

namespace Papers.arxiv_2410_13197

open Filter Set
open scoped Topology

/-! ### 1. Inverse-Function Reduction to the Riccati Equation -/

section InverseReduction

/-- Local inverse-function equivalence between $a'(x) = r / (m x + m_1 - (c_1 x + c_2) a(x))^2$
on $U$ and `IsRiccatiCascadeSolutionOn` on $V$. -/
theorem deriv_eq_riccati_inv_iff {r c₁ c₂ m m₁ : ℝ} {a xFn : ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (haU : MapsTo a U V) (hxV : MapsTo xFn V U)
    (hleft : ∀ x ∈ U, xFn (a x) = x) (hright : ∀ y ∈ V, a (xFn y) = y)
    (ha_diff : DifferentiableOn ℝ a U) (hx_diff : DifferentiableOn ℝ xFn V)
    (hr : r ≠ 0) (hden : ∀ x ∈ U, m * x + m₁ - (c₁ * x + c₂) * a x ≠ 0) :
    (∀ x ∈ U, deriv a x = r / (m * x + m₁ - (c₁ * x + c₂) * a x) ^ 2) ↔
      IsRiccatiCascadeSolutionOn r c₁ c₂ m m₁ xFn V := by
  rw [isRiccatiCascadeSolutionOn_iff]
  refine ⟨fun ha_eq ↦ ⟨hx_diff, fun y hy ↦ ?_⟩, fun ⟨_, hx_eq⟩ x hx ↦ ?_⟩
  · have hxU : xFn y ∈ U := hxV hy
    have hda : DifferentiableAt ℝ a (xFn y) := ha_diff.differentiableAt (hU.mem_nhds hxU)
    have hdx : DifferentiableAt ℝ xFn y := hx_diff.differentiableAt (hV.mem_nhds hy)
    have hev := Filter.eventuallyEq_of_mem (hV.mem_nhds hy) fun z hz ↦ hright z hz
    have hprod : deriv a (xFn y) * deriv xFn y = 1 :=
      (hda.hasDerivAt.comp y hdx.hasDerivAt).unique ((hasDerivAt_id y).congr_of_eventuallyEq hev)
    have ha_val : deriv a (xFn y) = r / (m * xFn y + m₁ - (c₁ * xFn y + c₂) * y) ^ 2 := by
      simpa only [hright y hy] using ha_eq (xFn y) hxU
    have hsq : (m * xFn y + m₁ - (c₁ * xFn y + c₂) * y) ^ 2 ≠ 0 := by
      have hne := hden (xFn y) hxU; rw [hright y hy] at hne; exact pow_ne_zero 2 hne
    rw [ha_val, div_mul_eq_mul_div, div_eq_one_iff_eq hsq] at hprod
    exact eq_div_of_mul_eq hr (by linarith)
  · have hyV : a x ∈ V := haU hx
    have hda : DifferentiableAt ℝ a x := ha_diff.differentiableAt (hU.mem_nhds hx)
    have hdx : DifferentiableAt ℝ xFn (a x) := hx_diff.differentiableAt (hV.mem_nhds hyV)
    have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ hleft z hz
    have hprod : deriv xFn (a x) * deriv a x = 1 :=
      (hdx.hasDerivAt.comp x hda.hasDerivAt).unique ((hasDerivAt_id x).congr_of_eventuallyEq hev)
    have hx_val : deriv xFn (a x) = (m * x + m₁ - (c₁ * x + c₂) * a x) ^ 2 / r := by
      simpa only [hleft x hx] using hx_eq (a x) hyV
    rw [hx_val, div_mul_eq_mul_div, div_eq_one_iff_eq hr] at hprod
    exact eq_div_of_mul_eq (pow_ne_zero 2 (hden x hx)) (by linarith)

end InverseReduction

/-! ### 2. First Riccati Example ($r = 1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$) and `y - tanh y` -/

section Example1

/-- General solution family $x(y) = y - (b e^{2y} + 1) / (b e^{2y} - 1)$ of `\label{Ric}` for
$r = 1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$. -/
noncomputable def riccatiEx1 (b y : ℝ) : ℝ :=
  y - (b * Real.exp (2 * y) + 1) / (b * Real.exp (2 * y) - 1)

lemma riccatiEx1_def (b : ℝ) :
    riccatiEx1 b = fun y ↦ y - (b * Real.exp (2 * y) + 1) / (b * Real.exp (2 * y) - 1) := by rfl

@[simp] theorem riccatiEx1_apply (b y : ℝ) :
    riccatiEx1 b y = y - (b * Real.exp (2 * y) + 1) / (b * Real.exp (2 * y) - 1) := by rfl

/-- Hyperbolic tangent coordinate $x(y) = y - \tanh y$. -/
noncomputable def riccatiTanhCoord (y : ℝ) : ℝ := y - Real.tanh y

lemma riccatiTanhCoord_def : riccatiTanhCoord = fun y ↦ y - Real.tanh y := by rfl

@[simp] theorem riccatiTanhCoord_apply (y : ℝ) : riccatiTanhCoord y = y - Real.tanh y := by rfl

theorem riccatiTanhCoord_zero : riccatiTanhCoord 0 = 0 := by simp [Real.tanh_zero]

theorem riccatiTanhCoord_neg (y : ℝ) : riccatiTanhCoord (-y) = -riccatiTanhCoord y := by
  simp [Real.tanh_neg]; ring

private lemma hasDerivAt_exp_two_mul (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (2 * z)) (Real.exp (2 * y) * 2) y := by
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
  exact Real.hasDerivAt_exp (2 * y) |>.comp (h₂ := Real.exp) (h := fun z : ℝ ↦ 2 * z) y hlin

private lemma hasDerivAt_riccatiEx1 {b y : ℝ} (hy : b * Real.exp (2 * y) ≠ 1) :
    HasDerivAt (riccatiEx1 b)
      (((b * Real.exp (2 * y) + 1) / (b * Real.exp (2 * y) - 1)) ^ 2) y := by
  rw [riccatiEx1_def]
  have hsub : b * Real.exp (2 * y) - 1 ≠ 0 := sub_ne_zero.mpr hy
  have hexp := hasDerivAt_exp_two_mul y
  have hquot : HasDerivAt (fun z : ℝ ↦ (b * Real.exp (2 * z) + 1) / (b * Real.exp (2 * z) - 1))
      _ y := ((hexp.const_mul b).add_const 1).div ((hexp.const_mul b).sub_const 1) hsub
  refine ((hasDerivAt_id y).sub hquot).congr_deriv ?_
  field_simp [hsub]; ring

/-- For every $b \in \mathbb{R}$, `riccatiEx1 b` solves `\label{Ric}` with
$r = 1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$ on $\{y \in \mathbb{R} \mid b e^{2y} \neq 1\}$. -/
theorem isRiccatiCascadeSolutionOn_riccatiEx1 (b : ℝ) :
    IsRiccatiCascadeSolutionOn 1 0 1 1 0 (riccatiEx1 b) {y : ℝ | b * Real.exp (2 * y) ≠ 1} := by
  rw [isRiccatiCascadeSolutionOn_iff]
  refine ⟨fun y hy ↦ (hasDerivAt_riccatiEx1 hy).differentiableAt.differentiableWithinAt,
    fun y hy ↦ ?_⟩
  rw [(hasDerivAt_riccatiEx1 hy).deriv, riccatiEx1_apply]
  have hsub : b * Real.exp (2 * y) - 1 ≠ 0 := sub_ne_zero.mpr hy
  field_simp [hsub]; ring

/-- At $b = -1$, `riccatiEx1 (-1)` coincides globally with `riccatiTanhCoord`. -/
theorem riccatiEx1_neg_one_eq_riccatiTanhCoord (y : ℝ) :
    riccatiEx1 (-1) y = riccatiTanhCoord y := by
  rw [riccatiEx1_apply, riccatiTanhCoord_apply, Real.tanh_eq]
  have h1 : Real.exp y + Real.exp (-y) ≠ 0 := (add_pos (Real.exp_pos y) (Real.exp_pos (-y))).ne'
  have h2 : -1 * Real.exp (2 * y) - 1 ≠ 0 := by linarith [Real.exp_pos (2 * y)]
  have hexp_neg : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  suffices hq : (-1 * Real.exp (2 * y) + 1) / (-1 * Real.exp (2 * y) - 1) =
      (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) by rw [hq]
  rw [div_eq_div_iff h2 h1, two_mul, Real.exp_add]
  linear_combination -2 * Real.exp y * hexp_neg

/-- `riccatiTanhCoord` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_riccatiTanhCoord {n : WithTop ℕ∞} : ContDiff ℝ n riccatiTanhCoord :=
  contDiff_id.sub Real.contDiff_tanh

/-- Pointwise strict derivative $\frac{d}{dy}(y - \tanh y) = \tanh^2 y$. -/
theorem hasStrictDerivAt_riccatiTanhCoord (y : ℝ) :
    HasStrictDerivAt riccatiTanhCoord (Real.tanh y ^ 2) y := by
  have hd : HasDerivAt riccatiTanhCoord (1 - 1 / Real.cosh y ^ 2) y :=
    (hasDerivAt_id y).sub (Real.hasDerivAt_tanh y)
  rw [show 1 - 1 / Real.cosh y ^ 2 = Real.tanh y ^ 2 by linarith [Real.one_sub_tanh_sq y]] at hd
  exact (contDiff_riccatiTanhCoord (n := 1)).contDiffAt.hasStrictFDerivAt
    hd.hasFDerivAt one_ne_zero

theorem hasDerivAt_riccatiTanhCoord (y : ℝ) :
    HasDerivAt riccatiTanhCoord (Real.tanh y ^ 2) y :=
  (hasStrictDerivAt_riccatiTanhCoord y).hasDerivAt

@[simp] theorem deriv_riccatiTanhCoord (y : ℝ) : deriv riccatiTanhCoord y = Real.tanh y ^ 2 :=
  (hasDerivAt_riccatiTanhCoord y).deriv

/-- `riccatiTanhCoord` solves `\label{Ric}` globally on $\mathbb{R}$ for
$r = 1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$. -/
theorem isRiccatiCascadeSolutionOn_riccatiTanhCoord :
    IsRiccatiCascadeSolutionOn 1 0 1 1 0 riccatiTanhCoord univ := by
  rw [isRiccatiCascadeSolutionOn_iff]
  refine ⟨fun y _ ↦ (hasDerivAt_riccatiTanhCoord y).differentiableAt.differentiableWithinAt,
    fun y _ ↦ ?_⟩
  rw [deriv_riccatiTanhCoord, riccatiTanhCoord_apply]; ring

theorem continuous_riccatiTanhCoord : Continuous riccatiTanhCoord :=
  continuous_id.sub Real.continuous_tanh

/-- `riccatiTanhCoord` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_riccatiTanhCoord : StrictMono riccatiTanhCoord := by
  have hpos : StrictMonoOn riccatiTanhCoord (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_riccatiTanhCoord.continuousOn ?_
    intro y hy; rw [interior_Ici, mem_Ioi] at hy; rw [deriv_riccatiTanhCoord]
    exact sq_pos_of_pos (by simpa only [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr hy)
  have hneg : StrictMonoOn riccatiTanhCoord (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0) continuous_riccatiTanhCoord.continuousOn ?_
    intro y hy; rw [interior_Iic, mem_Iio] at hy; rw [deriv_riccatiTanhCoord]
    exact sq_pos_of_neg (Real.tanh_neg_iff.mpr hy)
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · exact hneg (hab.le.trans hb) hb hab
  · rcases le_or_gt 0 a with ha | ha
    · exact hpos ha hb.le hab
    · exact (hneg ha.le le_rfl ha).trans (hpos le_rfl hb.le hb)

theorem riccatiTanhCoord_eq_zero_iff {y : ℝ} : riccatiTanhCoord y = 0 ↔ y = 0 :=
  ⟨fun h ↦ strictMono_riccatiTanhCoord.injective (h.trans riccatiTanhCoord_zero.symm),
    fun h ↦ h ▸ riccatiTanhCoord_zero⟩

theorem tendsto_riccatiTanhCoord_atTop : Tendsto riccatiTanhCoord atTop atTop :=
  tendsto_id.atTop_add Real.tendsto_tanh_atTop.neg

theorem tendsto_riccatiTanhCoord_atBot : Tendsto riccatiTanhCoord atBot atBot :=
  tendsto_id.atBot_add Real.tendsto_tanh_atBot.neg

theorem surjective_riccatiTanhCoord : Function.Surjective riccatiTanhCoord :=
  continuous_riccatiTanhCoord.surjective tendsto_riccatiTanhCoord_atTop
    tendsto_riccatiTanhCoord_atBot

/-- Order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ induced by `riccatiTanhCoord`. -/
noncomputable def riccatiTanhOrderIso : ℝ ≃o ℝ :=
  strictMono_riccatiTanhCoord.orderIsoOfSurjective riccatiTanhCoord surjective_riccatiTanhCoord

/-- Global homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$ induced by `riccatiTanhCoord`. -/
noncomputable def riccatiTanhHomeomorph : ℝ ≃ₜ ℝ := riccatiTanhOrderIso.toHomeomorph

/-- Global inverse function $a : \mathbb{R} \to \mathbb{R}$ of $x(y) = y - \tanh y$. -/
noncomputable def riccatiTanhInv (x : ℝ) : ℝ := riccatiTanhOrderIso.symm x

lemma riccatiTanhInv_def : riccatiTanhInv = fun x ↦ riccatiTanhOrderIso.symm x := by rfl

theorem riccatiTanhInv_apply (x : ℝ) : riccatiTanhInv x = riccatiTanhOrderIso.symm x := by rfl

theorem riccatiTanhInv_apply_riccatiTanhCoord (y : ℝ) :
    riccatiTanhInv (riccatiTanhCoord y) = y := riccatiTanhOrderIso.symm_apply_apply y

theorem riccatiTanhCoord_apply_riccatiTanhInv (x : ℝ) :
    riccatiTanhCoord (riccatiTanhInv x) = x := riccatiTanhOrderIso.apply_symm_apply x

@[simp] theorem riccatiTanhInv_sub_tanh (y : ℝ) : riccatiTanhInv (y - Real.tanh y) = y := by
  simpa only [riccatiTanhCoord_apply] using riccatiTanhInv_apply_riccatiTanhCoord y

@[simp] theorem sub_tanh_riccatiTanhInv (x : ℝ) :
    riccatiTanhInv x - Real.tanh (riccatiTanhInv x) = x := by
  simpa only [riccatiTanhCoord_apply] using riccatiTanhCoord_apply_riccatiTanhInv x

theorem continuous_riccatiTanhInv : Continuous riccatiTanhInv :=
  riccatiTanhHomeomorph.continuous_symm

theorem strictMono_riccatiTanhInv : StrictMono riccatiTanhInv :=
  riccatiTanhOrderIso.symm.strictMono

@[simp] theorem riccatiTanhInv_zero : riccatiTanhInv 0 = 0 := by
  have h := riccatiTanhInv_apply_riccatiTanhCoord 0; rwa [riccatiTanhCoord_zero] at h

@[simp] theorem riccatiTanhInv_eq_zero_iff {x : ℝ} : riccatiTanhInv x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by
    have hc := congrArg riccatiTanhCoord h
    rwa [riccatiTanhCoord_apply_riccatiTanhInv, riccatiTanhCoord_zero] at hc,
    fun h ↦ h ▸ riccatiTanhInv_zero⟩

theorem tendsto_riccatiTanhInv_atTop : Tendsto riccatiTanhInv atTop atTop :=
  riccatiTanhOrderIso.symm.tendsto_atTop

theorem tendsto_riccatiTanhInv_atBot : Tendsto riccatiTanhInv atBot atBot :=
  riccatiTanhOrderIso.symm.tendsto_atBot

private lemma tanh_riccatiTanhInv_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.tanh (riccatiTanhInv x) ≠ 0 := fun ht ↦
  riccatiTanhInv_eq_zero_iff.not.mpr hx (Real.tanh_injective (ht.trans Real.tanh_zero.symm))

/-- Away from $x = 0$, `riccatiTanhInv` is $C^\infty$ smooth. -/
theorem contDiffAt_riccatiTanhInv {n : WithTop ℕ∞} {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n riccatiTanhInv x := by
  by_cases hn : n = 0
  · subst hn; exact contDiffAt_zero.mpr ⟨univ, univ_mem, continuous_riccatiTanhInv.continuousOn⟩
  · set y := riccatiTanhInv x
    have hf' := (hasStrictDerivAt_riccatiTanhCoord y).hasStrictFDerivAt_equiv
      (pow_ne_zero 2 (tanh_riccatiTanhInv_ne_zero hx))
    have hloc := (contDiff_riccatiTanhCoord.contDiffAt.to_localInverse hf'.hasFDerivAt
      hn).congr_of_eventuallyEq
      (hf'.localInverse_unique (Eventually.of_forall riccatiTanhInv_apply_riccatiTanhCoord))
    rwa [riccatiTanhCoord_apply_riccatiTanhInv] at hloc

/-- For $x \neq 0$, `riccatiTanhInv` has strict derivative $1 / \tanh^2(a(x))$. -/
theorem hasStrictDerivAt_riccatiTanhInv {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt riccatiTanhInv (1 / Real.tanh (riccatiTanhInv x) ^ 2) x := by
  simpa only [one_div] using HasStrictDerivAt.of_local_left_inverse
    continuous_riccatiTanhInv.continuousAt (hasStrictDerivAt_riccatiTanhCoord (riccatiTanhInv x))
    (pow_ne_zero 2 (tanh_riccatiTanhInv_ne_zero hx))
    (Eventually.of_forall riccatiTanhCoord_apply_riccatiTanhInv)

theorem differentiableAt_riccatiTanhInv {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ riccatiTanhInv x :=
  (hasStrictDerivAt_riccatiTanhInv hx).hasDerivAt.differentiableAt

/-- For $x \neq 0$, $a'(x) = 1 / \tanh^2(a(x)) = 1 / (x - a(x))^2$, solving `\label{a'=}`. -/
theorem deriv_riccatiTanhInv {x : ℝ} (hx : x ≠ 0) :
    deriv riccatiTanhInv x = 1 / Real.tanh (riccatiTanhInv x) ^ 2 ∧
      deriv riccatiTanhInv x = 1 / (x - riccatiTanhInv x) ^ 2 := by
  have hd : deriv riccatiTanhInv x = 1 / Real.tanh (riccatiTanhInv x) ^ 2 :=
    (hasStrictDerivAt_riccatiTanhInv hx).hasDerivAt.deriv
  have hsub : x - riccatiTanhInv x = -Real.tanh (riccatiTanhInv x) := by
    linarith [sub_tanh_riccatiTanhInv x]
  exact ⟨hd, by rw [hd, hsub, neg_sq]⟩

/-- `riccatiTanhInv` is not differentiable at $x = 0$ (Section 3, line 263). -/
theorem not_differentiableAt_riccatiTanhInv_zero :
    ¬ DifferentiableAt ℝ riccatiTanhInv 0 := by
  have hd0 : HasDerivAt riccatiTanhCoord 0 (riccatiTanhInv 0) := by
    rw [riccatiTanhInv_zero]; simpa [Real.tanh_zero] using hasDerivAt_riccatiTanhCoord 0
  exact not_differentiableAt_of_local_left_inverse_hasDerivAt_zero hd0
    (Eventually.of_forall riccatiTanhCoord_apply_riccatiTanhInv)

/-- As $x \to 0$ ($x \neq 0$), the derivative $a'(x)$ tends to $+\infty$ (lines 264–265). -/
theorem tendsto_deriv_riccatiTanhInv_nhdsNE_zero :
    Tendsto (deriv riccatiTanhInv) (𝓝[≠] 0) atTop := by
  have hc : Continuous fun x ↦ Real.tanh (riccatiTanhInv x) ^ 2 :=
    (Real.continuous_tanh.comp continuous_riccatiTanhInv).pow 2
  have hcont : Tendsto (fun x ↦ Real.tanh (riccatiTanhInv x) ^ 2) (𝓝 0) (𝓝 0) := by
    simpa [riccatiTanhInv_zero, Real.tanh_zero] using hc.tendsto 0
  have hpos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < Real.tanh (riccatiTanhInv x) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_ne_zero (tanh_riccatiTanhInv_ne_zero (mem_compl_singleton_iff.mp hx))
  refine (tendsto_nhdsWithin_iff.mpr
    ⟨hcont.mono_left nhdsWithin_le_nhds, hpos⟩).inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change (Real.tanh (riccatiTanhInv x) ^ 2)⁻¹ = deriv riccatiTanhInv x
  rw [(deriv_riccatiTanhInv (mem_compl_singleton_iff.mp hx)).1, one_div]

theorem tendsto_riccatiTanhCoord_sub_id_atTop :
    Tendsto (fun y ↦ riccatiTanhCoord y - y) atTop (𝓝 (-1)) := by
  simpa [riccatiTanhCoord_apply] using Real.tendsto_tanh_atTop.neg

theorem tendsto_riccatiTanhCoord_sub_id_atBot :
    Tendsto (fun y ↦ riccatiTanhCoord y - y) atBot (𝓝 1) := by
  simpa [riccatiTanhCoord_apply] using Real.tendsto_tanh_atBot.neg

/-- Counterexample to the printed oblique asymptote $x = y$ at $+\infty$ (line 263). -/
theorem not_tendsto_riccatiTanhCoord_sub_id_atTop_zero :
    ¬ Tendsto (fun y ↦ riccatiTanhCoord y - y) atTop (𝓝 0) := fun h0 ↦ by
  have heq := tendsto_nhds_unique tendsto_riccatiTanhCoord_sub_id_atTop h0; norm_num at heq

/-- Counterexample to the printed oblique asymptote $x = y$ at $-\infty$ (line 263). -/
theorem not_tendsto_riccatiTanhCoord_sub_id_atBot_zero :
    ¬ Tendsto (fun y ↦ riccatiTanhCoord y - y) atBot (𝓝 0) := fun h0 ↦ by
  have heq := tendsto_nhds_unique tendsto_riccatiTanhCoord_sub_id_atBot h0; norm_num at heq

/-- Sharp oblique asymptote of `riccatiTanhCoord` at $+\infty$: $x(y) - (y - 1) \to 0$. -/
theorem tendsto_riccatiTanhCoord_oblique_atTop :
    Tendsto (fun y ↦ riccatiTanhCoord y - (y - 1)) atTop (𝓝 0) := by
  have h := tendsto_riccatiTanhCoord_sub_id_atTop.add_const (1 : ℝ)
  rw [show (-1 : ℝ) + 1 = 0 by norm_num] at h; exact h.congr fun _ ↦ by ring

/-- Sharp oblique asymptote of `riccatiTanhCoord` at $-\infty$: $x(y) - (y + 1) \to 0$. -/
theorem tendsto_riccatiTanhCoord_oblique_atBot :
    Tendsto (fun y ↦ riccatiTanhCoord y - (y + 1)) atBot (𝓝 0) := by
  have h := tendsto_riccatiTanhCoord_sub_id_atBot.sub_const (1 : ℝ)
  rw [show (1 : ℝ) - 1 = 0 by norm_num] at h; exact h.congr fun _ ↦ by ring

theorem tendsto_riccatiTanhInv_sub_id_atTop :
    Tendsto (fun x ↦ riccatiTanhInv x - x) atTop (𝓝 1) :=
  (Real.tendsto_tanh_atTop.comp tendsto_riccatiTanhInv_atTop).congr fun x ↦ by
    change Real.tanh (riccatiTanhInv x) = riccatiTanhInv x - x
    linarith [sub_tanh_riccatiTanhInv x]

theorem tendsto_riccatiTanhInv_sub_id_atBot :
    Tendsto (fun x ↦ riccatiTanhInv x - x) atBot (𝓝 (-1)) :=
  (Real.tendsto_tanh_atBot.comp tendsto_riccatiTanhInv_atBot).congr fun x ↦ by
    change Real.tanh (riccatiTanhInv x) = riccatiTanhInv x - x
    linarith [sub_tanh_riccatiTanhInv x]

/-- Counterexample to the printed oblique asymptote $y = x$ for $a(x)$ at $+\infty$ (line 265). -/
theorem not_tendsto_riccatiTanhInv_sub_id_atTop_zero :
    ¬ Tendsto (fun x ↦ riccatiTanhInv x - x) atTop (𝓝 0) := fun h0 ↦ by
  have heq := tendsto_nhds_unique tendsto_riccatiTanhInv_sub_id_atTop h0; norm_num at heq

/-- Counterexample to the printed oblique asymptote $y = x$ for $a(x)$ at $-\infty$ (line 265). -/
theorem not_tendsto_riccatiTanhInv_sub_id_atBot_zero :
    ¬ Tendsto (fun x ↦ riccatiTanhInv x - x) atBot (𝓝 0) := fun h0 ↦ by
  have heq := tendsto_nhds_unique tendsto_riccatiTanhInv_sub_id_atBot h0; norm_num at heq

/-- Sharp oblique asymptote of `riccatiTanhInv` at $+\infty$: $a(x) - (x + 1) \to 0$. -/
theorem tendsto_riccatiTanhInv_oblique_atTop :
    Tendsto (fun x ↦ riccatiTanhInv x - (x + 1)) atTop (𝓝 0) := by
  have h := tendsto_riccatiTanhInv_sub_id_atTop.sub_const (1 : ℝ)
  rw [show (1 : ℝ) - 1 = 0 by norm_num] at h; exact h.congr fun _ ↦ by ring

/-- Sharp oblique asymptote of `riccatiTanhInv` at $-\infty$: $a(x) - (x - 1) \to 0$. -/
theorem tendsto_riccatiTanhInv_oblique_atBot :
    Tendsto (fun x ↦ riccatiTanhInv x - (x - 1)) atBot (𝓝 0) := by
  have h := tendsto_riccatiTanhInv_sub_id_atBot.add_const (1 : ℝ)
  rw [show (-1 : ℝ) + 1 = 0 by norm_num] at h; exact h.congr fun _ ↦ by ring

end Example1

/-! ### 3. Second Riccati Example ($r = -1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$) and
`y - tan(y + b)` -/

section Example2

/-- Tangent coordinate family $x(y) = y - \tan(y + b)$ solving `\label{Ric}` for
$r = -1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$ (Section 3, line 270). -/
noncomputable def riccatiTanCoord (b y : ℝ) : ℝ := y - Real.tan (y + b)

lemma riccatiTanCoord_def (b : ℝ) : riccatiTanCoord b = fun y ↦ y - Real.tan (y + b) := by rfl

@[simp] theorem riccatiTanCoord_apply (b y : ℝ) : riccatiTanCoord b y = y - Real.tan (y + b) := by
  rfl

theorem riccatiTanCoord_neg_self (b : ℝ) : riccatiTanCoord b (-b) = -b := by simp [Real.tan_zero]

theorem contDiffAt_riccatiTanCoord {n : WithTop ℕ∞} {b y : ℝ} (hcos : Real.cos (y + b) ≠ 0) :
    ContDiffAt ℝ n (riccatiTanCoord b) y :=
  contDiffAt_id.sub (ContDiffAt.comp (g := Real.tan) (f := fun z : ℝ ↦ z + b) y
    (Real.contDiffAt_tan.mpr hcos) (contDiffAt_id.add contDiffAt_const))

/-- Strict derivative $\frac{d}{dy}(y - \tan(y + b)) = -\tan^2(y + b)$ where $\cos(y + b) \neq 0$.
-/
theorem hasStrictDerivAt_riccatiTanCoord {b y : ℝ} (hcos : Real.cos (y + b) ≠ 0) :
    HasStrictDerivAt (riccatiTanCoord b) (-Real.tan (y + b) ^ 2) y := by
  have hshift : HasDerivAt (fun z : ℝ ↦ z + b) (1 + 0) y :=
    (hasDerivAt_id y).add (hasDerivAt_const y b)
  have htan0 : HasDerivAt (fun z : ℝ ↦ Real.tan (z + b))
      ((1 / Real.cos (y + b) ^ 2) * (1 + 0)) y :=
    HasDerivAt.comp (h₂ := Real.tan) (h := fun z : ℝ ↦ z + b) y (Real.hasDerivAt_tan hcos) hshift
  have hd : HasDerivAt (riccatiTanCoord b) (1 - 1 / Real.cos (y + b) ^ 2) y :=
    (hasDerivAt_id y).sub (by simpa only [add_zero, mul_one] using htan0)
  have hc2 : Real.cos (y + b) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have heq : 1 - 1 / Real.cos (y + b) ^ 2 = -Real.tan (y + b) ^ 2 := by
    field_simp [hc2]; linarith [Real.one_add_tan_sq_mul_cos_sq_eq_one hcos]
  rw [heq] at hd
  exact (contDiffAt_riccatiTanCoord (n := 1) hcos).hasStrictFDerivAt hd.hasFDerivAt one_ne_zero

theorem hasDerivAt_riccatiTanCoord {b y : ℝ} (hcos : Real.cos (y + b) ≠ 0) :
    HasDerivAt (riccatiTanCoord b) (-Real.tan (y + b) ^ 2) y :=
  (hasStrictDerivAt_riccatiTanCoord hcos).hasDerivAt

theorem deriv_riccatiTanCoord {b y : ℝ} (hcos : Real.cos (y + b) ≠ 0) :
    deriv (riccatiTanCoord b) y = -Real.tan (y + b) ^ 2 :=
  (hasDerivAt_riccatiTanCoord hcos).deriv

/-- For every $b \in \mathbb{R}$, `riccatiTanCoord b` solves `\label{Ric}` with
$r = -1, c_1 = 0, c_2 = 1, m = 1, m_1 = 0$ on $\{y \in \mathbb{R} \mid \cos(y + b) \neq 0\}$. -/
theorem isRiccatiCascadeSolutionOn_riccatiTanCoord (b : ℝ) :
    IsRiccatiCascadeSolutionOn (-1) 0 1 1 0 (riccatiTanCoord b)
      {y : ℝ | Real.cos (y + b) ≠ 0} := by
  rw [isRiccatiCascadeSolutionOn_iff]
  refine ⟨fun y hy ↦ (hasDerivAt_riccatiTanCoord hy).differentiableAt.differentiableWithinAt,
    fun y hy ↦ ?_⟩
  rw [deriv_riccatiTanCoord hy, riccatiTanCoord_apply]; ring

private lemma cos_add_pos_of_mem_strip {b y : ℝ}
    (hy : y ∈ Ioo (-b - Real.pi / 2) (-b + Real.pi / 2)) : 0 < Real.cos (y + b) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩

private noncomputable def negRiccatiTanAux (z : Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ℝ :=
  Real.tan (z : ℝ) - (z : ℝ)

private lemma strictMono_negRiccatiTanAux : StrictMono negRiccatiTanAux := by
  have hf : ContinuousOn (fun u : ℝ ↦ Real.tan u - u) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.continuousOn_tan_Ioo.sub continuousOn_id
  have hderiv_pos : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), u ≠ 0 →
      0 < deriv (fun t ↦ Real.tan t - t) u := by
    intro u hmem hu0
    have hc : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
    have hd : HasDerivAt (fun t ↦ Real.tan t - t) (1 / Real.cos u ^ 2 - 1) u :=
      (Real.hasDerivAt_tan hc).sub (hasDerivAt_id u)
    rw [hd.deriv]
    have ht_ne : Real.tan u ≠ 0 := fun ht ↦ hu0 (Real.strictMonoOn_tan.injOn hmem
      ⟨by linarith [Real.pi_div_two_pos], Real.pi_div_two_pos⟩ (ht.trans Real.tan_zero.symm))
    have hc2 : Real.cos u ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have heq : 1 / Real.cos u ^ 2 - 1 = Real.tan u ^ 2 := by
      field_simp [hc2]; linarith [Real.one_add_tan_sq_mul_cos_sq_eq_one hc]
    exact heq ▸ sq_pos_of_ne_zero ht_ne
  have hm_r : StrictMonoOn (fun t ↦ Real.tan t - t) (Ico 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
      (hf.mono fun x hx ↦ ⟨by linarith [Real.pi_div_two_pos, hx.1], hx.2⟩) ?_
    rw [interior_Ico]
    exact fun u hu ↦ hderiv_pos u ⟨by linarith [Real.pi_div_two_pos, hu.1], hu.2⟩ hu.1.ne'
  have hm_l : StrictMonoOn (fun t ↦ Real.tan t - t) (Ioc (-(Real.pi / 2)) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc (-(Real.pi / 2)) 0)
      (hf.mono fun x hx ↦ ⟨hx.1, by linarith [Real.pi_div_two_pos, hx.2]⟩) ?_
    rw [interior_Ioc]
    exact fun u hu ↦ hderiv_pos u ⟨hu.1, by linarith [Real.pi_div_two_pos, hu.2]⟩ hu.2.ne
  intro a b hab
  change Real.tan (a : ℝ) - (a : ℝ) < Real.tan (b : ℝ) - (b : ℝ)
  have hab' : (a : ℝ) < (b : ℝ) := hab
  have hz0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_div_two_pos], Real.pi_div_two_pos⟩
  rcases le_or_gt (b : ℝ) 0 with hb | hb
  · exact hm_l ⟨a.2.1, hab'.le.trans hb⟩ ⟨b.2.1, hb⟩ hab'
  · rcases le_or_gt 0 (a : ℝ) with ha | ha
    · exact hm_r ⟨ha, a.2.2⟩ ⟨hb.le, b.2.2⟩ hab'
    · exact (hm_l ⟨a.2.1, ha.le⟩ ⟨hz0.1, le_rfl⟩ ha).trans
        (hm_r ⟨le_rfl, hz0.2⟩ ⟨hb.le, b.2.2⟩ hb)

private lemma surjective_negRiccatiTanAux : Function.Surjective negRiccatiTanAux := by
  have hlt : -(Real.pi / 2) < Real.pi / 2 := neg_lt_self Real.pi_div_two_pos
  have hf_cont : ContinuousOn (fun u : ℝ ↦ Real.tan u - u) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.continuousOn_tan_Ioo.sub continuousOn_id
  have htop : Tendsto (fun z : Ioo (-(Real.pi / 2)) (Real.pi / 2) ↦ Real.tan (z : ℝ) - (z : ℝ))
      atTop atTop := by
    rw [tendsto_comp_coe_Ioo_atTop (f := fun u : ℝ ↦ Real.tan u - u) hlt]
    exact Real.tendsto_tan_pi_div_two.atTop_add continuous_neg.continuousWithinAt
  have hbot : Tendsto (fun z : Ioo (-(Real.pi / 2)) (Real.pi / 2) ↦ Real.tan (z : ℝ) - (z : ℝ))
      atBot atBot := by
    rw [tendsto_comp_coe_Ioo_atBot (f := fun u : ℝ ↦ Real.tan u - u) hlt]
    exact Real.tendsto_tan_neg_pi_div_two.atBot_add continuous_neg.continuousWithinAt
  exact surjOn_iff_surjective.mp (hf_cont.surjOn_of_tendsto (nonempty_Ioo.mpr hlt) hbot htop)

private noncomputable def negRiccatiTanOrderIso : Ioo (-(Real.pi / 2)) (Real.pi / 2) ≃o ℝ :=
  strictMono_negRiccatiTanAux.orderIsoOfSurjective negRiccatiTanAux surjective_negRiccatiTanAux

/-- Global inverse function $a_b : \mathbb{R} \to \mathbb{R}$ of the principal branch of
$x(y) = y - \tan(y + b)$, mapping $\mathbb{R}$ bijectively onto $(-b - \pi / 2, -b + \pi / 2)$. -/
noncomputable def riccatiTanInv (b x : ℝ) : ℝ :=
  (negRiccatiTanOrderIso.symm (-x - b) : ℝ) - b

/-- `riccatiTanInv b` takes values strictly inside $(-b - \pi / 2, -b + \pi / 2)$ (line 272). -/
theorem riccatiTanInv_mem_Ioo (b x : ℝ) :
    -b - Real.pi / 2 < riccatiTanInv b x ∧ riccatiTanInv b x < -b + Real.pi / 2 := by
  have h := (negRiccatiTanOrderIso.symm (-x - b)).2
  change -b - Real.pi / 2 < (negRiccatiTanOrderIso.symm (-x - b) : ℝ) - b ∧
    (negRiccatiTanOrderIso.symm (-x - b) : ℝ) - b < -b + Real.pi / 2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem riccatiTanCoord_apply_riccatiTanInv (b x : ℝ) :
    riccatiTanCoord b (riccatiTanInv b x) = x := by
  rw [riccatiTanCoord_apply]
  change ((negRiccatiTanOrderIso.symm (-x - b) : ℝ) - b) -
    Real.tan (((negRiccatiTanOrderIso.symm (-x - b) : ℝ) - b) + b) = x
  have h := negRiccatiTanOrderIso.apply_symm_apply (-x - b)
  change Real.tan (negRiccatiTanOrderIso.symm (-x - b) : ℝ) -
      (negRiccatiTanOrderIso.symm (-x - b) : ℝ) = -x - b at h
  rw [show (negRiccatiTanOrderIso.symm (-x - b) : ℝ) - b + b =
      (negRiccatiTanOrderIso.symm (-x - b) : ℝ) by ring]
  linarith

theorem riccatiTanInv_apply_riccatiTanCoord {b y : ℝ}
    (hy : y ∈ Ioo (-b - Real.pi / 2) (-b + Real.pi / 2)) :
    riccatiTanInv b (riccatiTanCoord b y) = y := by
  have hz : y + b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [riccatiTanCoord_apply]
  change (negRiccatiTanOrderIso.symm (-(y - Real.tan (y + b)) - b) : ℝ) - b = y
  have heq : -(y - Real.tan (y + b)) - b = negRiccatiTanOrderIso ⟨y + b, hz⟩ := by
    change -(y - Real.tan (y + b)) - b = Real.tan (y + b) - (y + b); ring
  rw [heq, negRiccatiTanOrderIso.symm_apply_apply]; ring

@[simp] theorem riccatiTanInv_neg_self (b : ℝ) : riccatiTanInv b (-b) = -b := by
  have hmem : -b ∈ Ioo (-b - Real.pi / 2) (-b + Real.pi / 2) :=
    ⟨by linarith [Real.pi_div_two_pos], by linarith [Real.pi_div_two_pos]⟩
  simpa [riccatiTanCoord_neg_self] using riccatiTanInv_apply_riccatiTanCoord hmem

@[simp] theorem riccatiTanInv_eq_neg_self_iff {b x : ℝ} : riccatiTanInv b x = -b ↔ x = -b :=
  ⟨fun h ↦ by
    have hc := congrArg (riccatiTanCoord b) h
    rwa [riccatiTanCoord_apply_riccatiTanInv, riccatiTanCoord_neg_self] at hc,
    fun h ↦ h ▸ riccatiTanInv_neg_self b⟩

theorem continuous_riccatiTanInv (b : ℝ) : Continuous (riccatiTanInv b) :=
  (continuous_subtype_val.comp (negRiccatiTanOrderIso.toHomeomorph.continuous_symm.comp
    (continuous_neg.sub continuous_const))).sub continuous_const

/-- `riccatiTanInv b` is strictly decreasing on $\mathbb{R}$ (Section 3, line 271). -/
theorem strictAnti_riccatiTanInv (b : ℝ) : StrictAnti (riccatiTanInv b) := fun x₁ x₂ hx ↦ by
  change (negRiccatiTanOrderIso.symm (-x₂ - b) : ℝ) - b <
    (negRiccatiTanOrderIso.symm (-x₁ - b) : ℝ) - b
  have hsymm : (negRiccatiTanOrderIso.symm (-x₂ - b) : ℝ) <
      (negRiccatiTanOrderIso.symm (-x₁ - b) : ℝ) :=
    negRiccatiTanOrderIso.symm.strictMono (by linarith)
  linarith

/-- Horizontal asymptote at $+\infty$: $\lim_{x \to +\infty} a_b(x) = -b - \pi / 2$. -/
theorem tendsto_riccatiTanInv_atTop (b : ℝ) :
    Tendsto (riccatiTanInv b) atTop (𝓝 (-b - Real.pi / 2)) := by
  have hbot : Tendsto (fun x : ℝ ↦ negRiccatiTanOrderIso.symm (-x - b)) atTop atBot :=
    negRiccatiTanOrderIso.symm.tendsto_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds)
  have hsub := (((tendsto_Ioo_atBot (f := fun x : ℝ ↦ negRiccatiTanOrderIso.symm (-x - b))).mp
    hbot).mono_right nhdsWithin_le_nhds).sub_const b
  rwa [show -(Real.pi / 2) - b = -b - Real.pi / 2 by ring] at hsub

/-- Horizontal asymptote at $-\infty$: $\lim_{x \to -\infty} a_b(x) = -b + \pi / 2$. -/
theorem tendsto_riccatiTanInv_atBot (b : ℝ) :
    Tendsto (riccatiTanInv b) atBot (𝓝 (-b + Real.pi / 2)) := by
  have htop : Tendsto (fun x : ℝ ↦ negRiccatiTanOrderIso.symm (-x - b)) atBot atTop :=
    negRiccatiTanOrderIso.symm.tendsto_atTop.comp
      (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds)
  have hsub := (((tendsto_Ioo_atTop (f := fun x : ℝ ↦ negRiccatiTanOrderIso.symm (-x - b))).mp
    htop).mono_right nhdsWithin_le_nhds).sub_const b
  rwa [show Real.pi / 2 - b = -b + Real.pi / 2 by ring] at hsub

private lemma tan_riccatiTanInv_add_ne_zero {b x : ℝ} (hx : x ≠ -b) :
    Real.tan (riccatiTanInv b x + b) ≠ 0 := fun ht ↦ by
  have hy_ne : riccatiTanInv b x ≠ -b := riccatiTanInv_eq_neg_self_iff.not.mpr hx
  have hmem := riccatiTanInv_mem_Ioo b x
  have hinj := Real.strictMonoOn_tan.injOn ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    ⟨by linarith [Real.pi_div_two_pos], Real.pi_div_two_pos⟩ (ht.trans Real.tan_zero.symm)
  exact hy_ne (by linarith)

/-- Away from $x = -b$, `riccatiTanInv b` is $C^\infty$ smooth (Section 3, line 271). -/
theorem contDiffAt_riccatiTanInv {n : WithTop ℕ∞} {b x : ℝ} (hx : x ≠ -b) :
    ContDiffAt ℝ n (riccatiTanInv b) x := by
  by_cases hn : n = 0
  · subst hn
    exact contDiffAt_zero.mpr ⟨univ, univ_mem, (continuous_riccatiTanInv b).continuousOn⟩
  · set y := riccatiTanInv b x
    have hcos : Real.cos (y + b) ≠ 0 := (cos_add_pos_of_mem_strip (riccatiTanInv_mem_Ioo b x)).ne'
    have hderiv_ne : -Real.tan (y + b) ^ 2 ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (tan_riccatiTanInv_add_ne_zero hx))
    have hf' := (hasStrictDerivAt_riccatiTanCoord hcos).hasStrictFDerivAt_equiv hderiv_ne
    have hleft : ∀ᶠ z in 𝓝 y, riccatiTanInv b (riccatiTanCoord b z) = z :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (riccatiTanInv_mem_Ioo b x)) fun _ hz ↦
        riccatiTanInv_apply_riccatiTanCoord hz
    have hloc := ((contDiffAt_riccatiTanCoord hcos).to_localInverse hf'.hasFDerivAt
      hn).congr_of_eventuallyEq (hf'.localInverse_unique hleft)
    rwa [riccatiTanCoord_apply_riccatiTanInv] at hloc

/-- For $x \neq -b$, `riccatiTanInv b` has strict derivative $-1 / \tan^2(a_b(x) + b)$. -/
theorem hasStrictDerivAt_riccatiTanInv {b x : ℝ} (hx : x ≠ -b) :
    HasStrictDerivAt (riccatiTanInv b) (-1 / Real.tan (riccatiTanInv b x + b) ^ 2) x := by
  have hcos : Real.cos (riccatiTanInv b x + b) ≠ 0 :=
    (cos_add_pos_of_mem_strip (riccatiTanInv_mem_Ioo b x)).ne'
  have hderiv_ne : -Real.tan (riccatiTanInv b x + b) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (tan_riccatiTanInv_add_ne_zero hx))
  exact (HasStrictDerivAt.of_local_left_inverse (continuous_riccatiTanInv b).continuousAt
    (hasStrictDerivAt_riccatiTanCoord hcos) hderiv_ne
    (Eventually.of_forall (riccatiTanCoord_apply_riccatiTanInv b))).congr_deriv (by ring)

theorem differentiableAt_riccatiTanInv {b x : ℝ} (hx : x ≠ -b) :
    DifferentiableAt ℝ (riccatiTanInv b) x :=
  (hasStrictDerivAt_riccatiTanInv hx).hasDerivAt.differentiableAt

/-- For $x \neq -b$, $a_b'(x) = -1 / (x - a_b(x))^2 = -1 / \tan^2(a_b(x) + b)$. -/
theorem deriv_riccatiTanInv {b x : ℝ} (hx : x ≠ -b) :
    deriv (riccatiTanInv b) x = -1 / (x - riccatiTanInv b x) ^ 2 ∧
      deriv (riccatiTanInv b) x = -1 / Real.tan (riccatiTanInv b x + b) ^ 2 := by
  have hd : deriv (riccatiTanInv b) x = -1 / Real.tan (riccatiTanInv b x + b) ^ 2 :=
    (hasStrictDerivAt_riccatiTanInv hx).hasDerivAt.deriv
  have h := riccatiTanCoord_apply_riccatiTanInv b x; rw [riccatiTanCoord_apply] at h
  have hsub : x - riccatiTanInv b x = -Real.tan (riccatiTanInv b x + b) := by linarith
  exact ⟨by rw [hd, hsub, neg_sq], hd⟩

/-- Smoothness discrepancy at $x = -b$ (line 271): `riccatiTanInv b` is not differentiable at
$x = -b$, where $\frac{dx}{dy}(-b) = -\tan^2(0) = 0$. -/
theorem not_differentiableAt_riccatiTanInv_neg (b : ℝ) :
    ¬ DifferentiableAt ℝ (riccatiTanInv b) (-b) := by
  have hc0 : Real.cos (-b + b) ≠ 0 := by simp [Real.cos_zero]
  have hd0 : HasDerivAt (riccatiTanCoord b) 0 (riccatiTanInv b (-b)) := by
    rw [riccatiTanInv_neg_self]
    simpa [Real.tan_zero] using hasDerivAt_riccatiTanCoord (b := b) (y := -b) hc0
  exact not_differentiableAt_of_local_left_inverse_hasDerivAt_zero hd0
    (Eventually.of_forall (riccatiTanCoord_apply_riccatiTanInv b))

/-- As $x \to +\infty$, $a_b'(x) \to 0$ (Section 3, line 272). -/
theorem tendsto_deriv_riccatiTanInv_atTop (b : ℝ) :
    Tendsto (deriv (riccatiTanInv b)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x ↦ (x - riccatiTanInv b x) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_id.atTop_add (tendsto_riccatiTanInv_atTop b).neg)).congr fun x ↦ by dsimp; ring
  refine (by simpa using hsq.inv_tendsto_atTop.neg :
    Tendsto (fun x ↦ -((x - riccatiTanInv b x) ^ 2)⁻¹) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (-b)] with x hx
  rw [(deriv_riccatiTanInv hx.ne').1, neg_div, one_div]

/-- As $x \to -\infty$, $a_b'(x) \to 0$ (Section 3, line 272). -/
theorem tendsto_deriv_riccatiTanInv_atBot (b : ℝ) :
    Tendsto (deriv (riccatiTanInv b)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x ↦ (x - riccatiTanInv b x) ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      ((tendsto_riccatiTanInv_atBot b).add_atTop tendsto_neg_atBot_atTop)).congr
      fun x ↦ by dsimp; ring
  refine (by simpa using hsq.inv_tendsto_atTop.neg :
    Tendsto (fun x ↦ -((x - riccatiTanInv b x) ^ 2)⁻¹) atBot (𝓝 0)).congr' ?_
  filter_upwards [eventually_lt_atBot (-b)] with x hx
  rw [(deriv_riccatiTanInv hx.ne).1, neg_div, one_div]

private lemma sub_riccatiTanInv_ne_zero {b x : ℝ} (hx : x ≠ -b) :
    x - riccatiTanInv b x ≠ 0 := fun h0 ↦ by
  have heq : x = riccatiTanInv b x := sub_eq_zero.mp h0
  have hc := congrArg (riccatiTanCoord b) heq
  rw [riccatiTanCoord_apply_riccatiTanInv, riccatiTanCoord_apply] at hc
  exact tan_riccatiTanInv_add_ne_zero hx (heq ▸ by linarith)

/-- As $x \to +\infty$, $K^2(x) = 1 / (a_b'(x))^2 \to +\infty$ (Section 3, line 273). -/
theorem tendsto_inv_deriv_sq_riccatiTanInv_atTop (b : ℝ) :
    Tendsto (fun x ↦ 1 / deriv (riccatiTanInv b) x ^ 2) atTop atTop := by
  have hpow4 : Tendsto (fun x ↦ (x - riccatiTanInv b x) ^ 4) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      (tendsto_id.atTop_add (tendsto_riccatiTanInv_atTop b).neg)).congr fun x ↦ by dsimp; ring
  refine hpow4.congr' ?_
  filter_upwards [eventually_gt_atTop (-b)] with x hx
  rw [(deriv_riccatiTanInv hx.ne').1]
  have hne := sub_riccatiTanInv_ne_zero hx.ne'; field_simp [hne]

/-- As $x \to -\infty$, $K^2(x) = 1 / (a_b'(x))^2 \to +\infty$ (Section 3, line 273). -/
theorem tendsto_inv_deriv_sq_riccatiTanInv_atBot (b : ℝ) :
    Tendsto (fun x ↦ 1 / deriv (riccatiTanInv b) x ^ 2) atBot atTop := by
  have hpow4 : Tendsto (fun x ↦ (x - riccatiTanInv b x) ^ 4) atBot atTop :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      ((tendsto_riccatiTanInv_atBot b).add_atTop tendsto_neg_atBot_atTop)).congr
      fun x ↦ by dsimp; ring
  refine hpow4.congr' ?_
  filter_upwards [eventually_lt_atBot (-b)] with x hx
  rw [(deriv_riccatiTanInv hx.ne).1]
  have hne := sub_riccatiTanInv_ne_zero hx.ne; field_simp [hne]

end Example2

/-! ### 4. Third Riccati Example ($r = 1, c_1 = 1, c_2 = 0, m = 1, m_1 = -1$) -/

section Example3

/-- Printed formula $x(y) = (b + e^{2y}) / (b y + (y - 2) e^{2y})$ from Section 3, line 277. -/
noncomputable def riccatiEx3Printed (b y : ℝ) : ℝ :=
  (b + Real.exp (2 * y)) / (b * y + (y - 2) * Real.exp (2 * y))

lemma riccatiEx3Printed_def (b : ℝ) :
    riccatiEx3Printed b =
      fun y ↦ (b + Real.exp (2 * y)) / (b * y + (y - 2) * Real.exp (2 * y)) := by rfl

@[simp] theorem riccatiEx3Printed_apply (b y : ℝ) :
    riccatiEx3Printed b y =
      (b + Real.exp (2 * y)) / (b * y + (y - 2) * Real.exp (2 * y)) := by rfl

/-- Repaired general solution family $x(y) = -(b + e^{2y}) / (b y + (y - 2) e^{2y})$ of
`\label{Ric}` for $r = 1, c_1 = 1, c_2 = 0, m = 1, m_1 = -1$. -/
noncomputable def riccatiEx3 (b y : ℝ) : ℝ :=
  -(b + Real.exp (2 * y)) / (b * y + (y - 2) * Real.exp (2 * y))

lemma riccatiEx3_def (b : ℝ) :
    riccatiEx3 b =
      fun y ↦ -(b + Real.exp (2 * y)) / (b * y + (y - 2) * Real.exp (2 * y)) := by rfl

@[simp] theorem riccatiEx3_apply (b y : ℝ) :
    riccatiEx3 b y = -(b + Real.exp (2 * y)) / (b * y + (y - 2) * Real.exp (2 * y)) := by rfl

/-- Counterexample to the printed sign in Section 3, line 277: at $b = 0$ on $(-\infty, 2)$,
`riccatiEx3Printed 0` does not satisfy `\label{Ric}` with $r = 1, c_1 = 1, c_2 = 0, m = 1,
m_1 = -1$. -/
theorem not_isRiccatiEx3Printed :
    ¬ IsRiccatiCascadeSolutionOn 1 1 0 1 (-1) (riccatiEx3Printed 0) (Iio 2) := by
  rw [isRiccatiCascadeSolutionOn_iff]
  rintro ⟨_, hsol⟩
  have h0 : (0 : ℝ) ∈ Iio (2 : ℝ) := by norm_num
  have heq_fn : riccatiEx3Printed 0 =ᶠ[𝓝 0] fun y : ℝ ↦ 1 / (y - 2) := by
    filter_upwards [isOpen_Iio.mem_nhds h0] with y hy
    rw [riccatiEx3Printed_apply]
    have hexp : Real.exp (2 * y) ≠ 0 := (Real.exp_pos (2 * y)).ne'
    have hy2 : y - 2 ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp hy).ne
    field_simp [hexp, hy2]; ring
  have hd : HasDerivAt (fun y : ℝ ↦ 1 / (y - 2)) (-1 / 4) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div ((hasDerivAt_id 0).sub_const 2)
      (by norm_num)).congr_deriv (by norm_num)
  have hode := hsol 0 h0
  rw [(hd.congr_of_eventuallyEq heq_fn).deriv,
    show riccatiEx3Printed 0 0 = -1 / 2 by simp [riccatiEx3Printed_apply]; norm_num] at hode
  norm_num at hode

private lemma hasDerivAt_riccatiEx3 {b y : ℝ}
    (hden : b * y + (y - 2) * Real.exp (2 * y) ≠ 0) :
    HasDerivAt (riccatiEx3 b)
      ((1 * riccatiEx3 b y + (-1) - (1 * riccatiEx3 b y + 0) * y) ^ 2 / 1) y := by
  have hexp := hasDerivAt_exp_two_mul y
  have hnum : HasDerivAt (fun z : ℝ ↦ -(b + Real.exp (2 * z))) (-(Real.exp (2 * y) * 2)) y :=
    (hexp.const_add b).neg
  have hden_d : HasDerivAt (fun z : ℝ ↦ b * z + (z - 2) * Real.exp (2 * z))
      (b * 1 + (1 * Real.exp (2 * y) + (y - 2) * (Real.exp (2 * y) * 2))) y :=
    ((hasDerivAt_id y).const_mul b).add (((hasDerivAt_id y).sub_const 2).mul hexp)
  rw [riccatiEx3_apply, riccatiEx3_def]
  refine (hnum.div hden_d hden).congr_deriv ?_
  set E := Real.exp (2 * y); set D := b * y + (y - 2) * E
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hlin : 1 * (-(b + E) / D) + -1 - (1 * (-(b + E) / D) + 0) * y =
      (-(b + E) - D - -(b + E) * y) / D := by
    rw [eq_div_iff hden]; linear_combination (1 - y) * (div_mul_cancel₀ (-(b + E)) hden)
  rw [div_one, hlin, div_pow, div_eq_div_iff hD2 hD2]; ring

/-- Sharp repair for Section 3, line 277: for every $b \in \mathbb{R}$, `riccatiEx3 b` solves
`\label{Ric}` with $r = 1, c_1 = 1, c_2 = 0, m = 1, m_1 = -1$ where its denominator is nonzero. -/
theorem isRiccatiCascadeSolutionOn_riccatiEx3 (b : ℝ) :
    IsRiccatiCascadeSolutionOn 1 1 0 1 (-1) (riccatiEx3 b)
      {y : ℝ | b * y + (y - 2) * Real.exp (2 * y) ≠ 0} := by
  rw [isRiccatiCascadeSolutionOn_iff]
  exact ⟨fun _ hy ↦ (hasDerivAt_riccatiEx3 hy).differentiableAt.differentiableWithinAt,
    fun _ hy ↦ (hasDerivAt_riccatiEx3 hy).deriv⟩

end Example3

/-! ### 5. Fourth Riccati Example ($r = 1, c_1 = 1, c_2 = -1, m = 1, m_1 = -1$) -/

section Example4

/-- Auxiliary exponential factor $S_1(y) = \exp(y (2 y^2 + 6 \sqrt{3} + 3 y - 12) / 6)$
(line 283). -/
noncomputable def riccatiEx4S1 (y : ℝ) : ℝ :=
  Real.exp (y * (2 * y ^ 2 + 6 * Real.sqrt 3 + 3 * y - 12) / 6)

lemma riccatiEx4S1_def :
    riccatiEx4S1 = fun y ↦ Real.exp (y * (2 * y ^ 2 + 6 * Real.sqrt 3 + 3 * y - 12) / 6) := by rfl

@[simp] theorem riccatiEx4S1_apply (y : ℝ) :
    riccatiEx4S1 y = Real.exp (y * (2 * y ^ 2 + 6 * Real.sqrt 3 + 3 * y - 12) / 6) := by rfl

/-- Auxiliary exponential factor $S_2(y) = \exp(y (-2 y^2 + 6 \sqrt{3} - 3 y + 12) / 6)$
(line 283). -/
noncomputable def riccatiEx4S2 (y : ℝ) : ℝ :=
  Real.exp (y * (-2 * y ^ 2 + 6 * Real.sqrt 3 - 3 * y + 12) / 6)

lemma riccatiEx4S2_def :
    riccatiEx4S2 =
      fun y ↦ Real.exp (y * (-2 * y ^ 2 + 6 * Real.sqrt 3 - 3 * y + 12) / 6) := by rfl

@[simp] theorem riccatiEx4S2_apply (y : ℝ) :
    riccatiEx4S2 y = Real.exp (y * (-2 * y ^ 2 + 6 * Real.sqrt 3 - 3 * y + 12) / 6) := by rfl

/-- Printed expression from Section 3, line 281. -/
noncomputable def riccatiEx4Printed (b y : ℝ) : ℝ :=
  -((Real.sqrt 3 - 3 * y - 6) * riccatiEx4S1 y + b * (Real.sqrt 3 + 3 * y + 6) * riccatiEx4S2 y) /
    ((Real.sqrt 3 - 3 * y + 3) * riccatiEx4S1 y + b * (Real.sqrt 3 + 3 * y - 3) * riccatiEx4S2 y)

lemma riccatiEx4Printed_def (b : ℝ) :
    riccatiEx4Printed b = fun y ↦
      -((Real.sqrt 3 - 3 * y - 6) * riccatiEx4S1 y +
          b * (Real.sqrt 3 + 3 * y + 6) * riccatiEx4S2 y) /
        ((Real.sqrt 3 - 3 * y + 3) * riccatiEx4S1 y +
          b * (Real.sqrt 3 + 3 * y - 3) * riccatiEx4S2 y) := by rfl

@[simp] theorem riccatiEx4Printed_apply (b y : ℝ) :
    riccatiEx4Printed b y =
      -((Real.sqrt 3 - 3 * y - 6) * riccatiEx4S1 y +
          b * (Real.sqrt 3 + 3 * y + 6) * riccatiEx4S2 y) /
        ((Real.sqrt 3 - 3 * y + 3) * riccatiEx4S1 y +
          b * (Real.sqrt 3 + 3 * y - 3) * riccatiEx4S2 y) := by rfl

/-- Repaired general rational solution family $x(y) = 1 + 3 / ((1 - y)^3 + b)$ of `\label{Ric}`
for $r = 1, c_1 = 1, c_2 = -1, m = 1, m_1 = -1$. -/
noncomputable def riccatiEx4 (b y : ℝ) : ℝ := 1 + 3 / ((1 - y) ^ 3 + b)

lemma riccatiEx4_def (b : ℝ) : riccatiEx4 b = fun y ↦ 1 + 3 / ((1 - y) ^ 3 + b) := by rfl

@[simp] theorem riccatiEx4_apply (b y : ℝ) : riccatiEx4 b y = 1 + 3 / ((1 - y) ^ 3 + b) := by rfl

/-- Counterexample to Section 3, lines 281–283: at $b = 0$ on $(0, 3/2)$ (where the denominator is
strictly positive), `riccatiEx4Printed 0` does not solve `\label{Ric}` (at $y = 1$, the RHS is $0$
while the derivative of `riccatiEx4Printed 0` is $9$). -/
theorem not_isRiccatiEx4Printed :
    ¬ IsRiccatiCascadeSolutionOn 1 1 (-1) 1 (-1) (riccatiEx4Printed 0) (Ioo 0 (3 / 2)) := by
  rw [isRiccatiCascadeSolutionOn_iff]
  rintro ⟨_, hsol⟩
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) (3 / 2) := by constructor <;> norm_num
  have hs3 : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have heq_fn : riccatiEx4Printed 0 =ᶠ[𝓝 1]
      fun y : ℝ ↦ -(Real.sqrt 3 - 3 * y - 6) / (Real.sqrt 3 - 3 * y + 3) := by
    filter_upwards [isOpen_Ioo.mem_nhds h1] with y hy
    rw [riccatiEx4Printed_apply]
    have hS1 : riccatiEx4S1 y ≠ 0 := (Real.exp_pos _).ne'
    have hlin : Real.sqrt 3 - 3 * y + 3 ≠ 0 :=
      (by linarith [hy.2, hs3] : 0 < Real.sqrt 3 - 3 * y + 3).ne'
    simp only [zero_mul, add_zero]; field_simp [hS1, hlin]
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3y : HasDerivAt (fun y : ℝ ↦ 3 * y) (3 * 1) 1 := (hasDerivAt_id (1 : ℝ)).const_mul 3
  have hnum_d : HasDerivAt (fun y : ℝ ↦ -(Real.sqrt 3 - 3 * y - 6)) 3 1 :=
    ((((hasDerivAt_const (1 : ℝ) (Real.sqrt 3)).sub h3y).sub
      (hasDerivAt_const (1 : ℝ) 6)).neg).congr_deriv (by norm_num)
  have hden_d : HasDerivAt (fun y : ℝ ↦ Real.sqrt 3 - 3 * y + 3) (-3) 1 :=
    (((hasDerivAt_const (1 : ℝ) (Real.sqrt 3)).sub h3y).add
      (hasDerivAt_const (1 : ℝ) 3)).congr_deriv (by norm_num)
  have hquot_d : HasDerivAt
      (fun y : ℝ ↦ -(Real.sqrt 3 - 3 * y - 6) / (Real.sqrt 3 - 3 * y + 3)) 9 1 :=
    (hnum_d.div hden_d (by simp [hs3_ne])).congr_deriv (by
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hs3_ne]; linarith [hs3_sq])
  have hode := hsol 1 h1
  rw [(hquot_d.congr_of_eventuallyEq heq_fn).deriv] at hode
  ring_nf at hode; norm_num at hode

private lemma hasDerivAt_riccatiEx4 {b y : ℝ} (hden : (1 - y) ^ 3 + b ≠ 0) :
    HasDerivAt (riccatiEx4 b)
      ((1 * riccatiEx4 b y + (-1) - (1 * riccatiEx4 b y + (-1)) * y) ^ 2 / 1) y := by
  have hpow : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 3 + b) (↑3 * (1 - y) ^ (3 - 1) * (0 - 1)) y :=
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).pow 3).add_const b
  have hdiv : HasDerivAt (fun z : ℝ ↦ (3 : ℝ) / ((1 - z) ^ 3 + b)) _ y :=
    (hasDerivAt_const y (3 : ℝ)).div hpow hden
  rw [riccatiEx4_apply, riccatiEx4_def]
  refine (hdiv.const_add (1 : ℝ)).congr_deriv ?_
  apply mul_right_cancel₀ (pow_ne_zero 2 hden)
  field_simp [hden]; ring

/-- Sharp repair for Section 3, lines 280–284: for every $b \in \mathbb{R}$, `riccatiEx4 b` solves
`\label{Ric}` with $r = 1, c_1 = 1, c_2 = -1, m = 1, m_1 = -1$ where $(1 - y)^3 + b \neq 0$. -/
theorem isRiccatiCascadeSolutionOn_riccatiEx4 (b : ℝ) :
    IsRiccatiCascadeSolutionOn 1 1 (-1) 1 (-1) (riccatiEx4 b)
      {y : ℝ | (1 - y) ^ 3 + b ≠ 0} := by
  rw [isRiccatiCascadeSolutionOn_iff]
  exact ⟨fun _ hy ↦ (hasDerivAt_riccatiEx4 hy).differentiableAt.differentiableWithinAt,
    fun _ hy ↦ (hasDerivAt_riccatiEx4 hy).deriv⟩

/-- Singular equilibrium solution $x(y) = 1$ of `\label{Ric}` for
$r = 1, c_1 = 1, c_2 = -1, m = 1, m_1 = -1$ on all of $\mathbb{R}$. -/
theorem isRiccatiCascadeSolutionOn_riccatiEx4_const :
    IsRiccatiCascadeSolutionOn 1 1 (-1) 1 (-1) (fun _ ↦ 1) univ := by
  rw [isRiccatiCascadeSolutionOn_iff]
  exact ⟨differentiableOn_const 1, fun _ _ ↦ by simp⟩

end Example4

end Papers.arxiv_2410_13197

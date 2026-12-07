/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan,
   Duong Thi Viet An, "Approximate optimality conditions and sensitivity analysis in nearly
   convex optimization", arXiv:2410.04710v1, https://arxiv.org/abs/2410.04710. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04710.Calculus

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Worked Examples in Nearly Convex Optimization (`arXiv:2410.04710v1`)

This module formalizes the six illustrative examples from Tuyen, Jiao, Quan, and An
(`arXiv:2410.04710v1`):

* **Example 2.1** (`ex21Phi`, lines 150–172): near convexity of $\varphi(x) = -\sqrt{x}$ on
  $[0, 1)$ with $\varphi(1) = 1$, emptiness of $\partial \varphi(0)$, and the exact
  $\varepsilon$-subdifferential $\partial_\varepsilon \varphi(0) = (-\infty, -1/(4\varepsilon)]$
  for $0 < \varepsilon \le 1/2$ and $(-\infty, \varepsilon - 1]$ for $\varepsilon > 1/2$.
* **Example 2.2** (`ex22Phi₂`, lines 359–391): sum of $\varphi_1$ and $\varphi_2(x) = -\sqrt{x}$
  on $[0, 1]$, with $\partial_\varepsilon(\varphi_1 + \varphi_2)(0) = (-\infty, -1/\varepsilon]$
  for $0 < \varepsilon \le 1$ and $(-\infty, \varepsilon - 2]$ for $\varepsilon > 1$.
* **Example 2.3** (`ex23Phi₁`, `ex23Phi₂`, lines 406–425): failure of the exact subdifferential
  sum rule at $\bar x = 0$ when $\mathrm{ri}(\mathrm{dom}\,\varphi_1) \cap
  \mathrm{ri}(\mathrm{dom}\,\varphi_2) = \emptyset$.
* **Example 3.1** (`ex31Phi`, `ex31S`, lines 538–548): approximate optimality condition
  $0 \in \partial_{\varepsilon_1} \varphi(0) + N_{\varepsilon_2}(0; S)$ for
  $\varphi(x) = |x|$ on $[-1, 1)$ with $\varphi(1) = 2$ and $S = [0, \infty)$.
* **Example 4.1** (`ex41F`, lines 704–731): unconstrained parametric value function
  $m(x) = \inf_y f(x, y)$ for $f(x, y) = x^2 + y^2$ on $[-1, 1]^2 \setminus \{(1/2, 1)\}$
  and its $\varepsilon$-subdifferential at $\bar x = 0$.
* **Example 4.2** (`ex42F`, `ex42G`, lines 820–880): constrained parametric value function
  $m(x) = \inf_{y \in G(x)} f(x, y)$ for $f(x, y) = \tfrac{1}{2}|x| + \tfrac{3}{2}|y|$ on
  $[-1, 1]^2 \setminus \{(1/2, 1)\}$ and $G(x) = \{y \mid |x| \le y\}$.

## Source correspondence

Read against `main.tex` (`arXiv:2410.04710v1`):

* Example 2.1 (lines 150–172): `ex21Phi`, `isNearlyConvexFn_ex21Phi`,
  `subdifferential_ex21Phi_zero`, `epsSubdifferential_ex21Phi_zero_small`,
  `epsSubdifferential_ex21Phi_zero_large`.
* Example 2.2 (lines 359–391): `ex22Phi₂`, `isNearlyConvexFn_ex22Phi₂`,
  `epsSubdifferential_ex22_sum_small`, `epsSubdifferential_ex22_sum_large`.
* Example 2.3 (lines 406–425): `ex23Phi₁`, `ex23Phi₂`, `isNearlyConvexFn_ex23Phi₁`,
  `isNearlyConvexFn_ex23Phi₂`, `subdifferential_ex23_sum_zero`,
  `subdifferential_ex23Phi₁_zero`, `subdifferential_ex23_sum_rule_fails`.
* Example 3.1 (lines 538–548): `ex31Phi`, `ex31S`, `isNearlyConvexFn_ex31Phi`,
  `epsSubdifferential_ex31Phi_zero`, `subdifferential_ex31Phi_zero`,
  `epsNormalSet_ex31S_zero`, `zero_mem_epsSubdifferential_add_epsNormalSet_ex31`.
* Example 4.1 (lines 704–731): `ex41F`, `isNearlyConvexFn_ex41F`, `iInf_ex41F_eq`,
  `epsSubdifferential_ex41Value_zero_small`, `epsSubdifferential_ex41Value_zero_large`,
  `epsSubdifferential_ex41F_slice_zero_small`.
* Example 4.2 (lines 820–880): `ex42G`, `ex42F`, `isNearlyConvexFn_ex42F`,
  `isNearlyConvexSetMap_ex42G`, `iInf_ex42F_eq`, `epsNormalSet_ex42G_zero`,
  `epsSubdifferential_ex42Value_zero`, `subdifferential_ex42Value_zero`,
  `theorem42_rhs_ex42_zero`, `theorem42_rhs_ex42_zero_exact`.

## Formalization notes

Several example formulas in `arXiv:2410.04710v1` omit domain-boundary saturation or $\varepsilon$
shifts when $\varepsilon > 0$:
1. In Example 2.1, $\partial_\varepsilon \varphi(0) = (-\infty, -1/(4\varepsilon)]$ holds for
   $0 < \varepsilon \le 1/2$, while for $\varepsilon > 1/2$ the boundary $x \to 1^-$ binds and
   $\partial_\varepsilon \varphi(0) = (-\infty, \varepsilon - 1]$.
2. In Example 2.2, $\partial_\varepsilon (\varphi_1 + \varphi_2)(0) = (-\infty, -1/\varepsilon]$
   holds for $0 < \varepsilon \le 1$, while for $\varepsilon > 1$ it equals
   $(-\infty, \varepsilon - 2]$.
3. In Example 3.1, $\partial_{\varepsilon_1} \varphi(0) = [-(1 + \varepsilon_1), 1 + \varepsilon_1]$
   for $\varepsilon_1 \ge 0$, specializing to $[-1, 1]$ at $\varepsilon_1 = 0$.
4. In Example 4.1, $\partial_\varepsilon m(0) = [-2\sqrt{\varepsilon}, 2\sqrt{\varepsilon}]$ holds
   for $0 \le \varepsilon \le 1$, while for $\varepsilon > 1$ the domain boundary $x = \pm 1$
   binds and $\partial_\varepsilon m(0) = [-\varepsilon - 1, \varepsilon + 1]$.
5. In Example 4.2, $m(x) = 2|x|$ on $[-1, 1]$ and $+\infty$ outside $[-1, 1]$, so
   $\partial_\varepsilon m(0) = [-(2 + \varepsilon), 2 + \varepsilon]$ for $\varepsilon \ge 0$
   (specializing to $[-2, 2]$ at $\varepsilon = 0$), and
   $\partial_{\gamma_1} f(0, 0)$ contains $[-\tfrac{1}{2}, \tfrac{1}{2}] \times
   [-\tfrac{3}{2}, \tfrac{3}{2}]$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

private lemma ite_of_true {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_false {α : Sort*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma convexOn_neg_sqrt : ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ -Real.sqrt x) :=
  Real.strictConcaveOn_sqrt.concaveOn.neg

private lemma convex_epigraph_neg_sqrt_Icc {a b : ℝ} (ha : 0 ≤ a) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ -Real.sqrt p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ c d hc hd hcd
  refine ⟨convex_Icc a b hx₁ hx₂ hc hd hcd, ?_⟩
  have hx₁' : x₁ ∈ Ici (0 : ℝ) := le_trans ha hx₁.1
  have hx₂' : x₂ ∈ Ici (0 : ℝ) := le_trans ha hx₂.1
  have hconv := convexOn_neg_sqrt.2 hx₁' hx₂' hc hd hcd
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv hr₁ hr₂ ⊢
  nlinarith

private lemma convex_epigraph_neg_sqrt_Ico {a b : ℝ} (ha : 0 ≤ a) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Ico a b ∧ -Real.sqrt p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ c d hc hd hcd
  refine ⟨convex_Ico a b hx₁ hx₂ hc hd hcd, ?_⟩
  have hx₁' : x₁ ∈ Ici (0 : ℝ) := le_trans ha hx₁.1
  have hx₂' : x₂ ∈ Ici (0 : ℝ) := le_trans ha hx₂.1
  have hconv := convexOn_neg_sqrt.2 hx₁' hx₂' hc hd hcd
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv hr₁ hr₂ ⊢
  nlinarith

private lemma le_sub_of_forall_Ico_sqrt_bound {c ε ξ : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → ξ * t ^ 2 + c * t ≤ ε) :
    ξ ≤ ε - c := by
  by_contra hlt
  push Not at hlt
  have hnum : 0 < ξ - (ε - c) := by linarith
  set δ := min (1 / 2 : ℝ) ((ξ - (ε - c)) / (2 * |ξ| + |c| + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ (ξ - (ε - c)) / (2 * |ξ| + |c| + 1) := min_le_right _ _
  have ht0 : 0 < 1 - δ := by linarith
  have ht1 : 1 - δ < 1 := by linarith
  have hbound := h (1 - δ) ht0 ht1
  have hstep : δ * (2 * |ξ| + |c| + 1) ≤ ξ - (ε - c) := (le_div_iff₀ (by positivity)).1 hδ2
  have habs_pos : ξ ≤ |ξ| := le_abs_self ξ
  have habs_neg : -ξ ≤ |ξ| := neg_le_abs ξ
  have habs_c : c ≤ |c| := le_abs_self c
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
  have h1 : ξ * (1 - δ) ^ 2 + c * (1 - δ) - ε =
      (ξ - (ε - c)) - δ * (ξ + c) - (δ - δ ^ 2) * ξ := by ring
  have h2 : δ * (ξ + c) ≤ δ * (|ξ| + |c|) := by nlinarith
  have h3 : (δ - δ ^ 2) * ξ ≤ δ * |ξ| := by
    by_cases hξ0 : 0 ≤ ξ <;> nlinarith
  linarith

/-! ### Example 2.1 -/

section Example21

/-- Example 2.1 objective function $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ given by
$\varphi(x) = -\sqrt{x}$ for $x \in [0, 1)$, $\varphi(1) = 1$, and $+\infty$ otherwise. -/
def ex21Phi (x : ℝ) : EReal :=
  if x ∈ Ico (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal)
  else if x = 1 then (1 : EReal)
  else ⊤

/-- Unapplied definitional equation for `ex21Phi`. -/
theorem ex21Phi_def :
    ex21Phi = fun x : ℝ ↦
      if x ∈ Ico (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal)
      else if x = 1 then (1 : EReal)
      else ⊤ := by
  ext x
  dsimp [ex21Phi]

/-- Pointwise evaluation of `ex21Phi`. -/
@[simp]
theorem ex21Phi_apply (x : ℝ) :
    ex21Phi x =
      if x ∈ Ico (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal)
      else if x = 1 then (1 : EReal)
      else ⊤ := by
  dsimp [ex21Phi]

/-- Example 2.1: $\varphi$ is nearly convex. -/
theorem isNearlyConvexFn_ex21Phi : IsNearlyConvexFn ex21Phi := by
  rw [isNearlyConvexFn_iff, isNearlyConvex_iff]
  refine ⟨{p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ -Real.sqrt p.1 ≤ p.2},
    convex_epigraph_neg_sqrt_Ico le_rfl, ?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨hx, hr⟩
    rw [mem_epigraph_iff, ex21Phi_apply, ite_of_true hx, EReal.coe_le_coe_iff]
    exact hr
  · rintro ⟨x, r⟩ hr
    rw [mem_epigraph_iff, ex21Phi_apply] at hr
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · rw [ite_of_true hx, EReal.coe_le_coe_iff] at hr
      exact subset_closure ⟨hx, hr⟩
    · rw [ite_of_false hx] at hr
      by_cases hx1 : x = 1
      · subst hx1
        rw [ite_of_true rfl] at hr
        have hr1 : (1 : ℝ) ≤ r := EReal.coe_le_coe_iff.1 hr
        rw [Metric.mem_closure_iff]
        intro δ hδ
        set t := min (1 / 2 : ℝ) (δ / 2)
        have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
        have ht_half : t ≤ 1 / 2 := min_le_left _ _
        have ht_delta : t ≤ δ / 2 := min_le_right _ _
        refine ⟨(1 - t, r), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
        · have hsqrt : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
          linarith
        · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_sub_cancel, abs_of_pos ht0, sub_self, abs_zero]
          exact max_lt (by linarith) hδ
      · rw [ite_of_false hx1] at hr
        exact (not_le_of_gt (EReal.coe_lt_top r) hr).elim

/-- Example 2.1: the exact subdifferential $\partial \varphi(0)$ is empty. -/
theorem subdifferential_ex21Phi_zero :
    TauCeti.subdifferential (innerₗ ℝ) ex21Phi 0 = ∅ := by
  rw [← epsSubdifferential_zero_eq_subdifferential]
  ext ξ
  simp only [mem_epsSubdifferential_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ h
  set u := min (1 / 2 : ℝ) (1 / (|ξ| + 1))
  have hu0 : 0 < u := lt_min (by norm_num) (by positivity)
  have hu1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu_bound : u ≤ 1 / (|ξ| + 1) := min_le_right _ _
  have hx_mem : u ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg u, by nlinarith⟩
  have hx := h (u ^ 2)
  have h0 : ex21Phi 0 = (0 : EReal) := by
    rw [ex21Phi_apply, ite_of_true ⟨le_rfl, zero_lt_one⟩]
    simp
  rw [h0, zero_add, ex21Phi_apply, ite_of_true hx_mem, EReal.coe_le_coe_iff,
    sub_zero, sub_zero, RCLike.inner_apply, conj_trivial, mul_comm, Real.sqrt_sq hu0.le] at hx
  have habs_u : |ξ| * u < 1 := by
    have h1 : |ξ| * u ≤ |ξ| * (1 / (|ξ| + 1)) :=
      mul_le_mul_of_nonneg_left hu_bound (abs_nonneg ξ)
    have h2 : |ξ| * (1 / (|ξ| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  have hneg_le : -(|ξ| * u) ≤ ξ * u := by
    have : -|ξ| ≤ ξ := neg_abs_le ξ
    nlinarith
  have hmul : -u < ξ * u := by nlinarith
  have husq : u ^ 2 ≤ u := by nlinarith
  by_cases hξ : 0 ≤ ξ
  · have : 0 ≤ ξ * u ^ 2 := by positivity
    linarith
  · push Not at hξ
    have : ξ * u ≤ ξ * u ^ 2 := mul_le_mul_of_nonpos_left husq hξ.le
    linarith

/-- Example 2.1 (sharp small-$\varepsilon$ regime): for $0 < \varepsilon \le 1/2$,
$\partial_\varepsilon \varphi(0) = (-\infty, -1/(4\varepsilon)]$. -/
theorem epsSubdifferential_ex21Phi_zero_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    epsSubdifferential ex21Phi ε 0 = Iic (-(1 / (4 * ε))) := by
  have h0 : ex21Phi 0 = (0 : EReal) := by
    rw [ex21Phi_apply, ite_of_true ⟨le_rfl, zero_lt_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Iic]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    by_cases hε_half : ε < 1 / 2
    · set x := 4 * ε ^ 2
      have hx_mem : x ∈ Ico (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
      have hx := h x
      rw [ex21Phi_apply, ite_of_true hx_mem, EReal.coe_le_coe_iff] at hx
      have hsqrt : Real.sqrt x = 2 * ε := by
        have : x = (2 * ε) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      rw [hsqrt, mul_comm x ξ] at hx
      rw [le_neg, div_le_iff₀ (by positivity)]
      nlinarith
    · have hε_eq : ε = 1 / 2 := le_antisymm hε1 (not_lt.1 hε_half)
      subst hε_eq
      norm_num
      refine (le_sub_of_forall_Ico_sqrt_bound (c := 1) (ε := 1 / 2) fun t ht0 ht1 ↦ ?_).trans_eq
        (by norm_num)
      have hx_mem : t ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith⟩
      have hx := h (t ^ 2)
      rw [ex21Phi_apply, ite_of_true hx_mem, Real.sqrt_sq ht0.le,
        EReal.coe_le_coe_iff, mul_comm (t ^ 2) ξ] at hx
      linarith
  · intro hξ x
    rw [ex21Phi_apply]
    split_ifs with hx hx1
    · rw [EReal.coe_le_coe_iff, mul_comm x ξ]
      set t := Real.sqrt x
      have ht0 : 0 ≤ t := Real.sqrt_nonneg x
      have htsq : t ^ 2 = x := Real.sq_sqrt hx.1
      rw [← htsq]
      have hmul : ξ * t ^ 2 ≤ -(1 / (4 * ε)) * t ^ 2 :=
        mul_le_mul_of_nonneg_right hξ (sq_nonneg t)
      have hsq : 0 ≤ (t - 2 * ε) ^ 2 / (4 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : -(1 / (4 * ε)) * t ^ 2 - ε = -t - (t - 2 * ε) ^ 2 / (4 * ε) := by
        field_simp
        ring
      linarith
    · subst hx1
      have hpos : (0 : ℝ) < 1 / (4 * ε) := by positivity
      have hreal : (1 : ℝ) * ξ - ε ≤ 1 := by linarith
      exact EReal.coe_le_coe_iff.2 hreal
    · exact le_top

/-- Example 2.1 (large-$\varepsilon$ boundary regime): for $\varepsilon > 1/2$,
$\partial_\varepsilon \varphi(0) = (-\infty, \varepsilon - 1]$. -/
theorem epsSubdifferential_ex21Phi_zero_large {ε : ℝ} (hε : 1 / 2 < ε) :
    epsSubdifferential ex21Phi ε 0 = Iic (ε - 1) := by
  have h0 : ex21Phi 0 = (0 : EReal) := by
    rw [ex21Phi_apply, ite_of_true ⟨le_rfl, zero_lt_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Iic]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    refine le_sub_of_forall_Ico_sqrt_bound (c := 1) (ε := ε) fun t ht0 ht1 ↦ ?_
    have hx_mem : t ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith⟩
    have hx := h (t ^ 2)
    rw [ex21Phi_apply, ite_of_true hx_mem, Real.sqrt_sq ht0.le,
      EReal.coe_le_coe_iff, mul_comm (t ^ 2) ξ] at hx
    linarith
  · intro hξ x
    rw [ex21Phi_apply]
    split_ifs with hx hx1
    · rw [EReal.coe_le_coe_iff, mul_comm x ξ]
      set t := Real.sqrt x
      have ht0 : 0 ≤ t := Real.sqrt_nonneg x
      have htsq : t ^ 2 = x := Real.sq_sqrt hx.1
      have ht1 : t < 1 := by
        by_contra hge
        push Not at hge
        have : 1 ≤ t ^ 2 := by nlinarith
        linarith [hx.2]
      rw [← htsq]
      have hmul : ξ * t ^ 2 ≤ (ε - 1) * t ^ 2 := mul_le_mul_of_nonneg_right hξ (sq_nonneg t)
      have hfactor : (ε - 1) * t ^ 2 + t - ε = (t - 1) * (ε * (1 + t) - t) := by ring
      have hpos : 0 < ε * (1 + t) - t := by nlinarith
      have hneg : (t - 1) * (ε * (1 + t) - t) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
      linarith
    · subst hx1
      have hreal : (1 : ℝ) * ξ - ε ≤ 1 := by linarith
      exact EReal.coe_le_coe_iff.2 hreal
    · exact le_top

end Example21

/-! ### Example 2.2 -/

section Example22

/-- Example 2.2 second function $\varphi_2 : \mathbb{R} \to \overline{\mathbb{R}}$ given by
$\varphi_2(x) = -\sqrt{x}$ for $x \in [0, 1]$ and $+\infty$ otherwise. -/
def ex22Phi₂ (x : ℝ) : EReal :=
  if x ∈ Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤

/-- Unapplied definitional equation for `ex22Phi₂`. -/
theorem ex22Phi₂_def :
    ex22Phi₂ = fun x : ℝ ↦ if x ∈ Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := by
  ext x
  dsimp [ex22Phi₂]

/-- Pointwise evaluation of `ex22Phi₂`. -/
@[simp]
theorem ex22Phi₂_apply (x : ℝ) :
    ex22Phi₂ x = if x ∈ Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := by
  dsimp [ex22Phi₂]

/-- Example 2.2: $\varphi_2$ is nearly convex. -/
theorem isNearlyConvexFn_ex22Phi₂ : IsNearlyConvexFn ex22Phi₂ := by
  refine isNearlyConvexFn_of_convex_epigraph ?_
  have hepi : epigraph ex22Phi₂ = {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ -Real.sqrt p.1 ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [mem_epigraph_iff, ex22Phi₂_apply, mem_ofPred_eq]
    split_ifs with hx
    · rw [EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    · exact ⟨fun h ↦ (not_le_of_gt (EReal.coe_lt_top r) h).elim, fun h ↦ (hx h.1).elim⟩
  rw [hepi]
  exact convex_epigraph_neg_sqrt_Icc le_rfl

/-- Pointwise evaluation of $\varphi_1 + \varphi_2$ in Example 2.2. -/
theorem ex21Phi_add_ex22Phi₂_apply (x : ℝ) :
    (ex21Phi + ex22Phi₂) x =
      if x ∈ Ico (0 : ℝ) 1 then ((-2 * Real.sqrt x : ℝ) : EReal)
      else if x = 1 then (0 : EReal)
      else ⊤ := by
  simp only [Pi.add_apply, ex21Phi_apply, ex22Phi₂_apply]
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · have hx_cc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    rw [ite_of_true hx, ite_of_true hx_cc, ite_of_true hx, ← EReal.coe_add]
    congr 1
    ring
  · rw [ite_of_false hx, ite_of_false hx]
    by_cases hx1 : x = 1
    · subst hx1
      rw [ite_of_true rfl, ite_of_true ⟨zero_le_one, le_rfl⟩, ite_of_true rfl, Real.sqrt_one]
      change ((1 : ℝ) : EReal) + ((-1 : ℝ) : EReal) = ((0 : ℝ) : EReal)
      rw [← EReal.coe_add]
      norm_num
    · rw [ite_of_false hx1, ite_of_false hx1]
      by_cases hx_cc : x ∈ Icc (0 : ℝ) 1
      · exfalso
        exact hx ⟨hx_cc.1, lt_of_le_of_ne hx_cc.2 hx1⟩
      · rw [ite_of_false hx_cc, EReal.top_add_top]

/-- Example 2.2 (sharp small-$\varepsilon$ regime): for $0 < \varepsilon \le 1$,
$\partial_\varepsilon(\varphi_1 + \varphi_2)(0) = (-\infty, -1/\varepsilon]$. -/
theorem epsSubdifferential_ex22_sum_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    epsSubdifferential (ex21Phi + ex22Phi₂) ε 0 = Iic (-(1 / ε)) := by
  have h0 : (ex21Phi + ex22Phi₂) 0 = (0 : EReal) := by
    rw [ex21Phi_add_ex22Phi₂_apply, ite_of_true ⟨le_rfl, zero_lt_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Iic]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    by_cases hε_one : ε < 1
    · set x := ε ^ 2
      have hx_mem : x ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg ε, by nlinarith⟩
      have hx := h x
      rw [ex21Phi_add_ex22Phi₂_apply, ite_of_true hx_mem, Real.sqrt_sq hε0.le,
        EReal.coe_le_coe_iff, mul_comm x ξ] at hx
      rw [le_neg, div_le_iff₀ hε0]
      nlinarith
    · have hε_eq : ε = 1 := le_antisymm hε1 (not_lt.1 hε_one)
      subst hε_eq
      norm_num
      refine (le_sub_of_forall_Ico_sqrt_bound (c := 2) (ε := 1) fun t ht0 ht1 ↦ ?_).trans_eq
        (by norm_num)
      have hx_mem : t ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith⟩
      have hx := h (t ^ 2)
      rw [ex21Phi_add_ex22Phi₂_apply, ite_of_true hx_mem, Real.sqrt_sq ht0.le,
        EReal.coe_le_coe_iff, mul_comm (t ^ 2) ξ] at hx
      linarith
  · intro hξ x
    rw [ex21Phi_add_ex22Phi₂_apply]
    split_ifs with hx hx1
    · rw [EReal.coe_le_coe_iff, mul_comm x ξ]
      set t := Real.sqrt x
      have ht0 : 0 ≤ t := Real.sqrt_nonneg x
      have htsq : t ^ 2 = x := Real.sq_sqrt hx.1
      rw [← htsq]
      have hmul : ξ * t ^ 2 ≤ -(1 / ε) * t ^ 2 := mul_le_mul_of_nonneg_right hξ (sq_nonneg t)
      have hsq : 0 ≤ (t - ε) ^ 2 / ε := div_nonneg (sq_nonneg _) hε0.le
      have hid : -(1 / ε) * t ^ 2 - ε = -2 * t - (t - ε) ^ 2 / ε := by
        field_simp
        ring
      linarith
    · subst hx1
      have hpos : (0 : ℝ) < 1 / ε := by positivity
      have hreal : (1 : ℝ) * ξ - ε ≤ 0 := by linarith
      exact EReal.coe_le_coe_iff.2 hreal
    · exact le_top

/-- Example 2.2 (large-$\varepsilon$ boundary regime): for $\varepsilon > 1$,
$\partial_\varepsilon(\varphi_1 + \varphi_2)(0) = (-\infty, \varepsilon - 2]$. -/
theorem epsSubdifferential_ex22_sum_large {ε : ℝ} (hε : 1 < ε) :
    epsSubdifferential (ex21Phi + ex22Phi₂) ε 0 = Iic (ε - 2) := by
  have h0 : (ex21Phi + ex22Phi₂) 0 = (0 : EReal) := by
    rw [ex21Phi_add_ex22Phi₂_apply, ite_of_true ⟨le_rfl, zero_lt_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Iic]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    refine le_sub_of_forall_Ico_sqrt_bound (c := 2) (ε := ε) fun t ht0 ht1 ↦ ?_
    have hx_mem : t ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith⟩
    have hx := h (t ^ 2)
    rw [ex21Phi_add_ex22Phi₂_apply, ite_of_true hx_mem, Real.sqrt_sq ht0.le,
      EReal.coe_le_coe_iff, mul_comm (t ^ 2) ξ] at hx
    linarith
  · intro hξ x
    rw [ex21Phi_add_ex22Phi₂_apply]
    split_ifs with hx hx1
    · rw [EReal.coe_le_coe_iff, mul_comm x ξ]
      set t := Real.sqrt x
      have ht0 : 0 ≤ t := Real.sqrt_nonneg x
      have htsq : t ^ 2 = x := Real.sq_sqrt hx.1
      have ht1 : t < 1 := by
        by_contra hge
        push Not at hge
        have : 1 ≤ t ^ 2 := by nlinarith
        linarith [hx.2]
      rw [← htsq]
      have hmul : ξ * t ^ 2 ≤ (ε - 2) * t ^ 2 := mul_le_mul_of_nonneg_right hξ (sq_nonneg t)
      have hfactor : (ε - 2) * t ^ 2 + 2 * t - ε = (t - 1) * (ε * (1 + t) - 2 * t) := by ring
      have hpos : 0 < ε * (1 + t) - 2 * t := by nlinarith
      have hneg : (t - 1) * (ε * (1 + t) - 2 * t) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
      linarith
    · subst hx1
      have hreal : (1 : ℝ) * ξ - ε ≤ 0 := by linarith
      exact EReal.coe_le_coe_iff.2 hreal
    · exact le_top

end Example22

/-! ### Example 2.3 -/

section Example23

/-- Example 2.3 first function $\varphi_1 : \mathbb{R} \to \overline{\mathbb{R}}$ given by
$\varphi_1(x) = -\sqrt{x}$ for $x \in [0, 1]$ and $+\infty$ otherwise. -/
def ex23Phi₁ (x : ℝ) : EReal :=
  if x ∈ Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤

/-- Unapplied definitional equation for `ex23Phi₁`. -/
theorem ex23Phi₁_def :
    ex23Phi₁ = fun x : ℝ ↦ if x ∈ Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := by
  ext x
  dsimp [ex23Phi₁]

/-- Pointwise evaluation of `ex23Phi₁`. -/
@[simp]
theorem ex23Phi₁_apply (x : ℝ) :
    ex23Phi₁ x = if x ∈ Icc (0 : ℝ) 1 then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := by
  dsimp [ex23Phi₁]

/-- Example 2.3 second function $\varphi_2 : \mathbb{R} \to \overline{\mathbb{R}}$ given by
$\varphi_2(x) = -\sqrt{-x}$ for $x \in [-1, 0]$ and $+\infty$ otherwise. -/
def ex23Phi₂ (x : ℝ) : EReal :=
  if x ∈ Icc (-1 : ℝ) 0 then ((-Real.sqrt (-x) : ℝ) : EReal) else ⊤

/-- Unapplied definitional equation for `ex23Phi₂`. -/
theorem ex23Phi₂_def :
    ex23Phi₂ = fun x : ℝ ↦ if x ∈ Icc (-1 : ℝ) 0 then ((-Real.sqrt (-x) : ℝ) : EReal) else ⊤ := by
  ext x
  dsimp [ex23Phi₂]

/-- Pointwise evaluation of `ex23Phi₂`. -/
@[simp]
theorem ex23Phi₂_apply (x : ℝ) :
    ex23Phi₂ x = if x ∈ Icc (-1 : ℝ) 0 then ((-Real.sqrt (-x) : ℝ) : EReal) else ⊤ := by
  dsimp [ex23Phi₂]

/-- Example 2.3: $\varphi_1$ is nearly convex. -/
theorem isNearlyConvexFn_ex23Phi₁ : IsNearlyConvexFn ex23Phi₁ :=
  isNearlyConvexFn_ex22Phi₂

/-- Example 2.3: $\varphi_2$ is nearly convex. -/
theorem isNearlyConvexFn_ex23Phi₂ : IsNearlyConvexFn ex23Phi₂ := by
  refine isNearlyConvexFn_of_convex_epigraph ?_
  have hepi : epigraph ex23Phi₂ =
      {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 0 ∧ -Real.sqrt (-p.1) ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [mem_epigraph_iff, ex23Phi₂_apply, mem_ofPred_eq]
    split_ifs with hx
    · rw [EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    · exact ⟨fun h ↦ (not_le_of_gt (EReal.coe_lt_top r) h).elim, fun h ↦ (hx h.1).elim⟩
  rw [hepi]
  rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ c d hc hd hcd
  refine ⟨convex_Icc (-1) 0 hx₁ hx₂ hc hd hcd, ?_⟩
  have hconv := convexOn_neg_sqrt.2 (neg_nonneg.2 hx₁.2) (neg_nonneg.2 hx₂.2) hc hd hcd
  have hneg_lin : c * (-x₁) + d * (-x₂) = -(c * x₁ + d * x₂) := by ring
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv hr₁ hr₂ ⊢
  rw [hneg_lin] at hconv
  nlinarith

/-- Pointwise evaluation of $\varphi_1 + \varphi_2$ in Example 2.3: it equals $0$ at $0$ and
$+\infty$ elsewhere. -/
theorem ex23Phi₁_add_ex23Phi₂_apply (x : ℝ) :
    (ex23Phi₁ + ex23Phi₂) x = if x = 0 then (0 : EReal) else ⊤ := by
  simp only [Pi.add_apply, ex23Phi₁_apply, ex23Phi₂_apply]
  by_cases hx : x = 0
  · subst hx
    rw [ite_of_true ⟨le_rfl, zero_le_one⟩, ite_of_true ⟨by norm_num, le_rfl⟩, ite_of_true rfl]
    simp
  · rw [ite_of_false hx]
    by_cases hx1 : x ∈ Icc (0 : ℝ) 1
    · have hx2 : x ∉ Icc (-1 : ℝ) 0 := fun h ↦ hx (le_antisymm h.2 hx1.1)
      rw [ite_of_true hx1, ite_of_false hx2, EReal.coe_add_top]
    · rw [ite_of_false hx1, EReal.top_add_of_ne_bot]
      split_ifs <;> simp

/-- Example 2.3: $\partial(\varphi_1 + \varphi_2)(0) = \mathbb{R}$. -/
theorem subdifferential_ex23_sum_zero :
    TauCeti.subdifferential (innerₗ ℝ) (ex23Phi₁ + ex23Phi₂) 0 = univ := by
  rw [← epsSubdifferential_zero_eq_subdifferential]
  ext ξ
  simp only [mem_epsSubdifferential_iff, ex23Phi₁_add_ex23Phi₂_apply, mem_univ, iff_true]
  refine ⟨by simp, by simp, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · simp [hx]

/-- Example 2.3: $\partial \varphi_1(0) = \emptyset$. -/
theorem subdifferential_ex23Phi₁_zero :
    TauCeti.subdifferential (innerₗ ℝ) ex23Phi₁ 0 = ∅ := by
  rw [← epsSubdifferential_zero_eq_subdifferential]
  ext ξ
  simp only [mem_epsSubdifferential_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ h
  set u := min (1 / 2 : ℝ) (1 / (|ξ| + 1))
  have hu0 : 0 < u := lt_min (by norm_num) (by positivity)
  have hu1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu_bound : u ≤ 1 / (|ξ| + 1) := min_le_right _ _
  have hx_mem : u ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg u, by nlinarith⟩
  have hx := h (u ^ 2)
  have h0 : ex23Phi₁ 0 = (0 : EReal) := by
    rw [ex23Phi₁_apply, ite_of_true ⟨le_rfl, zero_le_one⟩]
    simp
  rw [h0, zero_add, ex23Phi₁_apply, ite_of_true hx_mem, EReal.coe_le_coe_iff,
    sub_zero, sub_zero, RCLike.inner_apply, conj_trivial, mul_comm, Real.sqrt_sq hu0.le] at hx
  have habs_u : |ξ| * u < 1 := by
    have h1 : |ξ| * u ≤ |ξ| * (1 / (|ξ| + 1)) :=
      mul_le_mul_of_nonneg_left hu_bound (abs_nonneg ξ)
    have h2 : |ξ| * (1 / (|ξ| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  have hneg_le : -(|ξ| * u) ≤ ξ * u := by
    have : -|ξ| ≤ ξ := neg_abs_le ξ
    nlinarith
  have hmul : -u < ξ * u := by nlinarith
  have husq : u ^ 2 ≤ u := by nlinarith
  by_cases hξ : 0 ≤ ξ
  · have : 0 ≤ ξ * u ^ 2 := by positivity
    linarith
  · push Not at hξ
    have : ξ * u ≤ ξ * u ^ 2 := mul_le_mul_of_nonpos_left husq hξ.le
    linarith

/-- Example 2.3: the exact subdifferential sum rule fails at $\bar x = 0$ because
$\mathrm{ri}(\mathrm{dom}\,\varphi_1) \cap \mathrm{ri}(\mathrm{dom}\,\varphi_2) = \emptyset$. -/
theorem subdifferential_ex23_sum_rule_fails :
    TauCeti.subdifferential (innerₗ ℝ) (ex23Phi₁ + ex23Phi₂) 0 ≠
      TauCeti.subdifferential (innerₗ ℝ) ex23Phi₁ 0 +
        TauCeti.subdifferential (innerₗ ℝ) ex23Phi₂ 0 := by
  rw [subdifferential_ex23_sum_zero, subdifferential_ex23Phi₁_zero, Set.empty_add]
  exact univ_nonempty.ne_empty

end Example23

/-! ### Example 3.1 -/

section Example31

/-- Example 3.1 objective function $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ given by
$\varphi(x) = |x|$ on $[-1, 1)$, $\varphi(1) = 2$, and $+\infty$ otherwise. -/
def ex31Phi (x : ℝ) : EReal :=
  if x ∈ Ico (-1 : ℝ) 1 then ((|x| : ℝ) : EReal)
  else if x = 1 then (2 : EReal)
  else ⊤

/-- Unapplied definitional equation for `ex31Phi`. -/
theorem ex31Phi_def :
    ex31Phi = fun x : ℝ ↦
      if x ∈ Ico (-1 : ℝ) 1 then ((|x| : ℝ) : EReal)
      else if x = 1 then (2 : EReal)
      else ⊤ := by
  ext x
  dsimp [ex31Phi]

/-- Pointwise evaluation of `ex31Phi`. -/
@[simp]
theorem ex31Phi_apply (x : ℝ) :
    ex31Phi x =
      if x ∈ Ico (-1 : ℝ) 1 then ((|x| : ℝ) : EReal)
      else if x = 1 then (2 : EReal)
      else ⊤ := by
  dsimp [ex31Phi]

/-- Example 3.1 constraint set $S = [0, \infty)$. -/
def ex31S : Set ℝ := Ici 0

/-- Definitional equation for `ex31S`. -/
theorem ex31S_def : ex31S = Ici (0 : ℝ) := by
  ext x
  dsimp [ex31S]
  rfl

/-- Example 3.1: $\varphi$ is nearly convex. -/
theorem isNearlyConvexFn_ex31Phi : IsNearlyConvexFn ex31Phi := by
  rw [isNearlyConvexFn_iff, isNearlyConvex_iff]
  refine ⟨{p : ℝ × ℝ | p.1 ∈ Ico (-1 : ℝ) 1 ∧ |p.1| ≤ p.2}, ?_, ?_, ?_⟩
  · rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ c d hc hd hcd
    refine ⟨convex_Ico (-1) 1 hx₁ hx₂ hc hd hcd, ?_⟩
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
    calc |c * x₁ + d * x₂| ≤ |c * x₁| + |d * x₂| := abs_add_le _ _
      _ = c * |x₁| + d * |x₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ ≤ c * r₁ + d * r₂ := by nlinarith
  · rintro ⟨x, r⟩ ⟨hx, hr⟩
    rw [mem_epigraph_iff, ex31Phi_apply, ite_of_true hx, EReal.coe_le_coe_iff]
    exact hr
  · rintro ⟨x, r⟩ hr
    rw [mem_epigraph_iff, ex31Phi_apply] at hr
    by_cases hx : x ∈ Ico (-1 : ℝ) 1
    · rw [ite_of_true hx, EReal.coe_le_coe_iff] at hr
      exact subset_closure ⟨hx, hr⟩
    · rw [ite_of_false hx] at hr
      by_cases hx1 : x = 1
      · subst hx1
        rw [ite_of_true rfl] at hr
        have hr2 : (2 : ℝ) ≤ r := EReal.coe_le_coe_iff.1 hr
        rw [Metric.mem_closure_iff]
        intro δ hδ
        set t := min (1 / 2 : ℝ) (δ / 2)
        have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
        have ht_half : t ≤ 1 / 2 := min_le_left _ _
        have ht_delta : t ≤ δ / 2 := min_le_right _ _
        refine ⟨(1 - t, r), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
        · rw [abs_of_pos (by linarith)]
          linarith
        · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_sub_cancel, abs_of_pos ht0, sub_self, abs_zero]
          exact max_lt (by linarith) hδ
      · rw [ite_of_false hx1] at hr
        exact (not_le_of_gt (EReal.coe_lt_top r) hr).elim

/-- Example 3.1: for every $\varepsilon \ge 0$,
$\partial_\varepsilon \varphi(0) = [-(1 + \varepsilon), 1 + \varepsilon]$. -/
theorem epsSubdifferential_ex31Phi_zero {ε : ℝ} (hε : 0 ≤ ε) :
    epsSubdifferential ex31Phi ε 0 = Icc (-(1 + ε)) (1 + ε) := by
  have h0 : ex31Phi 0 = (0 : EReal) := by
    rw [ex31Phi_apply, ite_of_true ⟨by norm_num, zero_lt_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Icc]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hm1 := h (-1)
      rw [ex31Phi_apply, ite_of_true ⟨le_rfl, by norm_num⟩,
        abs_neg, abs_one, EReal.coe_le_coe_iff] at hm1
      linarith
    · by_contra hgt
      rw [not_le] at hgt
      have hnum : 0 < ξ - (1 + ε) := by linarith
      have hden : 0 < ξ + 1 := by linarith
      set δ := min (1 / 2 : ℝ) ((ξ - (1 + ε)) / (ξ + 1))
      have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ2 : δ ≤ (ξ - (1 + ε)) / (ξ + 1) := min_le_right _ _
      have hx_mem : 1 - δ ∈ Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx := h (1 - δ)
      rw [ex31Phi_apply, ite_of_true hx_mem, abs_of_pos (by linarith), EReal.coe_le_coe_iff] at hx
      have hstep : δ * (ξ + 1) ≤ ξ - (1 + ε) := (le_div_iff₀ hden).1 hδ2
      have hlin : (1 - δ) * ξ - ε > 1 - δ := by nlinarith
      linarith
  · rintro ⟨hξ_lo, hξ_hi⟩ x
    have habs_ξ : |ξ| ≤ 1 + ε := abs_le.2 ⟨hξ_lo, hξ_hi⟩
    rw [ex31Phi_apply]
    split_ifs with hx hx1
    · rw [EReal.coe_le_coe_iff]
      have habs_x : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2.le⟩
      have h1 : x * ξ ≤ |x| * |ξ| := by
        rw [← abs_mul]
        exact le_abs_self _
      nlinarith [abs_nonneg x]
    · subst hx1
      have hreal : (1 : ℝ) * ξ - ε ≤ 2 := by linarith
      exact EReal.coe_le_coe_iff.2 hreal
    · exact le_top

/-- Example 3.1: at $\varepsilon = 0$, $\partial \varphi(0) = [-1, 1]$. -/
theorem subdifferential_ex31Phi_zero :
    TauCeti.subdifferential (innerₗ ℝ) ex31Phi 0 = Icc (-1) 1 := by
  rw [← epsSubdifferential_zero_eq_subdifferential, epsSubdifferential_ex31Phi_zero le_rfl]
  norm_num

/-- Example 3.1: for every $\varepsilon \ge 0$, $N_\varepsilon(0; S) = (-\infty, 0]$. -/
theorem epsNormalSet_ex31S_zero {ε : ℝ} (hε : 0 ≤ ε) :
    epsNormalSet ex31S ε 0 = Iic 0 := by
  ext ξ
  rw [mem_epsNormalSet_iff, mem_Iic, ex31S_def]
  simp only [mem_Ici, le_rfl, sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  refine ⟨fun h ↦ ?_, fun hξ x hx ↦ by nlinarith⟩
  by_contra hpos
  push Not at hpos
  have h1 := h ((ε + 1) / ξ) (by positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at h1
  linarith

/-- Example 3.1: $0 \in \partial_{\varepsilon_1} \varphi(0) + N_{\varepsilon_2}(0; S)$ for all
$\varepsilon_1, \varepsilon_2 \ge 0$. -/
theorem zero_mem_epsSubdifferential_add_epsNormalSet_ex31 {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    (0 : ℝ) ∈ epsSubdifferential ex31Phi ε₁ 0 + epsNormalSet ex31S ε₂ 0 := by
  rw [epsSubdifferential_ex31Phi_zero hε₁, epsNormalSet_ex31S_zero hε₂]
  exact ⟨0, ⟨by linarith, by linarith⟩, 0, le_rfl, add_zero 0⟩

end Example31

/-! ### Example 4.1 -/

section Example41

/-- Example 4.1 objective function $f : \mathbb{R}^2 \to \overline{\mathbb{R}}$ given by
$f(x, y) = x^2 + y^2$ on $[-1, 1]^2 \setminus \{(1/2, 1)\}$ and $+\infty$ otherwise. -/
def ex41F (p : WithLp 2 (ℝ × ℝ)) : EReal :=
  if (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
      WithLp.ofLp p ≠ (1 / 2, 1) then
    (((WithLp.ofLp p).1 ^ 2 + (WithLp.ofLp p).2 ^ 2 : ℝ) : EReal)
  else ⊤

/-- Unapplied definitional equation for `ex41F`. -/
theorem ex41F_def :
    ex41F = fun p : WithLp 2 (ℝ × ℝ) ↦
      if (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp p ≠ (1 / 2, 1) then
        (((WithLp.ofLp p).1 ^ 2 + (WithLp.ofLp p).2 ^ 2 : ℝ) : EReal)
      else ⊤ := by
  ext p
  dsimp [ex41F]

/-- Pointwise evaluation of `ex41F`. -/
@[simp]
theorem ex41F_apply (p : WithLp 2 (ℝ × ℝ)) :
    ex41F p =
      if (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp p ≠ (1 / 2, 1) then
        (((WithLp.ofLp p).1 ^ 2 + (WithLp.ofLp p).2 ^ 2 : ℝ) : EReal)
      else ⊤ := by
  dsimp [ex41F]

/-- Example 4.1: $f$ is nearly convex. -/
theorem isNearlyConvexFn_ex41F : IsNearlyConvexFn ex41F := by
  rw [isNearlyConvexFn_iff, isNearlyConvex_iff]
  let C : Set (WithLp 2 (ℝ × ℝ) × ℝ) :=
    {q | (WithLp.ofLp q.1).1 ∈ Ioo (-1 : ℝ) 1 ∧ (WithLp.ofLp q.1).2 ∈ Ioo (-1 : ℝ) 1 ∧
      (WithLp.ofLp q.1).1 ^ 2 + (WithLp.ofLp q.1).2 ^ 2 ≤ q.2}
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro ⟨p₁, r₁⟩ ⟨hx₁, hy₁, hr₁⟩ ⟨p₂, r₂⟩ ⟨hx₂, hy₂, hr₂⟩ c d hc hd hcd
    refine ⟨convex_Ioo (-1) 1 hx₁ hx₂ hc hd hcd, convex_Ioo (-1) 1 hy₁ hy₂ hc hd hcd, ?_⟩
    set x₁ := (WithLp.ofLp p₁).1
    set y₁ := (WithLp.ofLp p₁).2
    set x₂ := (WithLp.ofLp p₂).1
    set y₂ := (WithLp.ofLp p₂).2
    have hx_sq : (c * x₁ + d * x₂) ^ 2 ≤ c * x₁ ^ 2 + d * x₂ ^ 2 := by
      have hdiff : c * x₁ ^ 2 + d * x₂ ^ 2 - (c * x₁ + d * x₂) ^ 2 =
          (c + d) * (c * x₁ ^ 2 + d * x₂ ^ 2) - (c * x₁ + d * x₂) ^ 2 := by rw [hcd, one_mul]
      nlinarith [mul_nonneg hc hd, sq_nonneg (x₁ - x₂)]
    have hy_sq : (c * y₁ + d * y₂) ^ 2 ≤ c * y₁ ^ 2 + d * y₂ ^ 2 := by
      have hdiff : c * y₁ ^ 2 + d * y₂ ^ 2 - (c * y₁ + d * y₂) ^ 2 =
          (c + d) * (c * y₁ ^ 2 + d * y₂ ^ 2) - (c * y₁ + d * y₂) ^ 2 := by rw [hcd, one_mul]
      nlinarith [mul_nonneg hc hd, sq_nonneg (y₁ - y₂)]
    change (c * x₁ + d * x₂) ^ 2 + (c * y₁ + d * y₂) ^ 2 ≤ c * r₁ + d * r₂
    nlinarith
  · rintro ⟨p, r⟩ ⟨hx, hy, hr⟩
    have hmem : (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
        WithLp.ofLp p ≠ (1 / 2, 1) := by
      refine ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy, fun hp ↦ ?_⟩
      have hy1 : (WithLp.ofLp p).2 = 1 := congrArg Prod.snd hp
      linarith [hy.2]
    rw [mem_epigraph_iff, ex41F_apply, ite_of_true hmem, EReal.coe_le_coe_iff]
    exact hr
  · rintro ⟨p, r⟩ hr
    rw [mem_epigraph_iff, ex41F_apply] at hr
    split_ifs at hr with hp
    · rw [EReal.coe_le_coe_iff] at hr
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set t := min (1 / 2 : ℝ) (δ / 4)
      have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_delta : t ≤ δ / 4 := min_le_right _ _
      set x := (WithLp.ofLp p).1
      set y := (WithLp.ofLp p).2
      set p' : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 - t) * x, (1 - t) * y)
      refine ⟨(p', r), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · nlinarith [hp.1.1]
      · nlinarith [hp.1.2]
      · exact ⟨by nlinarith [hp.2.1.1], by nlinarith [hp.2.1.2]⟩
      · change ((1 - t) * x) ^ 2 + ((1 - t) * y) ^ 2 ≤ r
        have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have hshrink : ((1 - t) * x) ^ 2 + ((1 - t) * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
          have : ((1 - t) * x) ^ 2 + ((1 - t) * y) ^ 2 = (1 - t) ^ 2 * (x ^ 2 + y ^ 2) := by ring
          nlinarith [sq_nonneg x, sq_nonneg y]
        linarith
      · rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_self, abs_zero]
        refine max_lt ?_ hδ
        have hsub : p - p' = t • p := by
          apply WithLp.ofLp_injective 2
          ext <;> simp [p', x, y, sub_mul]
        rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
        have hp_norm_sq : ‖p‖ ^ 2 ≤ 4 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
          have hy_sq : y ^ 2 ≤ 1 := by nlinarith [hp.2.1.1, hp.2.1.2]
          change x ^ 2 + y ^ 2 ≤ 4
          linarith
        have hp_norm : ‖p‖ ≤ 2 := by nlinarith [norm_nonneg p]
        nlinarith
    · exact (not_le_of_gt (EReal.coe_lt_top r) hr).elim

/-- Example 4.1: the optimal value function $m(x) = \inf_y f(x, y)$ equals $x^2$ on $[-1, 1]$
and $+\infty$ outside $[-1, 1]$. -/
theorem iInf_ex41F_eq (x : ℝ) :
    (⨅ y : ℝ, ex41F (WithLp.toLp 2 (x, y))) =
      if x ∈ Icc (-1 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤ := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [ite_of_true hx]
    refine le_antisymm ?_ ?_
    · have hmem : (WithLp.ofLp (WithLp.toLp 2 (x, (0 : ℝ)))).1 ∈ Icc (-1 : ℝ) 1 ∧
          (WithLp.ofLp (WithLp.toLp 2 (x, (0 : ℝ)))).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp (WithLp.toLp 2 (x, (0 : ℝ))) ≠ (1 / 2, 1) := by
        refine ⟨hx, ⟨by norm_num, zero_le_one⟩, fun h ↦ ?_⟩
        have : (0 : ℝ) = 1 := congrArg Prod.snd h
        norm_num at this
      refine (iInf_le _ (0 : ℝ)).trans_eq ?_
      rw [ex41F_apply, ite_of_true hmem]
      simp
    · refine le_iInf fun y ↦ ?_
      rw [ex41F_apply]
      split_ifs with hxy
      · rw [EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg y]
      · exact le_top
  · rw [ite_of_false hx]
    have hall : ∀ y : ℝ, ex41F (WithLp.toLp 2 (x, y)) = ⊤ := fun y ↦ by
      rw [ex41F_apply, ite_of_false (fun h ↦ hx h.1)]
    simp only [hall, iInf_top]

/-- Example 4.1 (small-$\varepsilon$ regime): for $0 \le \varepsilon \le 1$,
$\partial_\varepsilon m(0) = [-2\sqrt{\varepsilon}, 2\sqrt{\varepsilon}]$. -/
theorem epsSubdifferential_ex41Value_zero_small {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    epsSubdifferential (fun x : ℝ ↦ ⨅ y : ℝ, ex41F (WithLp.toLp 2 (x, y))) ε 0 =
      Icc (-2 * Real.sqrt ε) (2 * Real.sqrt ε) := by
  have h0 : (⨅ y : ℝ, ex41F (WithLp.toLp 2 ((0 : ℝ), y))) = (0 : EReal) := by
    rw [iInf_ex41F_eq, ite_of_true ⟨by norm_num, zero_le_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Icc]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · simp only [Real.sqrt_zero, mul_zero]
      have hξ0 : ξ = 0 := by
        by_contra hne
        set t := min (1 / 2 : ℝ) (|ξ| / 2)
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        have ht1 : t ≤ 1 / 2 := min_le_left _ _
        have ht2 : t ≤ |ξ| / 2 := min_le_right _ _
        have hpos := h t
        have hneg := h (-t)
        rw [iInf_ex41F_eq, ite_of_true ⟨by linarith, by linarith⟩, EReal.coe_le_coe_iff] at hpos
        rw [iInf_ex41F_eq, ite_of_true ⟨by linarith, by linarith⟩,
          EReal.coe_le_coe_iff, neg_sq] at hneg
        have habs_le : |ξ| * t ≤ t ^ 2 := by
          by_cases hξ : 0 ≤ ξ
          · rw [abs_of_nonneg hξ]
            nlinarith
          · push Not at hξ
            rw [abs_of_neg hξ]
            nlinarith
        have hle_t : |ξ| ≤ t := by
          have : |ξ| * t ≤ t * t := by linarith [show t ^ 2 = t * t by ring]
          exact le_of_mul_le_mul_right this ht0
        linarith [abs_pos.2 hne]
      subst hξ0
      norm_num
    · set s := Real.sqrt ε
      have hs0 : 0 < s := Real.sqrt_pos.2 hε_pos
      have hs1 : s ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact hε1
      have hssq : s ^ 2 = ε := Real.sq_sqrt hε0
      have hpos := h s
      have hneg := h (-s)
      rw [iInf_ex41F_eq, ite_of_true ⟨by linarith, hs1⟩, EReal.coe_le_coe_iff, hssq] at hpos
      rw [iInf_ex41F_eq, ite_of_true ⟨by linarith, by linarith⟩,
        EReal.coe_le_coe_iff, neg_sq, hssq] at hneg
      refine ⟨?_, ?_⟩
      · have : -2 * s * s ≤ ξ * s := by nlinarith
        exact le_of_mul_le_mul_right this hs0
      · have : ξ * s ≤ 2 * s * s := by nlinarith
        exact le_of_mul_le_mul_right this hs0
  · rintro ⟨hξ_lo, hξ_hi⟩ x
    rw [iInf_ex41F_eq]
    split_ifs with hx
    · rw [EReal.coe_le_coe_iff]
      set s := Real.sqrt ε
      have hs0 : 0 ≤ s := Real.sqrt_nonneg ε
      have hssq : s ^ 2 = ε := Real.sq_sqrt hε0
      have habs : |ξ| ≤ 2 * s := abs_le.2 ⟨by linarith, hξ_hi⟩
      have h1 : x * ξ ≤ |x| * |ξ| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |x| * |ξ| ≤ |x| * (2 * s) := mul_le_mul_of_nonneg_left habs (abs_nonneg x)
      have h3 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (|x| - s)]
    · exact le_top

/-- Example 4.1 (large-$\varepsilon$ boundary regime): for $\varepsilon > 1$,
$\partial_\varepsilon m(0) = [-\varepsilon - 1, \varepsilon + 1]$. -/
theorem epsSubdifferential_ex41Value_zero_large {ε : ℝ} (hε : 1 < ε) :
    epsSubdifferential (fun x : ℝ ↦ ⨅ y : ℝ, ex41F (WithLp.toLp 2 (x, y))) ε 0 =
      Icc (-ε - 1) (ε + 1) := by
  have h0 : (⨅ y : ℝ, ex41F (WithLp.toLp 2 ((0 : ℝ), y))) = (0 : EReal) := by
    rw [iInf_ex41F_eq, ite_of_true ⟨by norm_num, zero_le_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Icc]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    have h1 := h 1
    have hm1 := h (-1)
    rw [iInf_ex41F_eq, ite_of_true ⟨by norm_num, le_rfl⟩, EReal.coe_le_coe_iff] at h1
    rw [iInf_ex41F_eq, ite_of_true ⟨le_rfl, by norm_num⟩, EReal.coe_le_coe_iff] at hm1
    norm_num at h1 hm1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hξ_lo, hξ_hi⟩ x
    rw [iInf_ex41F_eq]
    split_ifs with hx
    · rw [EReal.coe_le_coe_iff]
      have habs_ξ : |ξ| ≤ ε + 1 := abs_le.2 ⟨by linarith, hξ_hi⟩
      have habs_x : |x| ≤ 1 := abs_le.2 hx
      have h1 : x * ξ ≤ |x| * |ξ| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [abs_nonneg x]
    · exact le_top

/-- Example 4.1: verification of the Theorem 4.1 slice
$\{\xi \in \mathbb{R} \mid (\xi, 0) \in \partial_\varepsilon f(0, 0)\} =
[-2\sqrt{\varepsilon}, 2\sqrt{\varepsilon}]$ for $0 \le \varepsilon \le 1$. -/
theorem epsSubdifferential_ex41F_slice_zero_small {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    {ξ : ℝ | WithLp.toLp 2 (ξ, 0) ∈ epsSubdifferential ex41F ε (WithLp.toLp 2 (0, 0))} =
      Icc (-2 * Real.sqrt ε) (2 * Real.sqrt ε) := by
  have h0 : ex41F (WithLp.toLp 2 (0, 0)) = (0 : EReal) := by
    have hmem : (WithLp.ofLp (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))).1 ∈ Icc (-1 : ℝ) 1 ∧
        (WithLp.ofLp (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))).2 ∈ Icc (-1 : ℝ) 1 ∧
        WithLp.ofLp (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ≠ (1 / 2, 1) := by
      refine ⟨⟨by norm_num, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩, fun h ↦ ?_⟩
      have : (0 : ℝ) = 1 / 2 := congrArg Prod.fst h
      norm_num at this
    rw [ex41F_apply, ite_of_true hmem]
    simp
  have hm0 : (⨅ y : ℝ, ex41F (WithLp.toLp 2 ((0 : ℝ), y))) = (0 : EReal) := by
    rw [iInf_ex41F_eq, ite_of_true ⟨by norm_num, zero_le_one⟩]
    simp
  ext ξ
  rw [mem_ofPred_eq, ← epsSubdifferential_ex41Value_zero_small hε0 hε1,
    mem_epsSubdifferential_iff, mem_epsSubdifferential_iff]
  simp only [h0, hm0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    true_and]
  constructor
  · intro h x
    rw [iInf_ex41F_eq]
    split_ifs with hx
    · have hmem : (WithLp.ofLp (WithLp.toLp 2 (x, (0 : ℝ)))).1 ∈ Icc (-1 : ℝ) 1 ∧
          (WithLp.ofLp (WithLp.toLp 2 (x, (0 : ℝ)))).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp (WithLp.toLp 2 (x, (0 : ℝ))) ≠ (1 / 2, 1) := by
        refine ⟨hx, ⟨by norm_num, zero_le_one⟩, fun hp ↦ ?_⟩
        have : (0 : ℝ) = 1 := congrArg Prod.snd hp
        norm_num at this
      have hx0 := h (WithLp.toLp 2 (x, (0 : ℝ)))
      rw [ex41F_apply, ite_of_true hmem, EReal.coe_le_coe_iff] at hx0
      rw [EReal.coe_le_coe_iff]
      have hinner :
          inner ℝ (WithLp.toLp 2 (ξ, (0 : ℝ)))
            (WithLp.toLp 2 (x, (0 : ℝ)) - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) =
          inner ℝ ξ (x - 0) := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [hinner] at hx0
      linarith
    · exact le_top
  · intro h p
    rw [ex41F_apply]
    split_ifs with hp
    · rw [EReal.coe_le_coe_iff]
      have hx := h (WithLp.ofLp p).1
      rw [iInf_ex41F_eq, ite_of_true hp.1, EReal.coe_le_coe_iff] at hx
      have hinner :
          inner ℝ (WithLp.toLp 2 (ξ, (0 : ℝ))) (p - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) =
          inner ℝ ξ ((WithLp.ofLp p).1 - 0) := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [hinner]
      nlinarith [sq_nonneg (WithLp.ofLp p).2]
    · exact le_top

end Example41

/-! ### Example 4.2 -/

section Example42

/-- Example 4.2 set-valued constraint mapping $G(x) = \{y \in \mathbb{R} \mid |x| \le y\}$. -/
def ex42G (x : ℝ) : Set ℝ := {y : ℝ | |x| ≤ y}

/-- Unapplied definitional equation for `ex42G`. -/
theorem ex42G_def : ex42G = fun x : ℝ ↦ {y : ℝ | |x| ≤ y} := by
  ext x y
  dsimp [ex42G]
  rfl

/-- Membership characterization for `ex42G`. -/
@[simp]
theorem mem_ex42G_iff {x y : ℝ} : y ∈ ex42G x ↔ |x| ≤ y := by
  dsimp [ex42G]
  rfl

/-- Example 4.2 objective function $f : \mathbb{R}^2 \to \overline{\mathbb{R}}$ given by
$f(x, y) = \tfrac{1}{2}|x| + \tfrac{3}{2}|y|$ on $[-1, 1]^2 \setminus \{(1/2, 1)\}$ and
$+\infty$ otherwise. -/
def ex42F (p : WithLp 2 (ℝ × ℝ)) : EReal :=
  if (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
      WithLp.ofLp p ≠ (1 / 2, 1) then
    (((1 / 2 : ℝ) * |(WithLp.ofLp p).1| + (3 / 2 : ℝ) * |(WithLp.ofLp p).2| : ℝ) : EReal)
  else ⊤

/-- Unapplied definitional equation for `ex42F`. -/
theorem ex42F_def :
    ex42F = fun p : WithLp 2 (ℝ × ℝ) ↦
      if (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp p ≠ (1 / 2, 1) then
        (((1 / 2 : ℝ) * |(WithLp.ofLp p).1| + (3 / 2 : ℝ) * |(WithLp.ofLp p).2| : ℝ) : EReal)
      else ⊤ := by
  ext p
  dsimp [ex42F]

/-- Pointwise evaluation of `ex42F`. -/
@[simp]
theorem ex42F_apply (p : WithLp 2 (ℝ × ℝ)) :
    ex42F p =
      if (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp p ≠ (1 / 2, 1) then
        (((1 / 2 : ℝ) * |(WithLp.ofLp p).1| + (3 / 2 : ℝ) * |(WithLp.ofLp p).2| : ℝ) : EReal)
      else ⊤ := by
  dsimp [ex42F]

/-- Example 4.2: $f$ is nearly convex. -/
theorem isNearlyConvexFn_ex42F : IsNearlyConvexFn ex42F := by
  rw [isNearlyConvexFn_iff, isNearlyConvex_iff]
  let C : Set (WithLp 2 (ℝ × ℝ) × ℝ) :=
    {q | (WithLp.ofLp q.1).1 ∈ Ioo (-1 : ℝ) 1 ∧ (WithLp.ofLp q.1).2 ∈ Ioo (-1 : ℝ) 1 ∧
      (1 / 2 : ℝ) * |(WithLp.ofLp q.1).1| + (3 / 2 : ℝ) * |(WithLp.ofLp q.1).2| ≤ q.2}
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro ⟨p₁, r₁⟩ ⟨hx₁, hy₁, hr₁⟩ ⟨p₂, r₂⟩ ⟨hx₂, hy₂, hr₂⟩ c d hc hd hcd
    refine ⟨convex_Ioo (-1) 1 hx₁ hx₂ hc hd hcd, convex_Ioo (-1) 1 hy₁ hy₂ hc hd hcd, ?_⟩
    set x₁ := (WithLp.ofLp p₁).1
    set y₁ := (WithLp.ofLp p₁).2
    set x₂ := (WithLp.ofLp p₂).1
    set y₂ := (WithLp.ofLp p₂).2
    change (1 / 2 : ℝ) * |c * x₁ + d * x₂| + (3 / 2 : ℝ) * |c * y₁ + d * y₂| ≤ c * r₁ + d * r₂
    have hx_abs : |c * x₁ + d * x₂| ≤ c * |x₁| + d * |x₂| := by
      calc |c * x₁ + d * x₂| ≤ |c * x₁| + |d * x₂| := abs_add_le _ _
        _ = c * |x₁| + d * |x₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    have hy_abs : |c * y₁ + d * y₂| ≤ c * |y₁| + d * |y₂| := by
      calc |c * y₁ + d * y₂| ≤ |c * y₁| + |d * y₂| := abs_add_le _ _
        _ = c * |y₁| + d * |y₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    nlinarith
  · rintro ⟨p, r⟩ ⟨hx, hy, hr⟩
    have hmem : (WithLp.ofLp p).1 ∈ Icc (-1 : ℝ) 1 ∧ (WithLp.ofLp p).2 ∈ Icc (-1 : ℝ) 1 ∧
        WithLp.ofLp p ≠ (1 / 2, 1) := by
      refine ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy, fun hp ↦ ?_⟩
      have hy1 : (WithLp.ofLp p).2 = 1 := congrArg Prod.snd hp
      linarith [hy.2]
    rw [mem_epigraph_iff, ex42F_apply, ite_of_true hmem, EReal.coe_le_coe_iff]
    exact hr
  · rintro ⟨p, r⟩ hr
    rw [mem_epigraph_iff, ex42F_apply] at hr
    split_ifs at hr with hp
    · rw [EReal.coe_le_coe_iff] at hr
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set t := min (1 / 2 : ℝ) (δ / 4)
      have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_delta : t ≤ δ / 4 := min_le_right _ _
      set x := (WithLp.ofLp p).1
      set y := (WithLp.ofLp p).2
      set p' : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 - t) * x, (1 - t) * y)
      refine ⟨(p', r), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · nlinarith [hp.1.1]
      · nlinarith [hp.1.2]
      · exact ⟨by nlinarith [hp.2.1.1], by nlinarith [hp.2.1.2]⟩
      · change (1 / 2 : ℝ) * |(1 - t) * x| + (3 / 2 : ℝ) * |(1 - t) * y| ≤ r
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [abs_nonneg x, abs_nonneg y]
      · rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_self, abs_zero]
        refine max_lt ?_ hδ
        have hsub : p - p' = t • p := by
          apply WithLp.ofLp_injective 2
          ext <;> simp [p', x, y, sub_mul]
        rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
        have hp_norm_sq : ‖p‖ ^ 2 ≤ 4 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
          have hy_sq : y ^ 2 ≤ 1 := by nlinarith [hp.2.1.1, hp.2.1.2]
          change x ^ 2 + y ^ 2 ≤ 4
          linarith
        have hp_norm : ‖p‖ ≤ 2 := by nlinarith [norm_nonneg p]
        nlinarith
    · exact (not_le_of_gt (EReal.coe_lt_top r) hr).elim

/-- Example 4.2: $G$ is a nearly convex set-valued mapping. -/
theorem isNearlyConvexSetMap_ex42G : IsNearlyConvexSetMap ex42G := by
  rw [isNearlyConvexSetMap_iff]
  refine isNearlyConvex_of_convex ?_
  rintro ⟨x₁, y₁⟩ hy₁ ⟨x₂, y₂⟩ hy₂ c d hc hd hcd
  rw [mem_setGraph_iff, mem_ex42G_iff] at hy₁ hy₂ ⊢
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  calc |c * x₁ + d * x₂| ≤ |c * x₁| + |d * x₂| := abs_add_le _ _
    _ = c * |x₁| + d * |x₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ c * y₁ + d * y₂ := by nlinarith

/-- Example 4.2: the constrained optimal value function
$m(x) = \inf_{y \in G(x)} f(x, y)$ equals $2|x|$ on $[-1, 1]$ and $+\infty$ outside $[-1, 1]$. -/
theorem iInf_ex42F_eq (x : ℝ) :
    (⨅ y ∈ ex42G x, ex42F (WithLp.toLp 2 (x, y))) =
      if x ∈ Icc (-1 : ℝ) 1 then ((2 * |x| : ℝ) : EReal) else ⊤ := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [ite_of_true hx]
    refine le_antisymm ?_ ?_
    · have habs_mem : |x| ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg x], abs_le.2 hx⟩
      have hmem : (WithLp.ofLp (WithLp.toLp 2 (x, |x|))).1 ∈ Icc (-1 : ℝ) 1 ∧
          (WithLp.ofLp (WithLp.toLp 2 (x, |x|))).2 ∈ Icc (-1 : ℝ) 1 ∧
          WithLp.ofLp (WithLp.toLp 2 (x, |x|)) ≠ (1 / 2, 1) := by
        refine ⟨hx, habs_mem, fun h ↦ ?_⟩
        have hx_eq : x = 1 / 2 := congrArg Prod.fst h
        have hy_eq : |x| = 1 := congrArg Prod.snd h
        rw [hx_eq] at hy_eq
        norm_num at hy_eq
      refine (iInf₂_le |x| le_rfl).trans_eq ?_
      rw [ex42F_apply, ite_of_true hmem]
      simp only [abs_abs]
      congr 1
      ring
    · refine le_iInf₂ fun y hy ↦ ?_
      rw [mem_ex42G_iff] at hy
      rw [ex42F_apply]
      split_ifs with hxy
      · rw [EReal.coe_le_coe_iff]
        have hy_abs : |x| ≤ |y| := hy.trans (le_abs_self y)
        linarith
      · exact le_top
  · rw [ite_of_false hx]
    refine le_antisymm le_top (le_iInf₂ fun y _ ↦ ?_)
    rw [ex42F_apply, ite_of_false (fun h ↦ hx h.1)]

/-- Example 4.2: for every $\gamma \ge 0$,
$N_\gamma((0, 0); \mathrm{gph}\,G) = \{(u, v) \in \mathbb{R}^2 \mid |u| + v \le 0\}$. -/
theorem epsNormalSet_ex42G_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    epsNormalSet (WithLp.toLp 2 '' setGraph ex42G) γ (WithLp.toLp 2 (0, 0)) =
      {q | |(WithLp.ofLp q).1| + (WithLp.ofLp q).2 ≤ 0} := by
  ext q
  rw [mem_epsNormalSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨_, h⟩ ↦ ?_,
    fun hq ↦ ⟨⟨(0, 0), by rw [mem_setGraph_iff, mem_ex42G_iff, abs_zero], rfl⟩, ?_⟩⟩
  · by_contra hgt
    rw [mem_ofPred_eq, not_le] at hgt
    set u := (WithLp.ofLp q).1
    set v := (WithLp.ofLp q).2
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu] at hgt
      set t := (γ + 1) / (u + v)
      have ht0 : 0 < t := by positivity
      have h1 := h (WithLp.toLp 2 (t, t)) ⟨(t, t), by simp [abs_of_pos ht0], rfl⟩
      rw [← WithLp.toLp_sub, WithLp.prod_inner_apply] at h1
      simp only [Prod.fst_sub, sub_zero, Prod.snd_sub, RCLike.inner_apply, conj_trivial] at h1
      have hmul : (u + v) * t = γ + 1 := mul_div_cancel₀ _ hgt.ne'
      change t * u + t * v ≤ γ at h1
      linarith
    · push Not at hu
      rw [abs_of_neg hu] at hgt
      set t := (γ + 1) / (-u + v)
      have ht0 : 0 < t := by positivity
      have h1 := h (WithLp.toLp 2 (-t, t)) ⟨(-t, t), by simp [abs_of_pos ht0], rfl⟩
      rw [← WithLp.toLp_sub, WithLp.prod_inner_apply] at h1
      simp only [Prod.fst_sub, sub_zero, Prod.snd_sub, RCLike.inner_apply, conj_trivial] at h1
      have hmul : (-u + v) * t = γ + 1 := mul_div_cancel₀ _ hgt.ne'
      change (-t) * u + t * v ≤ γ at h1
      linarith
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    rw [mem_setGraph_iff, mem_ex42G_iff] at hxy
    rw [← WithLp.toLp_sub, WithLp.prod_inner_apply]
    simp only [Prod.fst_sub, sub_zero, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
    set u := (WithLp.ofLp q).1
    set v := (WithLp.ofLp q).2
    change x * u + y * v ≤ γ
    have hy0 : 0 ≤ y := (abs_nonneg x).trans hxy
    have h1 : x * u ≤ |x| * |u| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |x| * |u| ≤ y * |u| := mul_le_mul_of_nonneg_right hxy (abs_nonneg u)
    have h3 : y * |u| + y * v ≤ 0 := by nlinarith [show |u| + v ≤ 0 from hq]
    linarith

/-- Example 4.2: for every $\varepsilon \ge 0$,
$\partial_\varepsilon m(0) = [-(2 + \varepsilon), 2 + \varepsilon]$. -/
theorem epsSubdifferential_ex42Value_zero {ε : ℝ} (hε : 0 ≤ ε) :
    epsSubdifferential (fun x : ℝ ↦ ⨅ y ∈ ex42G x, ex42F (WithLp.toLp 2 (x, y))) ε 0 =
      Icc (-(2 + ε)) (2 + ε) := by
  have h0 : (⨅ y ∈ ex42G (0 : ℝ), ex42F (WithLp.toLp 2 ((0 : ℝ), y))) = (0 : EReal) := by
    rw [iInf_ex42F_eq, ite_of_true ⟨by norm_num, zero_le_one⟩]
    simp
  ext ξ
  rw [mem_epsSubdifferential_iff, mem_Icc]
  simp only [h0, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
    sub_zero, RCLike.inner_apply, conj_trivial, true_and]
  constructor
  · intro h
    have h1 := h 1
    have hm1 := h (-1)
    rw [iInf_ex42F_eq, ite_of_true ⟨by norm_num, le_rfl⟩, abs_one, EReal.coe_le_coe_iff] at h1
    rw [iInf_ex42F_eq, ite_of_true ⟨le_rfl, by norm_num⟩,
      abs_neg, abs_one, EReal.coe_le_coe_iff] at hm1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hξ_lo, hξ_hi⟩ x
    rw [iInf_ex42F_eq]
    split_ifs with hx
    · rw [EReal.coe_le_coe_iff]
      have habs_ξ : |ξ| ≤ 2 + ε := abs_le.2 ⟨hξ_lo, hξ_hi⟩
      have habs_x : |x| ≤ 1 := abs_le.2 hx
      have h1 : x * ξ ≤ |x| * |ξ| := by
        rw [← abs_mul]
        exact le_abs_self _
      nlinarith [abs_nonneg x]
    · exact le_top

/-- Example 4.2: at $\varepsilon = 0$, $\partial m(0) = [-2, 2]$. -/
theorem subdifferential_ex42Value_zero :
    TauCeti.subdifferential (innerₗ ℝ)
      (fun x : ℝ ↦ ⨅ y ∈ ex42G x, ex42F (WithLp.toLp 2 (x, y))) 0 = Icc (-2) 2 := by
  rw [← epsSubdifferential_zero_eq_subdifferential, epsSubdifferential_ex42Value_zero le_rfl]
  norm_num

/-- Example 4.2: verification of the Theorem 4.2 $\varepsilon$-subdifferential formula at
$\bar x = 0$ and $\bar y = 0 \in S_\eta(0)$ for every $\varepsilon \ge 0$. -/
theorem theorem42_rhs_ex42_zero {ε : ℝ} (hε : 0 ≤ ε) :
    (⋂ (η > (0 : ℝ)), ⋃ (γ₁ ≥ 0) (γ₂ ≥ 0) (_ : γ₁ + γ₂ = η + ε),
      {ξ : ℝ | WithLp.toLp 2 (ξ, 0) ∈
        epsSubdifferential ex42F γ₁ (WithLp.toLp 2 (0, 0)) +
          epsNormalSet (WithLp.toLp 2 '' setGraph ex42G) γ₂ (WithLp.toLp 2 (0, 0))}) =
      Icc (-(2 + ε)) (2 + ε) := by
  have h0 : ex42F (WithLp.toLp 2 (0, 0)) = (0 : EReal) := by
    have hmem : (WithLp.ofLp (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))).1 ∈ Icc (-1 : ℝ) 1 ∧
        (WithLp.ofLp (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))).2 ∈ Icc (-1 : ℝ) 1 ∧
        WithLp.ofLp (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ≠ (1 / 2, 1) := by
      refine ⟨⟨by norm_num, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩, fun h ↦ ?_⟩
      have : (0 : ℝ) = 1 / 2 := congrArg Prod.fst h
      norm_num at this
    rw [ex42F_apply, ite_of_true hmem]
    simp
  ext ξ
  simp only [mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, Set.mem_add, mem_Icc]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hpos : ∀ η > (0 : ℝ), -(2 + ε) - η ≤ ξ := fun η hη ↦ by
        obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hsum, p₁, hp₁, p₂, hp₂, hp_sum⟩ := h η hη
        rw [epsNormalSet_ex42G_zero hγ₂, mem_ofPred_eq] at hp₂
        have hmem_m1 : (WithLp.ofLp (WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)))).1 ∈ Icc (-1 : ℝ) 1 ∧
            (WithLp.ofLp (WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)))).2 ∈ Icc (-1 : ℝ) 1 ∧
            WithLp.ofLp (WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ))) ≠ (1 / 2, 1) := by
          refine ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, fun hp ↦ ?_⟩
          have : (-1 : ℝ) = 1 / 2 := congrArg Prod.fst hp
          norm_num at this
        have hp1_mem := (mem_epsSubdifferential_iff.1 hp₁).2.2 (WithLp.toLp 2 (-1, 1))
        rw [h0, zero_add, ex42F_apply, ite_of_true hmem_m1,
          EReal.coe_le_coe_iff, ← WithLp.toLp_sub, WithLp.prod_inner_apply] at hp1_mem
        simp only [Prod.fst_sub, sub_zero, Prod.snd_sub, RCLike.inner_apply, conj_trivial,
          abs_neg, abs_one] at hp1_mem
        have he_eq : WithLp.ofLp p₁ + WithLp.ofLp p₂ = (ξ, 0) :=
          congrArg WithLp.ofLp hp_sum
        have hu_eq : (WithLp.ofLp p₁).1 + (WithLp.ofLp p₂).1 = ξ := congrArg Prod.fst he_eq
        have hv_eq : (WithLp.ofLp p₁).2 + (WithLp.ofLp p₂).2 = 0 := congrArg Prod.snd he_eq
        have habs_u2 : -(WithLp.ofLp p₂).1 ≤ |(WithLp.ofLp p₂).1| := neg_le_abs _
        linarith
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      linarith [hpos η hη]
    · have hpos : ∀ η > (0 : ℝ), ξ ≤ (2 + ε) + η := fun η hη ↦ by
        obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hsum, p₁, hp₁, p₂, hp₂, hp_sum⟩ := h η hη
        rw [epsNormalSet_ex42G_zero hγ₂, mem_ofPred_eq] at hp₂
        have hmem_1 : (WithLp.ofLp (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)))).1 ∈ Icc (-1 : ℝ) 1 ∧
            (WithLp.ofLp (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)))).2 ∈ Icc (-1 : ℝ) 1 ∧
            WithLp.ofLp (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) ≠ (1 / 2, 1) := by
          refine ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, fun hp ↦ ?_⟩
          have : (1 : ℝ) = 1 / 2 := congrArg Prod.fst hp
          norm_num at this
        have hp1_mem := (mem_epsSubdifferential_iff.1 hp₁).2.2 (WithLp.toLp 2 (1, 1))
        rw [h0, zero_add, ex42F_apply, ite_of_true hmem_1,
          EReal.coe_le_coe_iff, ← WithLp.toLp_sub, WithLp.prod_inner_apply] at hp1_mem
        simp only [Prod.fst_sub, sub_zero, Prod.snd_sub, RCLike.inner_apply, conj_trivial,
          abs_one] at hp1_mem
        have he_eq : WithLp.ofLp p₁ + WithLp.ofLp p₂ = (ξ, 0) :=
          congrArg WithLp.ofLp hp_sum
        have hu_eq : (WithLp.ofLp p₁).1 + (WithLp.ofLp p₂).1 = ξ := congrArg Prod.fst he_eq
        have hv_eq : (WithLp.ofLp p₁).2 + (WithLp.ofLp p₂).2 = 0 := congrArg Prod.snd he_eq
        have habs_u2 : (WithLp.ofLp p₂).1 ≤ |(WithLp.ofLp p₂).1| := le_abs_self _
        linarith
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      linarith [hpos η hη]
  · rintro ⟨hξ_lo, hξ_hi⟩ η hη
    have habs_ξ : |ξ| ≤ 2 + ε := abs_le.2 ⟨hξ_lo, hξ_hi⟩
    refine ⟨η + ε, by linarith, 0, le_rfl, by ring,
      WithLp.toLp 2 (ξ / 4, (3 / 4) * |ξ|), ?_,
      WithLp.toLp 2 ((3 / 4) * ξ, -(3 / 4) * |ξ|), ?_, ?_⟩
    · refine mem_epsSubdifferential_iff.2 ⟨by simp, by simp, fun p ↦ ?_⟩
      rw [h0, zero_add, ex42F_apply]
      split_ifs with hp
      · rw [EReal.coe_le_coe_iff, ← WithLp.toLp_sub, WithLp.prod_inner_apply]
        simp only [Prod.fst_sub, sub_zero, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
        set x := (WithLp.ofLp p).1
        set y := (WithLp.ofLp p).2
        have hx1 : |x| ≤ 1 := abs_le.2 hp.1
        have hy1 : |y| ≤ 1 := abs_le.2 hp.2.1
        have h1 : x * (ξ / 4) ≤ |x| * (|ξ| / 4) := by
          have : x * (ξ / 4) ≤ |x * (ξ / 4)| := le_abs_self _
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
          exact this
        have h2 : y * ((3 / 4) * |ξ|) ≤ |y| * ((3 / 4) * |ξ|) :=
          mul_le_mul_of_nonneg_right (le_abs_self y) (by positivity)
        nlinarith [abs_nonneg x, abs_nonneg y]
      · exact le_top
    · rw [epsNormalSet_ex42G_zero le_rfl, mem_ofPred_eq]
      change |(3 / 4 : ℝ) * ξ| + -(3 / 4 : ℝ) * |ξ| ≤ 0
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    · apply WithLp.ofLp_injective 2
      ext <;> simp; ring

/-- Example 4.2: at $\varepsilon = 0$, the Theorem 4.2 formula yields $[-2, 2]$. -/
theorem theorem42_rhs_ex42_zero_exact :
    (⋂ (η > (0 : ℝ)), ⋃ (γ₁ ≥ 0) (γ₂ ≥ 0) (_ : γ₁ + γ₂ = η),
      {ξ : ℝ | WithLp.toLp 2 (ξ, 0) ∈
        epsSubdifferential ex42F γ₁ (WithLp.toLp 2 (0, 0)) +
          epsNormalSet (WithLp.toLp 2 '' setGraph ex42G) γ₂ (WithLp.toLp 2 (0, 0))}) =
      Icc (-2) 2 := by
  have h := theorem42_rhs_ex42_zero le_rfl
  simpa using h

end Example42

end Papers.arxiv_2410_04710

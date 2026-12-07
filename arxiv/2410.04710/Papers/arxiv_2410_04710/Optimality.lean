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

/-!
# Approximate Optimality Conditions in Nearly Convex Optimization (Section 3)

This module formalizes Section 3 ("Optimality conditions", lines 500–584) of
Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan, and Duong Thi Viet An (`arXiv:2410.04710v1`,
*Approximate optimality conditions and sensitivity analysis in nearly convex optimization*):

1. **$\varepsilon$-solutions** (`IsEpsSolution`, Definition 3.1): a point $\bar x \in S$ with
   $\varphi(\bar x) \in \mathbb{R}$ satisfying $\varphi(\bar x) \le \varphi(x) + \varepsilon$
   for all $x \in S$.
2. **Unconstrained optimality** (`isEpsSolution_univ_iff_zero_mem_epsSubdifferential`,
   Remark 3.1): $\bar x$ is an $\varepsilon$-solution on $S = E$ if and only if
   $0 \in \partial_\varepsilon \varphi(\bar x)$.
3. **Constrained optimality** (`isEpsSolution_iff_exists_epsSubdifferential_add_epsNormalSet`,
   Theorem 3.1): for proper nearly convex $\varphi$ and nearly convex $S$ satisfying
   $\mathrm{ri}(\mathrm{dom}\,\varphi) \cap \mathrm{ri}\,S \neq \emptyset$, $\bar x \in
   \mathrm{dom}\,\varphi \cap S$ is an $\varepsilon$-solution if and only if there exist
   $\varepsilon_1, \varepsilon_2 \ge 0$ with $\varepsilon_1 + \varepsilon_2 = \varepsilon$ and
   $0 \in \partial_{\varepsilon_1}\varphi(\bar x) + N_{\varepsilon_2}(\bar x; S)$.
4. **Parametric optimality** (`isEpsSolution_parametric_iff`, Theorem 3.2, with explicit slice
   near-convexity hypotheses on $f(\bar x, \cdot)$ and $G(\bar x)$) together with counterexamples
   (`counterexample_parametric_optimality_without_slice_nearConvexity` and
   `counterexample_parametric_optimality_without_slice_nearConvexity_pos`) demonstrating why joint
   near convexity of $f$ and $G$ alone does not guarantee near convexity of the slice $G(\bar x)$
   or the necessary optimality condition at $\varepsilon = 0$ or $\varepsilon = 1/2 > 0$.

## Source correspondence

Read against `main.tex` (`arXiv:2410.04710v1`, Section 3):

* Definition 3.1 (lines 507–513): `IsEpsSolution`, `isEpsSolution_iff`.
* Remark 3.1 (lines 514–516): `isEpsSolution_univ_iff_zero_mem_epsSubdifferential`.
* Theorem 3.1 (lines 519–536):
  `isEpsSolution_iff_zero_mem_epsSubdifferential_add_erealIndicator`,
  `isEpsSolution_iff_exists_epsSubdifferential_add_epsNormalSet`.
* Theorem 3.2 (eq. (19), lines 569–583): `isEpsSolution_parametric_iff`,
  `counterexample_parametric_optimality_without_slice_nearConvexity`,
  `counterexample_parametric_optimality_without_slice_nearConvexity_pos`.
-/

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

public section

noncomputable section

/-! ### Definition 3.1 and basic subdifferential characterizations -/

section BasicOptimality

/-- **Definition 3.1**: Given a function $\varphi : E \to \overline{\mathbb{R}}$, a constraint
set $S \subseteq E$, and $\varepsilon \in \mathbb{R}$, a point $\bar x \in S$ with
$\varphi(\bar x) \in \mathbb{R}$ is an *$\varepsilon$-solution* of minimizing $\varphi$ over $S$
if $\varphi(\bar x) \le \varphi(x) + \varepsilon$ for all $x \in S$. -/
def IsEpsSolution {E : Type*} (φ : E → EReal) (S : Set E) (ε : ℝ) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧ ∀ x ∈ S, φ x₀ ≤ φ x + (ε : EReal)

/-- Defining characterization of `IsEpsSolution φ S ε x₀`. -/
@[simp]
theorem isEpsSolution_iff {E : Type*} {φ : E → EReal} {S : Set E} {ε : ℝ} {x₀ : E} :
    IsEpsSolution φ S ε x₀ ↔
      x₀ ∈ S ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧ ∀ x ∈ S, φ x₀ ≤ φ x + (ε : EReal) :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper equivalence (line 529 of `main.tex`): $\bar x$ is an $\varepsilon$-solution of
minimizing $\varphi$ over $S$ if and only if
$0 \in \partial_\varepsilon(\varphi + \delta_S)(\bar x)$. -/
theorem isEpsSolution_iff_zero_mem_epsSubdifferential_add_erealIndicator
    {φ : E → EReal} (hbot : ∀ x, φ x ≠ ⊥) (S : Set E) (ε : ℝ) (x₀ : E) :
    IsEpsSolution φ S ε x₀ ↔
      (0 : E) ∈ epsSubdifferential (φ + TauCeti.erealIndicator S) ε x₀ := by
  rw [isEpsSolution_iff, mem_epsSubdifferential_iff]
  have hbot_ind : (φ + TauCeti.erealIndicator S) x₀ ≠ ⊥ := by
    rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨hbot x₀, TauCeti.erealIndicator_ne_bot S x₀⟩
  have htop_ind : (φ + TauCeti.erealIndicator S) x₀ ≠ ⊤ ↔ x₀ ∈ S ∧ φ x₀ ≠ ⊤ := by
    rw [Pi.add_apply]
    by_cases hx₀ : x₀ ∈ S
    · simp [hx₀]
    · simp [hx₀, EReal.add_top_of_ne_bot (hbot x₀)]
  rw [eq_true hbot_ind, htop_ind]
  simp only [true_and, inner_zero_left, zero_sub]
  constructor
  · rintro ⟨hx₀S, _, hφx₀_top, hopt⟩
    refine ⟨⟨hx₀S, hφx₀_top⟩, fun x ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, TauCeti.erealIndicator_of_mem hx₀S, add_zero]
    by_cases hxS : x ∈ S
    · rw [TauCeti.erealIndicator_of_mem hxS, add_zero]
      have hx := hopt x hxS
      cases hφx : φ x with
      | bot => exact absurd hφx (hbot x)
      | top => exact le_top
      | coe r =>
        rw [hφx] at hx
        rw [← EReal.coe_toReal hφx₀_top (hbot x₀), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hx ⊢
        linarith
    · simp [hxS, EReal.add_top_of_ne_bot (hbot x)]
  · rintro ⟨⟨hx₀S, hφx₀_top⟩, hsub⟩
    refine ⟨hx₀S, hbot x₀, hφx₀_top, fun x hxS ↦ ?_⟩
    have hx := hsub x
    rw [Pi.add_apply, Pi.add_apply, TauCeti.erealIndicator_of_mem hx₀S,
      TauCeti.erealIndicator_of_mem hxS, add_zero, add_zero] at hx
    cases hφx : φ x with
    | bot => exact absurd hφx (hbot x)
    | top => simp
    | coe r =>
      rw [hφx] at hx
      rw [← EReal.coe_toReal hφx₀_top (hbot x₀), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hx ⊢
      linarith

/-- **Remark 3.1**: A point $\bar x \in E$ is an $\varepsilon$-solution of the unconstrained
problem $\inf_{x \in E} \varphi(x)$ if and only if
$0 \in \partial_\varepsilon \varphi(\bar x)$. -/
theorem isEpsSolution_univ_iff_zero_mem_epsSubdifferential
    {φ : E → EReal} (hbot : ∀ x, φ x ≠ ⊥) (ε : ℝ) (x₀ : E) :
    IsEpsSolution φ univ ε x₀ ↔ (0 : E) ∈ epsSubdifferential φ ε x₀ := by
  rw [isEpsSolution_iff_zero_mem_epsSubdifferential_add_erealIndicator hbot univ ε x₀]
  have hsum : φ + TauCeti.erealIndicator (univ : Set E) = φ := by
    ext x
    simp
  rw [hsum]

end BasicOptimality

/-! ### Theorem 3.1 and Theorem 3.2 -/

section Theorem3_1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 3.1**: Let $\varphi : E \to \overline{\mathbb{R}}$ be a
proper nearly convex function, $S \subseteq E$ be a nearly convex set, and suppose that
$\mathrm{ri}(\mathrm{dom}\,\varphi) \cap \mathrm{ri}\,S \neq \emptyset$. Then
$\bar x \in \mathrm{dom}\,\varphi \cap S$ is an $\varepsilon$-solution of
$\inf_{x \in S} \varphi(x)$ if and only if there exist $\varepsilon_1, \varepsilon_2 \ge 0$
with $\varepsilon_1 + \varepsilon_2 = \varepsilon$ such that
$$ 0 \in \partial_{\varepsilon_1} \varphi(\bar x) + N_{\varepsilon_2}(\bar x; S). $$ -/
theorem isEpsSolution_iff_exists_epsSubdifferential_add_epsNormalSet
    {φ : E → EReal} (hbot : ∀ x, φ x ≠ ⊥)
    {S : Set E} (hφ : IsNearlyConvexFn φ) (hS : IsNearlyConvex S)
    (hri : (intrinsicInterior ℝ (effDom φ) ∩ intrinsicInterior ℝ S).Nonempty)
    (ε : ℝ) {x₀ : E} (hx₀ : x₀ ∈ effDom φ ∩ S) :
    IsEpsSolution φ S ε x₀ ↔
      ∃ ε₁ ≥ 0, ∃ ε₂ ≥ 0, ε₁ + ε₂ = ε ∧
        (0 : E) ∈ epsSubdifferential φ ε₁ x₀ + epsNormalSet S ε₂ x₀ := by
  have heff : effDom (TauCeti.erealIndicator S) = S := by
    ext x
    simp [mem_effDom_iff, TauCeti.erealIndicator_eq_top_iff]
  have hri_ind :
      (intrinsicInterior ℝ (effDom φ) ∩
        intrinsicInterior ℝ (effDom (TauCeti.erealIndicator S))).Nonempty := by
    rwa [heff]
  have hx₀_ind : x₀ ∈ effDom φ ∩ effDom (TauCeti.erealIndicator S) := by
    rwa [heff]
  have hsum := (epsSubdifferential_add_eq hbot (fun x ↦ TauCeti.erealIndicator_ne_bot S x)
    hφ ((isNearlyConvexFn_erealIndicator_iff S).2 hS) hri_ind ε hx₀_ind).2
  rw [isEpsSolution_iff_zero_mem_epsSubdifferential_add_erealIndicator hbot S ε x₀, hsum]
  simp only [mem_iUnion, exists_prop, epsNormalSet_eq_epsSubdifferential_erealIndicator]

end Theorem3_1

section Theorem3_2

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [AddCommGroup E] [Module ℝ E] in
/-- **Theorem 3.2 (eq. (19), with explicit slice near-convexity hypotheses)**:
Given $f : E \times F \to \overline{\mathbb{R}}$, a set-valued mapping $G : E \to \mathrm{Set}\,F$,
and $\bar x \in E$ such that $f(\bar x, \cdot)$ is proper and nearly convex, $G(\bar x)$ is
nearly convex, and $\mathrm{ri}(\mathrm{dom}\,f(\bar x, \cdot)) \cap \mathrm{ri}(G(\bar x))
\neq \emptyset$, a point $\bar y \in \mathrm{dom}\,f(\bar x, \cdot) \cap G(\bar x)$ is an
$\varepsilon$-solution of $\min \{ f(\bar x, y) \mid y \in G(\bar x) \}$ if and only if there
exist $\varepsilon_1, \varepsilon_2 \ge 0$ with $\varepsilon_1 + \varepsilon_2 = \varepsilon$
such that
$$ 0 \in \partial^y_{\varepsilon_1} f(\bar x, \bar y) + N_{\varepsilon_2}(\bar y; G(\bar x)). $$ -/
theorem isEpsSolution_parametric_iff
    {f : E × F → EReal} (hbot : ∀ p, f p ≠ ⊥)
    {G : E → Set F} (x₀ : E)
    (hfy : IsNearlyConvexFn (fun y ↦ f (x₀, y)))
    (hGy : IsNearlyConvex (G x₀))
    (hri : (intrinsicInterior ℝ (effDom (fun y ↦ f (x₀, y))) ∩
      intrinsicInterior ℝ (G x₀)).Nonempty)
    (ε : ℝ) {y₀ : F} (hy₀ : y₀ ∈ effDom (fun y ↦ f (x₀, y)) ∩ G x₀) :
    IsEpsSolution (fun y ↦ f (x₀, y)) (G x₀) ε y₀ ↔
      ∃ ε₁ ≥ 0, ∃ ε₂ ≥ 0, ε₁ + ε₂ = ε ∧
        (0 : F) ∈ epsSubdifferential (fun y ↦ f (x₀, y)) ε₁ y₀ +
          epsNormalSet (G x₀) ε₂ y₀ :=
  isEpsSolution_iff_exists_epsSubdifferential_add_epsNormalSet
    (fun y ↦ hbot (x₀, y)) hfy hGy hri ε hy₀

end Theorem3_2

/-! ### Counterexample without slice near convexity -/

section Counterexample

private lemma norm_sq_withLp_prod_real (q : WithLp 2 (ℝ × ℝ)) :
    ‖q‖ ^ 2 = (WithLp.ofLp q).1 ^ 2 + (WithLp.ofLp q).2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Counterexample showing that joint near convexity of $f : \mathbb{R} \times \mathbb{R}^2 \to
\overline{\mathbb{R}}$ and $G : \mathbb{R} \to \mathrm{Set}\,\mathbb{R}^2$ together with the
relative interior qualification $\mathrm{ri}(\mathrm{dom}\,f(0, \cdot)) \cap \mathrm{ri}(G(0))
\neq \emptyset$ does not imply the necessary optimality condition of Theorem 3.2 at
$\varepsilon = 0$ when the slice $G(0)$ fails to be nearly convex. -/
theorem counterexample_parametric_optimality_without_slice_nearConvexity :
    let G : ℝ → Set (WithLp 2 (ℝ × ℝ)) := fun x ↦
      if 0 < x then Metric.ball (WithLp.toLp 2 ((3 : ℝ), (0 : ℝ))) 4
      else if x = 0 then
        {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} ∪ Metric.ball (WithLp.toLp 2 ((3 : ℝ), (0 : ℝ))) (1 / 2)
      else ∅
    let f : ℝ × WithLp 2 (ℝ × ℝ) → EReal := fun p ↦
      ((((WithLp.ofLp p.2).1 - 1) ^ 2 + (WithLp.ofLp p.2).2 ^ 2 : ℝ) : EReal)
    IsNearlyConvexFn f ∧
      IsNearlyConvexSetMap G ∧
      (intrinsicInterior ℝ (effDom (fun y ↦ f (0, y))) ∩ intrinsicInterior ℝ (G 0)).Nonempty ∧
      IsEpsSolution (fun y ↦ f (0, y)) (G 0) 0 (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∧
      ¬ ∃ ε₁ ≥ 0, ∃ ε₂ ≥ 0, ε₁ + ε₂ = 0 ∧
        (0 : WithLp 2 (ℝ × ℝ)) ∈
          epsSubdifferential (fun y ↦ f (0, y)) ε₁ (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) +
            epsNormalSet (G 0) ε₂ (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
  intro G f
  let y₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
  let c₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((3 : ℝ), (0 : ℝ))
  have hG0 : G 0 = {y₀} ∪ Metric.ball c₀ (1 / 2) := by
    simp [G, y₀, c₀]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) `f` is convex on `ℝ × WithLp 2 (ℝ × ℝ)`, hence `IsNearlyConvexFn f`.
    refine isNearlyConvexFn_of_convex_epigraph ?_
    rintro ⟨p₁, r₁⟩ hr₁ ⟨p₂, r₂⟩ hr₂ a b ha hb hab
    simp only [mem_epigraph_iff, f, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    set x₁ := (WithLp.ofLp p₁.2).1
    set z₁ := (WithLp.ofLp p₁.2).2
    set x₂ := (WithLp.ofLp p₂.2).1
    set z₂ := (WithLp.ofLp p₂.2).2
    have hx_comb : (WithLp.ofLp (a • p₁ + b • p₂).2).1 - 1 =
        a * (x₁ - 1) + b * (x₂ - 1) := by
      have h1 : (WithLp.ofLp (a • p₁ + b • p₂).2).1 = a * x₁ + b * x₂ := rfl
      rw [h1]
      linear_combination hab
    have hz_comb : (WithLp.ofLp (a • p₁ + b • p₂).2).2 = a * z₁ + b * z₂ := rfl
    change ((WithLp.ofLp (a • p₁ + b • p₂).2).1 - 1) ^ 2 +
      (WithLp.ofLp (a • p₁ + b • p₂).2).2 ^ 2 ≤ a * r₁ + b * r₂
    rw [hx_comb, hz_comb]
    have hb_eq : b = 1 - a := by linarith
    have hsq_x : (a * (x₁ - 1) + b * (x₂ - 1)) ^ 2 ≤
        a * (x₁ - 1) ^ 2 + b * (x₂ - 1) ^ 2 := by
      have hnonneg : 0 ≤ a * (1 - a) * ((x₁ - 1) - (x₂ - 1)) ^ 2 := by
        have h1a : 0 ≤ 1 - a := by linarith
        positivity
      rw [hb_eq]
      nlinarith
    have hsq_z : (a * z₁ + b * z₂) ^ 2 ≤ a * z₁ ^ 2 + b * z₂ ^ 2 := by
      have hnonneg : 0 ≤ a * (1 - a) * (z₁ - z₂) ^ 2 := by
        have h1a : 0 ≤ 1 - a := by linarith
        positivity
      rw [hb_eq]
      nlinarith
    have hlin : a * ((x₁ - 1) ^ 2 + z₁ ^ 2) + b * ((x₂ - 1) ^ 2 + z₂ ^ 2) ≤
        a * r₁ + b * r₂ := by
      nlinarith
    linarith
  · -- (b) `G` is nearly convex with convex core `C = Ioi 0 ×ˢ Metric.ball c₀ 4`.
    rw [isNearlyConvexSetMap_iff, isNearlyConvex_iff]
    let C : Set (ℝ × WithLp 2 (ℝ × ℝ)) := Ioi (0 : ℝ) ×ˢ Metric.ball c₀ 4
    refine ⟨C, (convex_Ioi (0 : ℝ)).prod (convex_ball c₀ 4), ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_Ioi] at hx
      rw [mem_setGraph_iff]
      dsimp only [G]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      exact hy
    · rintro ⟨x, y⟩ hy
      rw [mem_setGraph_iff] at hy
      by_cases hxpos : 0 < x
      · have hyball : y ∈ Metric.ball c₀ 4 := by
          simpa [G, c₀, hxpos] using hy
        exact subset_closure ⟨hxpos, hyball⟩
      · by_cases hx0 : x = 0
        · subst hx0
          rw [hG0] at hy
          have hyball4 : y ∈ Metric.ball c₀ 4 := by
            rcases hy with rfl | hyhalf
            · rw [Metric.mem_ball, dist_eq_norm]
              have hsq : ‖y₀ - c₀‖ ^ 2 = 9 := by
                rw [norm_sq_withLp_prod_real]
                norm_num [y₀, c₀]
              nlinarith [norm_nonneg (y₀ - c₀)]
            · exact Metric.ball_subset_ball (by norm_num) hyhalf
          rw [Metric.mem_closure_iff]
          intro ε hε
          let δ := min (1 : ℝ) (ε / 2)
          have hδpos : 0 < δ := lt_min zero_lt_one (half_pos hε)
          refine ⟨(δ, y), ⟨hδpos, hyball4⟩, ?_⟩
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, zero_sub,
            abs_neg, abs_of_pos hδpos]
          exact (min_le_right _ _).trans_lt (half_lt_self hε)
        · simp [G, hxpos, hx0] at hy
  · -- (c) `c₀ ∈ ri (dom f(0, ·)) ∩ ri (G 0)`.
    have hdom : effDom (fun y ↦ f (0, y)) = univ := by
      ext y
      simp only [mem_effDom_iff, mem_univ, f, ne_eq, EReal.coe_ne_top, not_false_eq_true]
    have hc₀_dom : c₀ ∈ intrinsicInterior ℝ (effDom (fun y ↦ f (0, y))) := by
      rw [hdom, TauCeti.intrinsicInterior_univ]
      trivial
    have hc₀_G0 : c₀ ∈ intrinsicInterior ℝ (G 0) := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ (G 0) (hG0 ▸ Or.inr (Metric.mem_ball_self (by norm_num))), ?_⟩
      refine Filter.Eventually.mono
        (Metric.ball_mem_nhds c₀ (show (0 : ℝ) < 1 / 2 by norm_num)) fun y hy _ ↦ ?_
      rw [hG0]
      exact Or.inr hy
    exact ⟨c₀, hc₀_dom, hc₀_G0⟩
  · -- (d) `y₀ = (0, 0)` is a `0`-solution of `f(0, ·)` over `G 0`.
    change IsEpsSolution (fun y ↦ f (0, y)) (G 0) 0 y₀
    rw [isEpsSolution_iff]
    have hfy₀ : f (0, y₀) = ((1 : ℝ) : EReal) := by
      simp [f, y₀]
    rw [hfy₀]
    refine ⟨hG0 ▸ Or.inl rfl, EReal.coe_ne_bot 1, EReal.coe_ne_top 1, fun y hy ↦ ?_⟩
    rw [hG0] at hy
    rcases hy with rfl | hyball
    · simp [hfy₀]
    · rw [Metric.mem_ball, dist_eq_norm] at hyball
      have hsq : ‖y - c₀‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (y - c₀)]
      rw [norm_sq_withLp_prod_real] at hsq
      have hsub_y : (WithLp.ofLp (y - c₀)).1 = (WithLp.ofLp y).1 - 3 := rfl
      rw [hsub_y] at hsq
      have hy1_gt : 5 / 2 < (WithLp.ofLp y).1 := by
        nlinarith [sq_nonneg (WithLp.ofLp (y - c₀)).2, sq_nonneg ((WithLp.ofLp y).1 - 5 / 2)]
      have hval_ge : (1 : ℝ) ≤ ((WithLp.ofLp y).1 - 1) ^ 2 + (WithLp.ofLp y).2 ^ 2 := by
        nlinarith [sq_nonneg (WithLp.ofLp y).2, sq_nonneg ((WithLp.ofLp y).1 - 5 / 2)]
      dsimp only [f]
      rw [← EReal.coe_add, add_zero, EReal.coe_le_coe_iff]
      exact hval_ge
  · -- (e) Failure of `0 ∈ ∂_{ε₁} f(0, ·)(y₀) + N_{ε₂}(y₀; G 0)` at `ε = 0`.
    rintro ⟨ε₁, hε₁, ε₂, hε₂, hε_sum, hmem_sum⟩
    have hε₁_eq : ε₁ = 0 := by linarith
    have hε₂_eq : ε₂ = 0 := by linarith
    subst hε₁_eq hε₂_eq
    rcases Set.mem_add.1 hmem_sum with ⟨u, hu, v, hv, huv⟩
    rw [mem_epsSubdifferential_iff] at hu
    rw [mem_epsNormalSet_iff] at hv
    have hfy₀ : f (0, y₀) = (1 : EReal) := by
      simp [f, y₀]
    set u₁ : ℝ := (WithLp.ofLp u).1
    set u₂ : ℝ := (WithLp.ofLp u).2
    have hu_ineq (y : WithLp 2 (ℝ × ℝ)) :
        u₁ * (WithLp.ofLp y).1 + u₂ * (WithLp.ofLp y).2 ≤
          ((WithLp.ofLp y).1 - 1) ^ 2 + (WithLp.ofLp y).2 ^ 2 - 1 := by
      have h1 := hu.2.2 y
      rw [hfy₀] at h1
      simp only [f, sub_zero, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      have hinner : inner ℝ u (y - y₀) =
          u₁ * (WithLp.ofLp y).1 + u₂ * (WithLp.ofLp y).2 := by
        rw [WithLp.prod_inner_apply]
        have hy1 : (WithLp.ofLp (y - y₀)).1 = (WithLp.ofLp y).1 := sub_zero _
        have hy2 : (WithLp.ofLp (y - y₀)).2 = (WithLp.ofLp y).2 := sub_zero _
        rw [hy1, hy2]
        simp [u₁, u₂, RCLike.inner_apply, mul_comm]
      linarith
    have hu₁_eq : u₁ = -2 := by
      have h1 := hu_ineq (WithLp.toLp 2 ((u₁ + 2) / 2, 0))
      dsimp only at h1
      nlinarith [sq_nonneg (u₁ + 2)]
    have hu₂_eq : u₂ = 0 := by
      have h2 := hu_ineq (WithLp.toLp 2 (0, u₂ / 2))
      dsimp only at h2
      nlinarith [sq_nonneg u₂]
    have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
    have hc₀_mem : c₀ ∈ G 0 := hG0 ▸ Or.inr (Metric.mem_ball_self (by norm_num))
    have hvc₀ := hv.2 c₀ hc₀_mem
    have hinner_v : inner ℝ v (c₀ - y₀) = 6 := by
      rw [hv_eq, inner_neg_left, WithLp.prod_inner_apply]
      have hc1 : (WithLp.ofLp (c₀ - y₀)).1 = 3 := sub_zero 3
      have hc2 : (WithLp.ofLp (c₀ - y₀)).2 = 0 := sub_zero 0
      rw [hc1, hc2]
      simp only [RCLike.inner_apply, conj_trivial]
      change -(3 * u₁ + 0 * u₂) = 6
      linarith
    linarith

/-- Positive-$\varepsilon$ strengthening of
`counterexample_parametric_optimality_without_slice_nearConvexity`: even at $\varepsilon = 1/2 > 0$
(matching Definition 3.1's $\varepsilon > 0$ convention), with $G$ proper and $f(0, \cdot)$
bounded from below on $G(0)$, joint near convexity of $f$ and $G$ together with
$\mathrm{ri}(\mathrm{dom}\,f(0, \cdot)) \cap \mathrm{ri}(G(0)) \neq \emptyset$ does not imply
the necessary optimality condition of Theorem 3.2 without slice near convexity of $G(0)$. -/
theorem counterexample_parametric_optimality_without_slice_nearConvexity_pos :
    let G : ℝ → Set (WithLp 2 (ℝ × ℝ)) := fun x ↦
      if 0 < x then Metric.ball (WithLp.toLp 2 ((3 : ℝ), (0 : ℝ))) 4
      else if x = 0 then
        {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} ∪ Metric.ball (WithLp.toLp 2 ((3 : ℝ), (0 : ℝ))) (1 / 2)
      else ∅
    let f : ℝ × WithLp 2 (ℝ × ℝ) → EReal := fun p ↦
      ((((WithLp.ofLp p.2).1 - 1) ^ 2 + (WithLp.ofLp p.2).2 ^ 2 : ℝ) : EReal)
    IsNearlyConvexFn f ∧
      IsNearlyConvexSetMap G ∧
      IsProperSetMap G ∧
      (∀ y ∈ G 0, ((0 : ℝ) : EReal) ≤ f (0, y)) ∧
      (intrinsicInterior ℝ (effDom (fun y ↦ f (0, y))) ∩ intrinsicInterior ℝ (G 0)).Nonempty ∧
      IsEpsSolution (fun y ↦ f (0, y)) (G 0) (1 / 2) (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∧
      ¬ ∃ ε₁ ≥ 0, ∃ ε₂ ≥ 0, ε₁ + ε₂ = (1 / 2 : ℝ) ∧
        (0 : WithLp 2 (ℝ × ℝ)) ∈
          epsSubdifferential (fun y ↦ f (0, y)) ε₁ (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) +
            epsNormalSet (G 0) ε₂ (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
  intro G f
  let y₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
  let c₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((3 : ℝ), (0 : ℝ))
  obtain ⟨hf, hG, hri, hsol0, _⟩ :=
    counterexample_parametric_optimality_without_slice_nearConvexity
  have hG0 : G 0 = {y₀} ∪ Metric.ball c₀ (1 / 2) := by
    simp [G, y₀, c₀]
  refine ⟨hf, hG, ?_, ?_, hri, ?_, ?_⟩
  · exact isProperSetMap_iff.2 ⟨0, mem_setDom_iff.2 ⟨y₀, hG0 ▸ Or.inl rfl⟩⟩
  · intro y _
    exact EReal.coe_le_coe_iff.2 (by positivity)
  · rcases hsol0 with ⟨hy₀G, hbot, htop, hle⟩
    refine ⟨hy₀G, hbot, htop, fun y hy ↦ (hle y hy).trans ?_⟩
    dsimp only [f]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · rintro ⟨ε₁, hε₁, ε₂, hε₂, hε_sum, hmem_sum⟩
    rcases Set.mem_add.1 hmem_sum with ⟨u, hu, v, hv, huv⟩
    rw [mem_epsSubdifferential_iff] at hu
    rw [mem_epsNormalSet_iff] at hv
    have hfy₀ : f (0, y₀) = (1 : EReal) := by
      simp [f, y₀]
    set u₁ : ℝ := (WithLp.ofLp u).1
    set u₂ : ℝ := (WithLp.ofLp u).2
    have hu_ineq (y : WithLp 2 (ℝ × ℝ)) :
        u₁ * (WithLp.ofLp y).1 + u₂ * (WithLp.ofLp y).2 - ε₁ ≤
          ((WithLp.ofLp y).1 - 1) ^ 2 + (WithLp.ofLp y).2 ^ 2 - 1 := by
      have h1 := hu.2.2 y
      rw [hfy₀] at h1
      simp only [f, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      have hinner : inner ℝ u (y - y₀) =
          u₁ * (WithLp.ofLp y).1 + u₂ * (WithLp.ofLp y).2 := by
        rw [WithLp.prod_inner_apply]
        have hy1 : (WithLp.ofLp (y - y₀)).1 = (WithLp.ofLp y).1 := sub_zero _
        have hy2 : (WithLp.ofLp (y - y₀)).2 = (WithLp.ofLp y).2 := sub_zero _
        rw [hy1, hy2]
        simp [u₁, u₂, RCLike.inner_apply, mul_comm]
      linarith
    have hu₁_sq : (u₁ + 2) ^ 2 ≤ 4 * ε₁ := by
      have h1 := hu_ineq (WithLp.toLp 2 ((u₁ + 2) / 2, 0))
      dsimp only at h1
      linarith
    have hu₁_lt : u₁ < -(1 / 2 : ℝ) := by
      have hsq : (u₁ + 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
    have hc₀_mem : c₀ ∈ G 0 := hG0 ▸ Or.inr (Metric.mem_ball_self (by norm_num))
    have hvc₀ := hv.2 c₀ hc₀_mem
    have hinner_v : inner ℝ v (c₀ - y₀) = -3 * u₁ := by
      rw [hv_eq, inner_neg_left, WithLp.prod_inner_apply]
      have hc1 : (WithLp.ofLp (c₀ - y₀)).1 = 3 := sub_zero 3
      have hc2 : (WithLp.ofLp (c₀ - y₀)).2 = 0 := sub_zero 0
      rw [hc1, hc2]
      simp only [RCLike.inner_apply, conj_trivial]
      change -(3 * u₁ + 0 * u₂) = -3 * u₁
      ring
    linarith

end Counterexample

end

end

end Papers.arxiv_2410_04710

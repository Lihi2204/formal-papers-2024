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
# Sensitivity Analysis in Nearly Convex Optimization (Section 4)

This module formalizes Section 4 (*Sensitivity Analysis*, lines 591–815) of
Tuyen, Jiao, Quan, and An (`arXiv:2410.04710v1`), under standard Lean axioms:

1. **Unconstrained parametric nearly convex optimization** (Subsection 4.1):
   * `unconstrainedValue`, `unconstrainedSolSet`, and `unconstrainedApproxSolSet` — the optimal
     value function $m(x) = \inf_{y} f(x, y)$, exact solution set $S(\bar x)$, and
     $\eta$-approximate solution set $S_\eta(\bar x)$;
   * `isNearlyConvexFn_unconstrainedValue` (Proposition 4.1) — preservation of near convexity
     under parametric infimization;
   * `epsSubdifferential_unconstrainedValue_eq`, `subdifferential_unconstrainedValue_eq`, and
     `epsSubdifferential_unconstrainedValue_eq_of_mem_solSet` (Theorem 4.1) — exact formulas for
     $\partial_\varepsilon m(\bar x)$ and $\partial m(\bar x)$ in terms of approximate and exact
     solutions.
2. **Constrained parametric nearly convex optimization under inclusion constraints**
   (Subsection 4.2):
   * `constrainedValue`, `constrainedSolSet`, and `constrainedApproxSolSet` — the constrained
     optimal value function $m(x) = \inf_{y \in G(x)} f(x, y)$, solution map $S(\bar x)$, and
     $\eta$-approximate solution set $S_\eta(\bar x)$;
   * `isNearlyConvexFn_constrainedValue` (Proposition 4.2) — near convexity of $m$ under
     $\mathrm{ri}(\mathrm{dom}\, f) \cap \mathrm{ri}(\mathrm{gph}\, G) \ne \emptyset$;
   * `epsSubdifferential_constrainedValue_eq` (Theorem 4.2) — sensitivity formula for
     $\partial_\varepsilon m(\bar x)$ in terms of $\partial_{\gamma_1} f(\bar x, y)$ and
     $N_{\gamma_2}((\bar x, y); \mathrm{gph}\, G)$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

/-! ### Subsection 4.1: Unconstrained parametric nearly convex optimization -/

section UnconstrainedSensitivity

/-- The parametric unconstrained optimal value function
$m(x) := \inf \{f(x, y) \mid y \in F\}$. -/
def unconstrainedValue {E F : Type*} (f : E × F → EReal) (x : E) : EReal :=
  ⨅ y : F, f (x, y)

/-- Unapplied function equality defining `unconstrainedValue`. -/
theorem unconstrainedValue_def {E F : Type*} (f : E × F → EReal) :
    unconstrainedValue f = fun x ↦ ⨅ y : F, f (x, y) := by
  rfl

/-- Evaluation of `unconstrainedValue f` at `x`. -/
@[simp]
theorem unconstrainedValue_apply {E F : Type*} (f : E × F → EReal) (x : E) :
    unconstrainedValue f x = ⨅ y : F, f (x, y) := by
  rfl

/-- The exact solution set $S(\bar x) := \{y \in F \mid m(\bar x) = f(\bar x, y)\}$ of the
unconstrained parametric problem. -/
def unconstrainedSolSet {E F : Type*} (f : E × F → EReal) (x₀ : E) : Set F :=
  {y | unconstrainedValue f x₀ = f (x₀, y)}

/-- Defining membership in `unconstrainedSolSet f x₀`. -/
@[simp]
theorem mem_unconstrainedSolSet_iff {E F : Type*} {f : E × F → EReal} {x₀ : E} {y : F} :
    y ∈ unconstrainedSolSet f x₀ ↔ unconstrainedValue f x₀ = f (x₀, y) :=
  Iff.rfl

/-- The $\eta$-approximate solution set
$S_\eta(\bar x) := \{y \in F \mid f(\bar x, y) \le m(\bar x) + \eta\}$ of the unconstrained
parametric problem. -/
def unconstrainedApproxSolSet {E F : Type*} (f : E × F → EReal) (η : ℝ) (x₀ : E) : Set F :=
  {y | f (x₀, y) ≤ unconstrainedValue f x₀ + (η : EReal)}

/-- Defining membership in `unconstrainedApproxSolSet f η x₀`. -/
@[simp]
theorem mem_unconstrainedApproxSolSet_iff {E F : Type*} {f : E × F → EReal} {η : ℝ}
    {x₀ : E} {y : F} :
    y ∈ unconstrainedApproxSolSet f η x₀ ↔ f (x₀, y) ≤ unconstrainedValue f x₀ + (η : EReal) :=
  Iff.rfl

/-- Every exact solution belongs to `unconstrainedApproxSolSet f η x₀` whenever `0 ≤ η`. -/
theorem unconstrainedSolSet_subset_unconstrainedApproxSolSet {E F : Type*}
    (f : E × F → EReal) {η : ℝ} (hη : 0 ≤ η) (x₀ : E) :
    unconstrainedSolSet f x₀ ⊆ unconstrainedApproxSolSet f η x₀ := by
  intro y hy
  rw [mem_unconstrainedApproxSolSet_iff, ← mem_unconstrainedSolSet_iff.1 hy]
  cases hm : unconstrainedValue f x₀ with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  | top => simp

/-- When `unconstrainedValue f x₀` is finite and `η > 0`, the approximate solution set
`unconstrainedApproxSolSet f η x₀` is nonempty. -/
theorem unconstrainedApproxSolSet_nonempty {E F : Type*} {f : E × F → EReal} {x₀ : E}
    (hm_bot : unconstrainedValue f x₀ ≠ ⊥) (hm_top : unconstrainedValue f x₀ ≠ ⊤)
    {η : ℝ} (hη : 0 < η) :
    (unconstrainedApproxSolSet f η x₀).Nonempty := by
  have hlt : (⨅ y : F, f (x₀, y)) < unconstrainedValue f x₀ + (η : EReal) := by
    rw [← unconstrainedValue_apply, ← EReal.coe_toReal hm_top hm_bot, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
  exact ⟨y, hy.le⟩

/-- **Proposition 4.1**: If $f : E \times F \to \overline{\mathbb{R}}$ is nearly convex, then
the parametric optimal value function $m(x) = \inf_{y} f(x, y)$ is nearly convex. -/
theorem isNearlyConvexFn_unconstrainedValue {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × F → EReal} (hf : IsNearlyConvexFn f) :
    IsNearlyConvexFn (unconstrainedValue f) :=
  hf.isNearlyConvexFn_iInf

/-- **Theorem 4.1 (eq. (22))**: Sensitivity formula for the
$\varepsilon$-subdifferential of the unconstrained optimal value function $m(x) = \inf_y f(x, y)$
at a point $\bar x$ where $m(\bar x)$ is finite. -/
theorem epsSubdifferential_unconstrainedValue_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × F → EReal} {x₀ : E}
    (hm_bot : unconstrainedValue f x₀ ≠ ⊥) (hm_top : unconstrainedValue f x₀ ≠ ⊤)
    (ε : ℝ) :
    epsSubdifferential (unconstrainedValue f) ε x₀ =
      ⋂ (η > (0 : ℝ)) (y ∈ unconstrainedApproxSolSet f η x₀),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
            (ε + η) (WithLp.toLp 2 (x₀, y))} ∧
    epsSubdifferential (unconstrainedValue f) ε x₀ =
      ⋂ (η > (0 : ℝ)), ⋃ (y : F),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
            (ε + η) (WithLp.toLp 2 (x₀, y))} := by
  let fL2 : WithLp 2 (E × F) → EReal := fun p ↦ f (WithLp.ofLp p)
  set m₀ := (unconstrainedValue f x₀).toReal
  have hm₀ : (m₀ : EReal) = unconstrainedValue f x₀ := EReal.coe_toReal hm_top hm_bot
  have hL_sub_M : epsSubdifferential (unconstrainedValue f) ε x₀ ⊆
      ⋂ (η > (0 : ℝ)) (y ∈ unconstrainedApproxSolSet f η x₀),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential fL2 (ε + η) (WithLp.toLp 2 (x₀, y))} := by
    intro ξ hξ
    simp only [mem_iInter, mem_ofPred_eq]
    intro η _ y hy
    have hle_m : unconstrainedValue f x₀ ≤ f (x₀, y) := iInf_le (fun y' ↦ f (x₀, y')) y
    have hfy_bot : f (x₀, y) ≠ ⊥ := fun hbot ↦ hm_bot (le_bot_iff.1 (hbot ▸ hle_m))
    have hfy_top : f (x₀, y) ≠ ⊤ := by
      have hy' := mem_unconstrainedApproxSolSet_iff.1 hy
      rw [← hm₀, ← EReal.coe_add] at hy'
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hy'
    set r₀ := (f (x₀, y)).toReal
    have hr₀ : (r₀ : EReal) = f (x₀, y) := EReal.coe_toReal hfy_top hfy_bot
    have hr₀_le : r₀ ≤ m₀ + η := by
      have hy' := mem_unconstrainedApproxSolSet_iff.1 hy
      rw [← hr₀, ← hm₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
      exact hy'
    refine mem_epsSubdifferential_iff.2 ⟨hfy_bot, hfy_top, fun p ↦ ?_⟩
    obtain ⟨⟨x, y'⟩, rfl⟩ : ∃ q : E × F, WithLp.toLp 2 q = p :=
      ⟨WithLp.ofLp p, WithLp.toLp_ofLp 2 p⟩
    have hinner : inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
        (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) = inner ℝ ξ (x - x₀) := by
      rw [← WithLp.toLp_sub, WithLp.prod_inner_apply]
      simp
    change f (x₀, y) + ((inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
      (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) - (ε + η) : ℝ) : EReal) ≤ f (x, y')
    rw [hinner]
    cases hfxy : f (x, y') with
    | top => simp
    | bot =>
      have hmx_bot : unconstrainedValue f x = ⊥ :=
        le_bot_iff.1 (hfxy ▸ iInf_le (fun z ↦ f (x, z)) y')
      have hsub_x := (mem_epsSubdifferential_iff.1 hξ).2.2 x
      rw [hmx_bot, le_bot_iff, EReal.add_eq_bot_iff] at hsub_x
      exact (hsub_x.elim hm_bot (EReal.coe_ne_bot _)).elim
    | coe r =>
      have hmx_le : unconstrainedValue f x ≤ (r : EReal) :=
        hfxy ▸ iInf_le (fun z ↦ f (x, z)) y'
      have hmx_bot : unconstrainedValue f x ≠ ⊥ := by
        intro hbot
        have hsub_x := (mem_epsSubdifferential_iff.1 hξ).2.2 x
        rw [hbot, le_bot_iff, EReal.add_eq_bot_iff] at hsub_x
        exact hsub_x.elim hm_bot (EReal.coe_ne_bot _)
      have hmx_top : unconstrainedValue f x ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top r) hmx_le
      set mx := (unconstrainedValue f x).toReal
      have hmx : (mx : EReal) = unconstrainedValue f x := EReal.coe_toReal hmx_top hmx_bot
      have hsub_x := (mem_epsSubdifferential_iff.1 hξ).2.2 x
      rw [← hm₀, ← hmx, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_x
      rw [← hmx, EReal.coe_le_coe_iff] at hmx_le
      rw [← hr₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hM_sub_R :
      (⋂ (η > (0 : ℝ)) (y ∈ unconstrainedApproxSolSet f η x₀),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential fL2 (ε + η) (WithLp.toLp 2 (x₀, y))}) ⊆
      (⋂ (η > (0 : ℝ)), ⋃ (y : F),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential fL2 (ε + η) (WithLp.toLp 2 (x₀, y))}) := by
    intro ξ hξ
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at hξ ⊢
    intro η hη
    obtain ⟨y, hy⟩ := unconstrainedApproxSolSet_nonempty hm_bot hm_top hη
    exact ⟨y, hξ η hη y hy⟩
  have hR_sub_L :
      (⋂ (η > (0 : ℝ)), ⋃ (y : F),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential fL2 (ε + η) (WithLp.toLp 2 (x₀, y))}) ⊆
      epsSubdifferential (unconstrainedValue f) ε x₀ := by
    intro ξ hξ
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at hξ
    refine mem_epsSubdifferential_iff.2 ⟨hm_bot, hm_top, fun x ↦ ?_⟩
    rw [unconstrainedValue_apply]
    refine le_iInf fun y' ↦ ?_
    rw [← unconstrainedValue_apply]
    cases hfxy : f (x, y') with
    | top => simp
    | bot =>
      obtain ⟨y, hy⟩ := hξ 1 zero_lt_one
      have hsub := (mem_epsSubdifferential_iff.1 hy).2.2 (WithLp.toLp 2 (x, y'))
      change f (x₀, y) + ((inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
        (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) - (ε + 1) : ℝ) : EReal) ≤ f (x, y')
        at hsub
      rw [hfxy, le_bot_iff, EReal.add_eq_bot_iff] at hsub
      exact (hsub.elim (mem_epsSubdifferential_iff.1 hy).1 (EReal.coe_ne_bot _)).elim
    | coe r =>
      rw [← hm₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨y, hy⟩ := hξ η hη
      have hhy := mem_epsSubdifferential_iff.1 hy
      have hfy_bot : f (x₀, y) ≠ ⊥ := hhy.1
      have hfy_top : f (x₀, y) ≠ ⊤ := hhy.2.1
      set r₀ := (f (x₀, y)).toReal
      have hr₀ : (r₀ : EReal) = f (x₀, y) := EReal.coe_toReal hfy_top hfy_bot
      have hm₀_le : m₀ ≤ r₀ := by
        have hle : unconstrainedValue f x₀ ≤ f (x₀, y) := iInf_le (fun z ↦ f (x₀, z)) y
        rw [← hm₀, ← hr₀, EReal.coe_le_coe_iff] at hle
        exact hle
      have hsub := hhy.2.2 (WithLp.toLp 2 (x, y'))
      have hinner : inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
          (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) = inner ℝ ξ (x - x₀) := by
        rw [← WithLp.toLp_sub, WithLp.prod_inner_apply]
        simp
      change f (x₀, y) + ((inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
        (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) - (ε + η) : ℝ) : EReal) ≤ f (x, y')
        at hsub
      rw [hinner, hfxy, ← hr₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      linarith
  exact ⟨subset_antisymm hL_sub_M (hM_sub_R.trans hR_sub_L),
    subset_antisymm (hL_sub_M.trans hM_sub_R) hR_sub_L⟩

/-- **Theorem 4.1 (eq. (23))**: Exact subdifferential formula for the unconstrained optimal
value function $m(x) = \inf_y f(x, y)$ obtained by specializing at $\varepsilon = 0$. -/
theorem subdifferential_unconstrainedValue_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × F → EReal} {x₀ : E}
    (hm_bot : unconstrainedValue f x₀ ≠ ⊥) (hm_top : unconstrainedValue f x₀ ≠ ⊤) :
    TauCeti.subdifferential (innerₗ E) (unconstrainedValue f) x₀ =
      ⋂ (η > (0 : ℝ)) (y ∈ unconstrainedApproxSolSet f η x₀),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
            η (WithLp.toLp 2 (x₀, y))} ∧
    TauCeti.subdifferential (innerₗ E) (unconstrainedValue f) x₀ =
      ⋂ (η > (0 : ℝ)), ⋃ (y : F),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
            η (WithLp.toLp 2 (x₀, y))} := by
  have h := epsSubdifferential_unconstrainedValue_eq hm_bot hm_top 0
  rw [epsSubdifferential_zero_eq_subdifferential] at h
  simpa only [zero_add] using h

/-- **Theorem 4.1 (eq. (24))**: Exact multiplier characterization when the solution set
$S(\bar x)$ is nonempty: for every $y \in S(\bar x)$ and $\varepsilon \in \mathbb{R}$,
$\partial_\varepsilon m(\bar x) =
  \{\xi \in E \mid (\xi, 0) \in \partial_\varepsilon f(\bar x, y)\}$. -/
theorem epsSubdifferential_unconstrainedValue_eq_of_mem_solSet {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × F → EReal} {x₀ : E} {y : F} (hy : y ∈ unconstrainedSolSet f x₀) (ε : ℝ) :
    epsSubdifferential (unconstrainedValue f) ε x₀ =
      {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
        epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
          ε (WithLp.toLp 2 (x₀, y))} := by
  have hy_eq : unconstrainedValue f x₀ = f (x₀, y) := mem_unconstrainedSolSet_iff.1 hy
  ext ξ
  simp only [mem_epsSubdifferential_iff, mem_ofPred_eq, hy_eq, unconstrainedValue_apply,
    le_iInf_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h p
    obtain ⟨⟨x, y'⟩, rfl⟩ : ∃ q : E × F, WithLp.toLp 2 q = p :=
      ⟨WithLp.ofLp p, WithLp.toLp_ofLp 2 p⟩
    have hinner : inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
        (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) = inner ℝ ξ (x - x₀) := by
      rw [← WithLp.toLp_sub, WithLp.prod_inner_apply]
      simp
    rw [hinner]
    exact h x y'
  · intro h x y'
    have hp := h (WithLp.toLp 2 (x, y'))
    have hinner : inner ℝ (WithLp.toLp 2 (ξ, (0 : F)))
        (WithLp.toLp 2 (x, y') - WithLp.toLp 2 (x₀, y)) = inner ℝ ξ (x - x₀) := by
      rw [← WithLp.toLp_sub, WithLp.prod_inner_apply]
      simp
    rwa [hinner] at hp

end UnconstrainedSensitivity

/-! ### Subsection 4.2: Constrained parametric nearly convex optimization -/

section ConstrainedSensitivity

/-- The parametric constrained optimal value function
$m(x) := \inf \{f(x, y) \mid y \in G(x)\}$ (eq. (34)). -/
def constrainedValue {E F : Type*} (f : E × F → EReal) (G : E → Set F) (x : E) : EReal :=
  ⨅ y ∈ G x, f (x, y)

/-- Unapplied function equality defining `constrainedValue`. -/
theorem constrainedValue_def {E F : Type*} (f : E × F → EReal) (G : E → Set F) :
    constrainedValue f G = fun x ↦ ⨅ y ∈ G x, f (x, y) := by
  rfl

/-- Evaluation of `constrainedValue f G` at `x`. -/
@[simp]
theorem constrainedValue_apply {E F : Type*} (f : E × F → EReal) (G : E → Set F) (x : E) :
    constrainedValue f G x = ⨅ y ∈ G x, f (x, y) := by
  rfl

/-- Reduction of the constrained optimal value function at `x` to the unconstrained optimal value
function of $f + \delta_{\mathrm{gph}\, G}$ whenever $f(x, \cdot)$ never takes the value $\bot$. -/
theorem constrainedValue_eq_unconstrainedValue_add_erealIndicator {E F : Type*}
    (f : E × F → EReal) (G : E → Set F) (x : E) (hbot : ∀ y : F, f (x, y) ≠ ⊥) :
    constrainedValue f G x = unconstrainedValue (f + TauCeti.erealIndicator (setGraph G)) x := by
  rw [constrainedValue_apply, unconstrainedValue_apply]
  refine iInf_congr fun y ↦ ?_
  by_cases hy : y ∈ G x
  · have hmem : (x, y) ∈ setGraph G := mem_setGraph_iff.2 hy
    simp [hy, Pi.add_apply, hmem]
  · have hnot : (x, y) ∉ setGraph G := fun h ↦ hy (mem_setGraph_iff.1 h)
    simp [hy, Pi.add_apply, hnot, EReal.add_top_of_ne_bot (hbot y)]

/-- The exact solution map $S(\bar x) := \{y \in G(\bar x) \mid m(\bar x) = f(\bar x, y)\}$ of
the constrained parametric problem. -/
def constrainedSolSet {E F : Type*} (f : E × F → EReal) (G : E → Set F) (x₀ : E) : Set F :=
  {y ∈ G x₀ | constrainedValue f G x₀ = f (x₀, y)}

/-- Defining membership in `constrainedSolSet f G x₀`. -/
@[simp]
theorem mem_constrainedSolSet_iff {E F : Type*} {f : E × F → EReal} {G : E → Set F}
    {x₀ : E} {y : F} :
    y ∈ constrainedSolSet f G x₀ ↔ y ∈ G x₀ ∧ constrainedValue f G x₀ = f (x₀, y) :=
  Iff.rfl

/-- The $\eta$-approximate solution set
$S_\eta(\bar x) := \{y \in G(\bar x) \mid f(\bar x, y) \le m(\bar x) + \eta\}$ of the
constrained parametric problem (eq. (35)). -/
def constrainedApproxSolSet {E F : Type*} (f : E × F → EReal) (G : E → Set F)
    (η : ℝ) (x₀ : E) : Set F :=
  {y ∈ G x₀ | f (x₀, y) ≤ constrainedValue f G x₀ + (η : EReal)}

/-- Defining membership in `constrainedApproxSolSet f G η x₀`. -/
@[simp]
theorem mem_constrainedApproxSolSet_iff {E F : Type*} {f : E × F → EReal} {G : E → Set F}
    {η : ℝ} {x₀ : E} {y : F} :
    y ∈ constrainedApproxSolSet f G η x₀ ↔
      y ∈ G x₀ ∧ f (x₀, y) ≤ constrainedValue f G x₀ + (η : EReal) :=
  Iff.rfl

/-- Equivalence between `constrainedApproxSolSet` and `unconstrainedApproxSolSet` for the
penalized objective $f + \delta_{\mathrm{gph}\, G}$ when `constrainedValue f G x₀ ≠ ⊤`. -/
theorem constrainedApproxSolSet_eq_unconstrainedApproxSolSet {E F : Type*}
    {f : E × F → EReal} {G : E → Set F} {x₀ : E}
    (hbot : ∀ y : F, f (x₀, y) ≠ ⊥) (hm_top : constrainedValue f G x₀ ≠ ⊤) (η : ℝ) :
    constrainedApproxSolSet f G η x₀ =
      unconstrainedApproxSolSet (f + TauCeti.erealIndicator (setGraph G)) η x₀ := by
  ext y
  simp only [mem_constrainedApproxSolSet_iff, mem_unconstrainedApproxSolSet_iff,
    ← constrainedValue_eq_unconstrainedValue_add_erealIndicator f G x₀ hbot, Pi.add_apply]
  by_cases hy : y ∈ G x₀
  · have hmem : (x₀, y) ∈ setGraph G := mem_setGraph_iff.2 hy
    simp [hy, hmem]
  · have hnot : (x₀, y) ∉ setGraph G := fun h ↦ hy (mem_setGraph_iff.1 h)
    simp only [hy, false_and, TauCeti.erealIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (hbot y), top_le_iff, false_iff]
    exact EReal.add_ne_top hm_top (EReal.coe_ne_top η)

/-- **Proposition 4.2**: If $f : E \times F \to \overline{\mathbb{R}}$ is
proper and nearly convex, $G : E \rightrightarrows F$ is nearly convex, and
$\mathrm{ri}(\mathrm{dom}\, f) \cap \mathrm{ri}(\mathrm{gph}\, G) \ne \emptyset$, then the
constrained optimal value function $m(x) = \inf_{y \in G(x)} f(x, y)$ is nearly convex. -/
theorem isNearlyConvexFn_constrainedValue {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × F → EReal} {G : E → Set F}
    (hbot : ∀ p, f p ≠ ⊥) (hf : IsNearlyConvexFn f) (hG : IsNearlyConvexSetMap G)
    (hri : (intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (setGraph G)).Nonempty) :
    IsNearlyConvexFn (constrainedValue f G) := by
  have heq : constrainedValue f G =
      unconstrainedValue (f + TauCeti.erealIndicator (setGraph G)) := by
    ext x
    exact constrainedValue_eq_unconstrainedValue_add_erealIndicator f G x (fun y ↦ hbot (x, y))
  rw [heq]
  have hind_nc : IsNearlyConvexFn (TauCeti.erealIndicator (setGraph G)) := by
    rw [isNearlyConvexFn_iff, epigraph_erealIndicator_eq]
    exact (isNearlyConvexSetMap_iff.1 hG).prod (isNearlyConvex_of_convex (convex_Ici (0 : ℝ)))
  have heff_ind : effDom (TauCeti.erealIndicator (setGraph G)) = setGraph G := by
    ext p
    simp [mem_effDom_iff, TauCeti.erealIndicator_eq_top_iff]
  have hri_ind :
      (intrinsicInterior ℝ (effDom f) ∩
        intrinsicInterior ℝ (effDom (TauCeti.erealIndicator (setGraph G)))).Nonempty := by
    rwa [heff_ind]
  exact (hf.add hbot (TauCeti.erealIndicator_ne_bot (setGraph G)) hind_nc
    hri_ind).isNearlyConvexFn_iInf

/-- **Theorem 4.2**: Sensitivity formula for the
$\varepsilon$-subdifferential of the constrained optimal value function
$m(x) = \inf_{y \in G(x)} f(x, y)$ under the relative-interior qualification condition
$\mathrm{ri}(\mathrm{dom}\, f) \cap \mathrm{ri}(\mathrm{gph}\, G) \ne \emptyset$. -/
theorem epsSubdifferential_constrainedValue_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × F → EReal} {G : E → Set F} {x₀ : E}
    (hbot : ∀ p, f p ≠ ⊥) (hf : IsNearlyConvexFn f) (hG : IsNearlyConvexSetMap G)
    (hm_bot : constrainedValue f G x₀ ≠ ⊥) (hm_top : constrainedValue f G x₀ ≠ ⊤)
    (hri : (intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (setGraph G)).Nonempty)
    (ε : ℝ) :
    epsSubdifferential (constrainedValue f G) ε x₀ =
      ⋂ (η > (0 : ℝ)) (y ∈ constrainedApproxSolSet f G η x₀),
        ⋃ (γ₁ ≥ (0 : ℝ)) (γ₂ ≥ (0 : ℝ)) (_ : γ₁ + γ₂ = η + ε),
          {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
            epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
              γ₁ (WithLp.toLp 2 (x₀, y)) +
            epsNormalSet (WithLp.toLp 2 '' setGraph G) γ₂ (WithLp.toLp 2 (x₀, y))} ∧
    epsSubdifferential (constrainedValue f G) ε x₀ =
      ⋂ (η > (0 : ℝ)), ⋃ (y : F),
        ⋃ (γ₁ ≥ (0 : ℝ)) (γ₂ ≥ (0 : ℝ)) (_ : γ₁ + γ₂ = η + ε),
          {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
            epsSubdifferential (fun p : WithLp 2 (E × F) ↦ f (WithLp.ofLp p))
              γ₁ (WithLp.toLp 2 (x₀, y)) +
            epsNormalSet (WithLp.toLp 2 '' setGraph G) γ₂ (WithLp.toLp 2 (x₀, y))} := by
  let h : E × F → EReal := f + TauCeti.erealIndicator (setGraph G)
  have hm_eq : constrainedValue f G = unconstrainedValue h := by
    ext x
    exact constrainedValue_eq_unconstrainedValue_add_erealIndicator f G x (fun y ↦ hbot (x, y))
  have hm_bot' : unconstrainedValue h x₀ ≠ ⊥ := by
    rwa [← constrainedValue_eq_unconstrainedValue_add_erealIndicator f G x₀
      (fun y ↦ hbot (x₀, y))]
  have hm_top' : unconstrainedValue h x₀ ≠ ⊤ := by
    rwa [← constrainedValue_eq_unconstrainedValue_add_erealIndicator f G x₀
      (fun y ↦ hbot (x₀, y))]
  let φ₁ : WithLp 2 (E × F) → EReal := fun p ↦ f (WithLp.ofLp p)
  let Ω : Set (WithLp 2 (E × F)) := WithLp.toLp 2 '' setGraph G
  let φ₂ : WithLp 2 (E × F) → EReal := TauCeti.erealIndicator Ω
  have hsum_eq : (fun p : WithLp 2 (E × F) ↦ h (WithLp.ofLp p)) = φ₁ + φ₂ := by
    ext p
    simp only [h, φ₁, φ₂, Ω, Pi.add_apply]
    by_cases hp : WithLp.ofLp p ∈ setGraph G
    · have hpΩ : p ∈ WithLp.toLp 2 '' setGraph G := ⟨WithLp.ofLp p, hp, WithLp.toLp_ofLp 2 p⟩
      simp [TauCeti.erealIndicator_of_mem hp, TauCeti.erealIndicator_of_mem hpΩ]
    · have hpΩ : p ∉ WithLp.toLp 2 '' setGraph G := by
        rintro ⟨q, hq, rfl⟩
        exact hp hq
      simp [TauCeti.erealIndicator_of_notMem hp, TauCeti.erealIndicator_of_notMem hpΩ]
  have hφ₁_nc : IsNearlyConvexFn φ₁ := by
    let L : ((E × F) × ℝ) →L[ℝ] WithLp 2 (E × F) × ℝ :=
      { toLinearMap :=
          { toFun := fun q ↦ (WithLp.toLp 2 q.1, q.2)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := by fun_prop }
    have hepi : L '' epigraph f = epigraph φ₁ := by
      ext ⟨p, r⟩
      obtain ⟨⟨x, y⟩, rfl⟩ : ∃ q : E × F, WithLp.toLp 2 q = p :=
        ⟨WithLp.ofLp p, WithLp.toLp_ofLp 2 p⟩
      constructor
      · rintro ⟨⟨⟨a, b⟩, s⟩, hs, heq⟩
        have hab : (a, b) = (x, y) :=
          WithLp.toLp_injective 2 (congrArg Prod.fst heq)
        have hs_eq : s = r := congrArg Prod.snd heq
        rw [← hab, ← hs_eq]
        exact (mem_epigraph_iff (φ := φ₁)).2 ((mem_epigraph_iff (φ := f)).1 hs)
      · intro hr
        exact ⟨((x, y), r), (mem_epigraph_iff (φ := f)).2 ((mem_epigraph_iff (φ := φ₁)).1 hr), rfl⟩
    rw [isNearlyConvexFn_iff, ← hepi]
    exact (isNearlyConvexFn_iff.1 hf).continuousLinear_image L
  have hφ₂_nc : IsNearlyConvexFn φ₂ :=
    (isNearlyConvexFn_erealIndicator_iff Ω).2
      (isNearlyConvex_withLp_prod_iff.2 (isNearlyConvexSetMap_iff.1 hG))
  have heff₁ : effDom φ₁ = WithLp.toLp 2 '' effDom f := by
    ext p
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ q : E × F, WithLp.toLp 2 q = p :=
      ⟨WithLp.ofLp p, WithLp.toLp_ofLp 2 p⟩
    simp only [mem_effDom_iff, φ₁, mem_image, WithLp.toLp.injEq, Prod.exists]
    exact ⟨fun hx ↦ ⟨x, y, hx, rfl⟩, fun ⟨a, b, hab, heq⟩ ↦ heq ▸ hab⟩
  have heff₂ : effDom φ₂ = Ω := by
    ext p
    simp [mem_effDom_iff, φ₂, TauCeti.erealIndicator_eq_top_iff]
  have hri' : (intrinsicInterior ℝ (effDom φ₁) ∩ intrinsicInterior ℝ (effDom φ₂)).Nonempty := by
    rw [heff₁, heff₂]
    change (intrinsicInterior ℝ (WithLp.toLp 2 '' effDom f) ∩
      intrinsicInterior ℝ (WithLp.toLp 2 '' setGraph G)).Nonempty
    rw [intrinsicInterior_withLp_prod_eq, intrinsicInterior_withLp_prod_eq]
    obtain ⟨z, hz₁, hz₂⟩ := hri
    exact ⟨WithLp.toLp 2 z, mem_image_of_mem _ hz₁, mem_image_of_mem _ hz₂⟩
  have hpointwise (η : ℝ) (y : F) :
      {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
        epsSubdifferential (fun p : WithLp 2 (E × F) ↦ h (WithLp.ofLp p))
          (ε + η) (WithLp.toLp 2 (x₀, y))} =
      ⋃ (γ₁ ≥ (0 : ℝ)) (γ₂ ≥ (0 : ℝ)) (_ : γ₁ + γ₂ = η + ε),
        {ξ : E | WithLp.toLp 2 (ξ, (0 : F)) ∈
          epsSubdifferential φ₁ γ₁ (WithLp.toLp 2 (x₀, y)) +
          epsNormalSet Ω γ₂ (WithLp.toLp 2 (x₀, y))} := by
    rw [hsum_eq]
    by_cases hx₀y : (x₀, y) ∈ effDom f ∩ setGraph G
    · have hp_mem : WithLp.toLp 2 (x₀, y) ∈ effDom φ₁ ∩ effDom φ₂ := by
        rw [heff₁, heff₂]
        exact ⟨mem_image_of_mem _ hx₀y.1, mem_image_of_mem _ hx₀y.2⟩
      have hrule := (epsSubdifferential_add_eq (fun p ↦ hbot (WithLp.ofLp p))
        (TauCeti.erealIndicator_ne_bot Ω) hφ₁_nc hφ₂_nc hri' (ε + η) hp_mem).2
      ext ξ
      rw [mem_ofPred_eq, hrule]
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Set.mem_add]
      constructor
      · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, hsum, v₁, hv₁, v₂, hv₂, hvec⟩
        rw [← epsNormalSet_eq_epsSubdifferential_erealIndicator] at hv₂
        exact ⟨γ₁, hγ₁, γ₂, hγ₂, by linarith, v₁, hv₁, v₂, hv₂, hvec⟩
      · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, hsum, v₁, hv₁, v₂, hv₂, hvec⟩
        rw [epsNormalSet_eq_epsSubdifferential_erealIndicator] at hv₂
        exact ⟨γ₁, hγ₁, γ₂, hγ₂, by linarith, v₁, hv₁, v₂, hv₂, hvec⟩
    · have hp_not : WithLp.toLp 2 (x₀, y) ∉ effDom φ₁ ∩ effDom φ₂ := by
        rw [heff₁, heff₂]
        rintro ⟨⟨p₁, hp₁, hp₁_eq⟩, ⟨p₂, hp₂, hp₂_eq⟩⟩
        have h1 : p₁ = (x₀, y) := WithLp.toLp_injective 2 hp₁_eq
        have h2 : p₂ = (x₀, y) := WithLp.toLp_injective 2 hp₂_eq
        exact hx₀y ⟨h1 ▸ hp₁, h2 ▸ hp₂⟩
      have htop_sum : (φ₁ + φ₂) (WithLp.toLp 2 (x₀, y)) = ⊤ := by
        rw [Pi.add_apply]
        by_cases h1 : WithLp.toLp 2 (x₀, y) ∈ effDom φ₁
        · have h2 : WithLp.toLp 2 (x₀, y) ∉ effDom φ₂ := fun h2 ↦ hp_not ⟨h1, h2⟩
          rw [mem_effDom_iff, not_not] at h2
          rw [h2, EReal.add_top_of_ne_bot (hbot (x₀, y))]
        · rw [mem_effDom_iff, not_not] at h1
          rw [h1, EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot Ω _)]
      ext ξ
      simp only [mem_ofPred_eq, mem_epsSubdifferential_iff, htop_sum, ne_eq, not_true_eq_false,
        and_false, false_and, mem_iUnion, exists_prop, Set.mem_add, mem_epsNormalSet_iff,
        false_iff, not_exists, not_and]
      intro γ₁ _ γ₂ _ _ v₁ hv₁ v₂ hv₂ _
      exact hp_not ⟨by rw [heff₁]; exact ⟨(x₀, y), mem_effDom_iff.2 hv₁.2.1, rfl⟩,
        by rw [heff₂]; exact hv₂.1⟩
  obtain ⟨h1, h2⟩ := epsSubdifferential_unconstrainedValue_eq hm_bot' hm_top' ε
  rw [hm_eq]
  refine ⟨?_, ?_⟩
  · rw [h1]
    refine iInter_congr fun η ↦ iInter_congr fun _ ↦ ?_
    rw [constrainedApproxSolSet_eq_unconstrainedApproxSolSet (fun y ↦ hbot (x₀, y)) hm_top η]
    exact iInter_congr fun y ↦ iInter_congr fun _ ↦ hpointwise η y
  · rw [h2]
    exact iInter_congr fun η ↦ iInter_congr fun _ ↦ iUnion_congr fun y ↦ hpointwise η y

end ConstrainedSensitivity

end Papers.arxiv_2410_04710

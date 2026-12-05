/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "Marginal Analysis of Convex
   Optimization Problems with Set-Valued Inclusion Constraints", arXiv:2412.04155 (v1),
   https://arxiv.org/abs/2412.04155. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DenseDifferentiability
public import PaperLib.Optimization.Minimax.StrongDualDanskin
public import Papers.arxiv_2412_04155.Preliminaries
public import TauCeti.Analysis.Calculus.Rademacher

/-!
# Stability and Sensitivity Analysis of the Marginal Value Function

This module formalizes Section 3 of Amos Uderzo,
*Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion Constraints*
(`arXiv:2412.04155v1`), strictly inside `namespace Papers.arxiv_2412_04155`:

- **Proposition 3.1**: epigraphical convexity and guarded extended-real
  Jensen inequality for `optimalValue φ F C` when `φ` is convex and `F` is $C$-concave.
- **Definition of q.c.s.v.i. (`IsQCSVI`) and Theorem 3.2**: under the six
  qualified-convexity hypotheses, `feasibleRegion F C p` is nonempty everywhere and either
  `optimalValue φ F C ≡ ⊥` ($-\infty$ everywhere on $P$) or there exists a real-valued globally
  convex, locally Lipschitz, continuous function `v : P → ℝ` representing `optimalValue φ F C`
  everywhere (`optimalValue φ F C p = (v p : EReal)`).
- **Remark 3.3 (`main.tex` lines 833–860)**: (i) everywhere nonempty convex subdifferential
  $\partial\mathsf{val}(p) \ne \emptyset$, (ii) dense $G_\delta$ Gâteaux differentiability and
  singleton subdifferential on separable Banach spaces (Mazur), dense $G_\delta$ Fréchet
  differentiability on Banach spaces with separable strong dual (Asplund), and full Haar-measure
  differentiability on finite-dimensional normed spaces (Rademacher).
- **Example 3.4 (`main.tex` lines 862–910)**: q.c.s.v.i. verification of $\varphi(p, x) = p + x$,
  $F(p, x) = [p - x, +\infty)$, $C = [0, +\infty)$ with exact feasible set
  $\mathsf{R}(p) = (-\infty, p]$ (including the boundary witness $p \in \mathsf{R}(p)$ for
  `README.md#formalization-notes` Item 3) and $\mathsf{val}(p) = -\infty$.
- **Lemma 3.5**: joint and slicewise convexity of
  $(p, x) \mapsto \mathrm{exc}(F(p, x); C)$ under $C$-concavity.
- **Theorem 3.6**: exact subdifferential formula for
  $\mathsf{val}(\bar{p})$ in terms of $\partial\varphi(\bar{p}, \bar{x})$ and
  $\mathrm{cone}\,\partial\mathrm{exc}(F(\cdot); C)(\bar{p}, \bar{x})$ under subtransversality for
  q.c.s.v.i. problems.
- **Example 3.7**: general compactly generated parametric fan subgradient
  representation (under slicewise surjectivity and cone-interior qualification), compiling
  counterexample `parametric_fan_joint_surjective_infeasible_witness` refuting the joint-operator
  statement in `main.tex` lines 1025–1042 (`README.md#formalization-notes` Item 2), and complete
  verification of the
  1D polyhedral fan benchmark (`numexFanGen`, `numexObj`) across all three regimes $\bar{p} > 0$,
  $\bar{p} = 0$, and $\bar{p} < 0$.

## Main declarations

- `Papers.arxiv_2412_04155.prop_3_1_optimalValue_convex`.
- `Papers.arxiv_2412_04155.IsQCSVI`, `Papers.arxiv_2412_04155.isQCSVI_def`,
  `Papers.arxiv_2412_04155.isQCSVI_iff`.
- `Papers.arxiv_2412_04155.thm_3_2_optimalValue_dichotomy_locallyLipschitz`.
- `Papers.arxiv_2412_04155.rem_3_3_qcsvi_nonempty_subdifferential`,
  `Papers.arxiv_2412_04155.rem_3_3_qcsvi_dense_gateaux_differentiable`,
  `Papers.arxiv_2412_04155.rem_3_3_qcsvi_dense_frechet_differentiable`,
  `Papers.arxiv_2412_04155.rem_3_3_qcsvi_ae_differentiable`,
  `Papers.arxiv_2412_04155.rem_3_3_qcsvi_subdiff_and_generic_differentiability`.
- `Papers.arxiv_2412_04155.example_3_4_unbounded_qcsvi_and_boundary_mem`.
- `Papers.arxiv_2412_04155.lem_3_5_convex_excess`.
- `Papers.arxiv_2412_04155.thm_3_6_subdifferential_optimalValue`.
- `Papers.arxiv_2412_04155.example_3_7_parametric_fan_qcsvi_and_subdiff`,
  `Papers.arxiv_2412_04155.parametric_fan_joint_surjective_infeasible_witness`,
  `Papers.arxiv_2412_04155.numexFanGen`, `Papers.arxiv_2412_04155.numexObj`,
  `Papers.arxiv_2412_04155.example_3_7_numex_all_cases`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.04155v1`, Section 3):
- `\label{pro:convval}` (lines 740–772): `prop_3_1_optimalValue_convex`.
- `\label{thm:lLipval}` (lines 779–831): `IsQCSVI`,
  `thm_3_2_optimalValue_dichotomy_locallyLipschitz`.
- Lines 833–860 (Remark 3.3): `rem_3_3_qcsvi_nonempty_subdifferential`,
  `rem_3_3_qcsvi_dense_gateaux_differentiable`, `rem_3_3_qcsvi_dense_frechet_differentiable`,
  `rem_3_3_qcsvi_ae_differentiable`, `rem_3_3_qcsvi_subdiff_and_generic_differentiability`.
- Lines 862–910 (Example 3.4): `example_3_4_unbounded_qcsvi_and_boundary_mem`.
- `\label{lem:convexcF}` (lines 916–940): `lem_3_5_convex_excess`.
- `\label{eq:subdval}` (lines 946–1005): `thm_3_6_subdifferential_optimalValue`.
- `\label{eq:subdvalexc}`, `\label{eq:subdvalnumex}` (lines
  1007–1307): `example_3_7_parametric_fan_qcsvi_and_subdiff`,
  `parametric_fan_joint_surjective_infeasible_witness`, `numexFanGen`, `numexObj`,
  `example_3_7_numex_all_cases`.

## Formalization Notes

- Example 3.4 (`main.tex` line 872) prints the open ray $\mathsf{R}(p) = (-\infty, p)$, whereas
  $[p - x, +\infty) \subseteq [0, +\infty) \iff x \le p$ gives the closed ray
  $\mathsf{R}(p) = (-\infty, p]$ (as used on line 876);
  `example_3_4_unbounded_qcsvi_and_boundary_mem` proves $\mathsf{R}(p) = \mathrm{Iic}\,p$ and
  $p \in \mathsf{R}(p)$. See `README.md#formalization-notes` Item 3.
- Example 3.7 (`main.tex` lines 1025–1042) states surjectivity and cone-interior qualification on
  the joint operators $(M, \Lambda) \in \mathcal{L}(\mathbb{R}^s \times \mathbb{R}^n,
  \mathbb{R}^m)$ rather than the $X$-slice operators $\Lambda \in \mathcal{G}_X$;
  `parametric_fan_joint_surjective_infeasible_witness` disproves the joint formulation via
  $T(p, x) = p$, while `example_3_7_parametric_fan_qcsvi_and_subdiff` proves the slicewise
  formulation. See `README.md#formalization-notes` Item 2.
-/

public section

open Filter Function MeasureTheory Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2412_04155

/-! ### Proposition 3.1, Definition of `IsQCSVI`, Theorem 3.2, Remark 3.3, and Example 3.4 -/

section ConvexityAndLipschitz

private lemma exists_mem_feasibleRegion_lt_of_optimalValue_lt {P X Y : Type*}
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} {p : P} {b : ℝ}
    (hlt : optimalValue φ F C p < (b : EReal)) :
    ∃ x ∈ feasibleRegion F C p, φ p x < b := by
  by_contra! hge
  exact not_le_of_gt hlt (le_optimalValue_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hge x hx))

/-- **Proposition 3.1 (`\label{pro:convval}`, `main.tex` lines 740–772)**: if
$\varphi : P \times X \to \mathbb{R}$ is convex and $F : P \times X \rightrightarrows Y$ is
$C$-concave for a convex cone $C \subseteq Y$, then $\mathsf{val} : P \to \overline{\mathbb{R}}$
is convex: its real epigraph $\{(p, r) \in P \times \mathbb{R} : \mathsf{val}(p) \le r\}$ is convex
in $P \times \mathbb{R}$, and for all $p_1, p_2 \in P$ and $t \in [0, 1]$ avoiding the undefined
extended-real $-\infty + (+\infty)$ combination,
$\mathsf{val}(t p_1 + (1 - t) p_2) \le t\,\mathsf{val}(p_1) + (1 - t)\,\mathsf{val}(p_2)$. -/
theorem prop_3_1_optimalValue_convex {P X Y : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {φ : P → X → ℝ} (hφ : ConvexOn ℝ Set.univ (fun q : P × X ↦ φ q.1 q.2))
    {F : P → X → Set Y} {C : Set Y} (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hF : IsCConcave (fun q : P × X ↦ F q.1 q.2) C) :
    Convex ℝ {pr : P × ℝ | optimalValue φ F C pr.1 ≤ (pr.2 : EReal)} ∧
    ∀ (p₁ p₂ : P),
      (optimalValue φ F C p₁ ≠ ⊥ ∨ optimalValue φ F C p₂ ≠ ⊤) →
      (optimalValue φ F C p₂ ≠ ⊥ ∨ optimalValue φ F C p₁ ≠ ⊤) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        optimalValue φ F C (t • p₁ + (1 - t) • p₂) ≤
          (t : EReal) * optimalValue φ F C p₁ + ((1 - t : ℝ) : EReal) * optimalValue φ F C p₂ := by
  have hR := (prop_2_7_feasibleRegion_convex hCconv hCcone hF).2.2
  have hjensen : ∀ (p₁ p₂ : P),
      (optimalValue φ F C p₁ ≠ ⊥ ∨ optimalValue φ F C p₂ ≠ ⊤) →
      (optimalValue φ F C p₂ ≠ ⊥ ∨ optimalValue φ F C p₁ ≠ ⊤) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        optimalValue φ F C (t • p₁ + (1 - t) • p₂) ≤
          (t : EReal) * optimalValue φ F C p₁ + ((1 - t : ℝ) : EReal) * optimalValue φ F C p₂ := by
    intro p₁ p₂ hg₁ hg₂ t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · simp
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hcomb_le : ∀ {x₁ x₂ : X}, x₁ ∈ feasibleRegion F C p₁ → x₂ ∈ feasibleRegion F C p₂ →
        optimalValue φ F C (t • p₁ + (1 - t) • p₂) ≤
          ((t * φ p₁ x₁ + (1 - t) * φ p₂ x₂ : ℝ) : EReal) := by
      intro x₁ x₂ hx₁ hx₂
      have hx_mem : t • x₁ + (1 - t) • x₂ ∈ feasibleRegion F C (t • p₁ + (1 - t) • p₂) :=
        hR p₁ p₂ ht_pos.le ht_lt1.le (Set.add_mem_add (Set.smul_mem_smul_set hx₁)
          (Set.smul_mem_smul_set hx₂))
      refine (optimalValue_le_of_mem φ hx_mem).trans (EReal.coe_le_coe_iff.mpr ?_)
      simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
        hφ.2 (mem_univ (p₁, x₁)) (mem_univ (p₂, x₂)) ht_pos.le h1t_pos.le (add_sub_cancel t 1)
    rcases eq_or_ne (optimalValue φ F C p₁) ⊤ with htop₁ | hntop₁
    · have hnbot₂ : optimalValue φ F C p₂ ≠ ⊥ := hg₂.resolve_right (by simp [htop₁])
      have hmul_nbot : ((1 - t : ℝ) : EReal) * optimalValue φ F C p₂ ≠ ⊥ := by
        cases hy : optimalValue φ F C p₂ with
        | bot => exact absurd hy hnbot₂
        | top => rw [EReal.coe_mul_top_of_pos h1t_pos]; simp
        | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
      rw [htop₁, EReal.coe_mul_top_of_pos ht_pos, EReal.top_add_of_ne_bot hmul_nbot]
      exact le_top
    rcases eq_or_ne (optimalValue φ F C p₂) ⊤ with htop₂ | hntop₂
    · have hnbot₁ : optimalValue φ F C p₁ ≠ ⊥ := hg₁.resolve_right (by simp [htop₂])
      have hmul_nbot : (t : EReal) * optimalValue φ F C p₁ ≠ ⊥ := by
        cases hx : optimalValue φ F C p₁ with
        | bot => exact absurd hx hnbot₁
        | top => rw [EReal.coe_mul_top_of_pos ht_pos]; simp
        | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
      rw [htop₂, EReal.coe_mul_top_of_pos h1t_pos, EReal.add_top_of_ne_bot hmul_nbot]
      exact le_top
    have hne₁ : (feasibleRegion F C p₁).Nonempty := by
      by_contra hemp
      exact hntop₁ (optimalValue_of_empty φ (Set.not_nonempty_iff_eq_empty.mp hemp))
    have hne₂ : (feasibleRegion F C p₂).Nonempty := by
      by_contra hemp
      exact hntop₂ (optimalValue_of_empty φ (Set.not_nonempty_iff_eq_empty.mp hemp))
    rcases eq_or_ne (optimalValue φ F C p₁) ⊥ with hbot₁ | hnbot₁
    · obtain ⟨x₂, hx₂⟩ := hne₂
      have hval_bot : optimalValue φ F C (t • p₁ + (1 - t) • p₂) = ⊥ := by
        rw [EReal.eq_bot_iff_forall_lt]
        intro M
        obtain ⟨x₁, hx₁, hlt₁⟩ := exists_mem_feasibleRegion_lt_of_optimalValue_lt
          (b := (M - (1 - t) * φ p₂ x₂) / t) (by rw [hbot₁]; exact EReal.bot_lt_coe _)
        refine (hcomb_le hx₁ hx₂).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
        have hmul : t * φ p₁ x₁ < M - (1 - t) * φ p₂ x₂ := by
          have := mul_lt_mul_of_pos_left hlt₁ ht_pos
          rwa [mul_div_cancel₀ _ ht_pos.ne'] at this
        linarith
      rw [hval_bot]
      exact bot_le
    rcases eq_or_ne (optimalValue φ F C p₂) ⊥ with hbot₂ | hnbot₂
    · obtain ⟨x₁, hx₁⟩ := hne₁
      have hval_bot : optimalValue φ F C (t • p₁ + (1 - t) • p₂) = ⊥ := by
        rw [EReal.eq_bot_iff_forall_lt]
        intro M
        obtain ⟨x₂, hx₂, hlt₂⟩ := exists_mem_feasibleRegion_lt_of_optimalValue_lt
          (b := (M - t * φ p₁ x₁) / (1 - t)) (by rw [hbot₂]; exact EReal.bot_lt_coe _)
        refine (hcomb_le hx₁ hx₂).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
        have hmul : (1 - t) * φ p₂ x₂ < M - t * φ p₁ x₁ := by
          have := mul_lt_mul_of_pos_left hlt₂ h1t_pos
          rwa [mul_div_cancel₀ _ h1t_pos.ne'] at this
        linarith
      rw [hval_bot]
      exact bot_le
    · let r₁ : ℝ := (optimalValue φ F C p₁).toReal
      let r₂ : ℝ := (optimalValue φ F C p₂).toReal
      have hr₁ : optimalValue φ F C p₁ = (r₁ : EReal) := (EReal.coe_toReal hntop₁ hnbot₁).symm
      have hr₂ : optimalValue φ F C p₂ = (r₂ : EReal) := (EReal.coe_toReal hntop₂ hnbot₂).symm
      rw [hr₁, hr₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      have hntop_comb : optimalValue φ F C (t • p₁ + (1 - t) • p₂) ≠ ⊤ := by
        obtain ⟨x₁, hx₁⟩ := hne₁
        obtain ⟨x₂, hx₂⟩ := hne₂
        exact ((hcomb_le hx₁ hx₂).trans_lt (EReal.coe_lt_top _)).ne
      rcases eq_or_ne (optimalValue φ F C (t • p₁ + (1 - t) • p₂)) ⊥ with hbot_c | hnbot_c
      · rw [hbot_c]; exact bot_le
      · rw [← EReal.coe_toReal hntop_comb hnbot_c, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨x₁, hx₁, hlt₁⟩ := exists_mem_feasibleRegion_lt_of_optimalValue_lt
          (b := r₁ + ε) (by rw [hr₁, EReal.coe_lt_coe_iff]; linarith)
        obtain ⟨x₂, hx₂, hlt₂⟩ := exists_mem_feasibleRegion_lt_of_optimalValue_lt
          (b := r₂ + ε) (by rw [hr₂, EReal.coe_lt_coe_iff]; linarith)
        have hle_c : (optimalValue φ F C (t • p₁ + (1 - t) • p₂)).toReal ≤
            t * φ p₁ x₁ + (1 - t) * φ p₂ x₂ := by
          have := hcomb_le hx₁ hx₂
          rwa [← EReal.coe_toReal hntop_comb hnbot_c, EReal.coe_le_coe_iff] at this
        have hsum_eps : t * (r₁ + ε) + (1 - t) * (r₂ + ε) = t * r₁ + (1 - t) * r₂ + ε := by ring
        linarith [mul_lt_mul_of_pos_left hlt₁ ht_pos, mul_lt_mul_of_pos_left hlt₂ h1t_pos]
  refine ⟨?_, hjensen⟩
  rintro ⟨p₁, r₁⟩ hp₁ ⟨p₂, r₂⟩ hp₂ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hntop₁ : optimalValue φ F C p₁ ≠ ⊤ := (lt_of_le_of_lt hp₁ (EReal.coe_lt_top r₁)).ne
  have hntop₂ : optimalValue φ F C p₂ ≠ ⊤ := (lt_of_le_of_lt hp₂ (EReal.coe_lt_top r₂)).ne
  change optimalValue φ F C (a • p₁ + (1 - a) • p₂) ≤ ((a * r₁ + (1 - a) * r₂ : ℝ) : EReal)
  refine (hjensen p₁ p₂ (Or.inr hntop₂) (Or.inr hntop₁) ha ha1).trans ?_
  have hmul₁ : (a : EReal) * optimalValue φ F C p₁ ≤ ((a * r₁ : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hp₁ (EReal.coe_nonneg.mpr ha)
  have hmul₂ : ((1 - a : ℝ) : EReal) * optimalValue φ F C p₂ ≤ (((1 - a) * r₂ : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hp₂ (EReal.coe_nonneg.mpr hb)
  rw [EReal.coe_add]
  exact add_le_add hmul₁ hmul₂

/-- **Qualified convex problem with set-valued inclusion constraints (`q.c.s.v.i.`, `main.tex`
lines 824–831)**: a parametric family $(\mathsf{P}_p)$ defined by
$\varphi : P \to X \to \mathbb{R}$, $F : P \to X \to \mathrm{Set}\,Y$, and a closed convex cone
$C \subseteq Y$ ($0 \in C$) satisfying hypotheses (i)–(vi) of Theorem 3.2. -/
def IsQCSVI {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) : Prop :=
  (0 : Y) ∈ C ∧ IsClosed C ∧ Convex ℝ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) ∧
  ConvexOn ℝ Set.univ (fun q : P × X ↦ φ q.1 q.2) ∧
  Continuous (fun q : P × X ↦ φ q.1 q.2) ∧
  (∀ p : P, ∃ xHat : X, IsCBounded C (F p xHat)) ∧
  (∀ p : P, LowerHemicontinuous (F p)) ∧
  IsCConcave (fun q : P × X ↦ F q.1 q.2) C ∧
  (∀ x : X, IsHausdorffCUSC (fun p ↦ F p x) C) ∧
  1 < problemCIncreaseInf F C

lemma isQCSVI_def {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : P → X → ℝ) (F : P → X → Set Y) (C : Set Y) :
    IsQCSVI φ F C =
      ((0 : Y) ∈ C ∧ IsClosed C ∧ Convex ℝ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) ∧
      ConvexOn ℝ Set.univ (fun q : P × X ↦ φ q.1 q.2) ∧
      Continuous (fun q : P × X ↦ φ q.1 q.2) ∧
      (∀ p : P, ∃ xHat : X, IsCBounded C (F p xHat)) ∧
      (∀ p : P, LowerHemicontinuous (F p)) ∧
      IsCConcave (fun q : P × X ↦ F q.1 q.2) C ∧
      (∀ x : X, IsHausdorffCUSC (fun p ↦ F p x) C) ∧
      1 < problemCIncreaseInf F C) := by rfl

@[simp, grind =] lemma isQCSVI_iff {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} :
    IsQCSVI φ F C ↔
      (0 : Y) ∈ C ∧ IsClosed C ∧ Convex ℝ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) ∧
      ConvexOn ℝ Set.univ (fun q : P × X ↦ φ q.1 q.2) ∧
      Continuous (fun q : P × X ↦ φ q.1 q.2) ∧
      (∀ p : P, ∃ xHat : X, IsCBounded C (F p xHat)) ∧
      (∀ p : P, LowerHemicontinuous (F p)) ∧
      IsCConcave (fun q : P × X ↦ F q.1 q.2) C ∧
      (∀ x : X, IsHausdorffCUSC (fun p ↦ F p x) C) ∧
      1 < problemCIncreaseInf F C := Iff.rfl

private lemma isCConcave_slice_of_joint {P X Y : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {F : P → X → Set Y} {C : Set Y} (hF : IsCConcave (fun q : P × X ↦ F q.1 q.2) C) (p : P) :
    IsCConcave (F p) C := by
  rw [isCConcave_iff]
  intro x₁ x₂ t ht0 ht1
  have h := (isCConcave_iff.mp hF) (p, x₁) (p, x₂) t ht0 ht1
  have hp : t • p + (1 - t) • p = p := by rw [← add_smul, add_sub_cancel, one_smul]
  simpa [hp] using h

/-- **Theorem 3.2 (`\label{thm:lLipval}`, `main.tex` lines 779–822)**: for a q.c.s.v.i. problem
with real normed spaces $P, Y$ and real Banach space $X$, $\mathrm{dom}\,\mathsf{R} = P$ and
$\mathsf{val}(p) < +\infty$ everywhere, and either $\mathsf{val} \equiv -\infty$ on $P$ or there
exists a real-valued globally convex, locally Lipschitz, continuous function $v : P \to \mathbb{R}$
representing $\mathsf{val}$ everywhere ($\mathsf{val}(p) = v(p)$ for all $p \in P$). -/
theorem thm_3_2_optimalValue_dichotomy_locallyLipschitz {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} (hQ : IsQCSVI φ F C) :
    (∀ p : P, (feasibleRegion F C p).Nonempty) ∧
    (∀ p : P, optimalValue φ F C p < ⊤) ∧
    ((∀ p : P, optimalValue φ F C p = ⊥) ∨
      ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
        ConvexOn ℝ Set.univ v ∧ LocallyLipschitz v ∧ Continuous v) := by
  obtain ⟨hC0, hCcl, hCconv, hCcone, hφ_conv, hφ_cont, hCbd, hFlhc, hFconc, hFcusc, hinc⟩ :=
    isQCSVI_iff.mp hQ
  have hF_slice : ∀ p : P, IsCConcave (F p) C := isCConcave_slice_of_joint hFconc
  obtain ⟨hR_props, _, ⟨s, hs_cont, hs_mem⟩, _⟩ :=
    thm_2_8_continuous_selection_and_global_error_bound hC0 hCcl hCconv hCcone hCbd hFlhc
      hF_slice hFcusc hinc
  have hR_ne : ∀ p : P, (feasibleRegion F C p).Nonempty := fun p ↦ (hR_props p).1
  have hval_le_sel : ∀ p : P, optimalValue φ F C p ≤ (φ p (s p) : EReal) :=
    fun p ↦ optimalValue_le_of_mem φ (hs_mem p)
  have hval_lt_top : ∀ p : P, optimalValue φ F C p < ⊤ :=
    fun p ↦ (hval_le_sel p).trans_lt (EReal.coe_lt_top _)
  obtain ⟨_, hjensen⟩ := prop_3_1_optimalValue_convex hφ_conv hCconv hCcone hFconc
  refine ⟨hR_ne, hval_lt_top, ?_⟩
  by_cases hbot : ∃ p₀ : P, optimalValue φ F C p₀ = ⊥
  · left
    obtain ⟨p₀, hp₀⟩ := hbot
    intro p
    let q : P := (2 : ℝ) • p - p₀
    have hmid : (1 / 2 : ℝ) • p₀ + (1 - (1 / 2 : ℝ)) • q = p := by dsimp [q]; module
    have hle := hjensen p₀ q (Or.inr (hval_lt_top q).ne) (Or.inr (hval_lt_top p₀).ne)
      (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hmul_bot : ((1 / 2 : ℝ) : EReal) * ⊥ = ⊥ :=
      EReal.coe_mul_bot_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hmid, hp₀, hmul_bot, EReal.bot_add] at hle
    exact le_bot_iff.mp hle
  · right
    push Not at hbot
    let v : P → ℝ := fun p ↦ (optimalValue φ F C p).toReal
    have hv_coe : ∀ p : P, optimalValue φ F C p = (v p : EReal) :=
      fun p ↦ (EReal.coe_toReal (hval_lt_top p).ne (hbot p)).symm
    have hv_conv : ConvexOn ℝ Set.univ v := by
      refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
      have ha1 : a ≤ 1 := by linarith
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hle := hjensen p₁ p₂ (Or.inl (hbot p₁)) (Or.inl (hbot p₂)) ha ha1
      rw [hv_coe, hv_coe, hv_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle
      simpa only [smul_eq_mul] using hle
    have hcomp_cont : Continuous (fun p : P ↦ φ p (s p)) :=
      hφ_cont.comp (continuous_id.prodMk hs_cont)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hcomp_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (φ 0 (s 0)))))
    have hv_bdd : ∀ y ∈ Metric.ball (0 : P) r, v y ≤ φ 0 (s 0) + 1 := fun y hy ↦ by
      have h1 : (v y : EReal) ≤ (φ y (s y) : EReal) := hv_coe y ▸ hval_le_sel y
      exact (EReal.coe_le_coe_iff.mp h1).trans (hball hy).le
    have hv_lip : LocallyLipschitz v := hv_conv.locallyLipschitz_of_exists_bddAbove hr hv_bdd
    exact ⟨v, hv_coe, hv_conv, hv_lip, hv_lip.continuous⟩

/-- **Remark 3.3(i) (`main.tex` lines 834–841)**: for any q.c.s.v.i. problem with
$\mathsf{val} \not\equiv -\infty$ (`∃ p₀, optimalValue φ F C p₀ ≠ ⊥`), the convex subdifferential
$\partial\mathsf{val}(p)$ is nonempty at every $p \in P$. -/
theorem rem_3_3_qcsvi_nonempty_subdifferential {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} (hQ : IsQCSVI φ F C)
    (hnbot : ∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) (p : P) :
    (TauCeti.subdifferential (topDualPairing ℝ P).flip (optimalValue φ F C) p).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := hnbot
  rcases (thm_3_2_optimalValue_dichotomy_locallyLipschitz hQ).2.2 with hall_bot |
      ⟨v, hv_eq, hv_conv, _, hv_cont⟩
  · exact absurd (hall_bot p₀) hp₀
  · rw [show optimalValue φ F C = fun q ↦ (v q : EReal) from funext hv_eq]
    exact hv_conv.nonempty_subdifferential_coe hv_cont.continuousAt

/-- **Remark 3.3(ii, Mazur) (`main.tex` lines 845–848)**: when $P$ is a separable real Banach space
and $(\mathsf{P}_p)$ is a q.c.s.v.i. problem with $\mathsf{val} \not\equiv -\infty$, there exist a
real-valued representative $v : P \to \mathbb{R}$ of $\mathsf{val}$ and a dense $G_\delta$ subset
$S \subseteq P$ on which $v$ is Gâteaux differentiable and $\partial\mathsf{val}(p)$ is a
singleton. -/
theorem rem_3_3_qcsvi_dense_gateaux_differentiable {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [TopologicalSpace.SeparableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} (hQ : IsQCSVI φ F C)
    (hnbot : ∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) :
    ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
      ∃ S : Set P, IsGδ S ∧ Dense S ∧
        (∀ p ∈ S, GateauxDifferentiableAt ℝ v p) ∧
        (∀ p ∈ S, ∃! ℓ : StrongDual ℝ P,
          ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ P).flip (optimalValue φ F C) p) := by
  obtain ⟨p₀, hp₀⟩ := hnbot
  rcases (thm_3_2_optimalValue_dichotomy_locallyLipschitz hQ).2.2 with hall_bot |
      ⟨v, hv_eq, hv_conv, _, hv_cont⟩
  · exact absurd (hall_bot p₀) hp₀
  · obtain ⟨S, hS_gd, hS_dense, hS_sub⟩ :=
      hv_conv.exists_isGδ_dense_gateauxDifferentiableAt hv_cont
    refine ⟨v, hv_eq, S, hS_gd, hS_dense, fun p hp ↦ hS_sub hp, fun p hp ↦ ?_⟩
    rw [show optimalValue φ F C = fun q ↦ (v q : EReal) from funext hv_eq]
    exact (hv_conv.gateauxDifferentiableAt_iff_existsUnique_subdifferential
      hv_cont.continuousAt).mp (hS_sub hp)

/-- **Remark 3.3(ii, Asplund) (`main.tex` lines 849–851)**: when $P$ is a real Banach space with
separable strong dual and $(\mathsf{P}_p)$ is a q.c.s.v.i. problem with
$\mathsf{val} \not\equiv -\infty$, there exist a real-valued representative $v : P \to \mathbb{R}$
of $\mathsf{val}$ and a dense $G_\delta$ subset $S \subseteq P$ on which $v$ is Fréchet
differentiable. -/
theorem rem_3_3_qcsvi_dense_frechet_differentiable {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ P)]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} (hQ : IsQCSVI φ F C)
    (hnbot : ∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) :
    ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
      ∃ S : Set P, IsGδ S ∧ Dense S ∧ ∀ p ∈ S, DifferentiableAt ℝ v p := by
  obtain ⟨p₀, hp₀⟩ := hnbot
  rcases (thm_3_2_optimalValue_dichotomy_locallyLipschitz hQ).2.2 with hall_bot |
      ⟨v, hv_eq, hv_conv, _, hv_cont⟩
  · exact absurd (hall_bot p₀) hp₀
  · obtain ⟨S, hS_gd, hS_dense, hS_sub⟩ := hv_conv.exists_isGδ_dense_differentiableAt hv_cont
    exact ⟨v, hv_eq, S, hS_gd, hS_dense, fun p hp ↦ hS_sub hp⟩

/-- **Remark 3.3(ii, Rademacher) (`main.tex` lines 852–854)**: when $P$ is a finite-dimensional
real normed space equipped with an additive Haar measure $\mu$ and $(\mathsf{P}_p)$ is a q.c.s.v.i.
problem with $\mathsf{val} \not\equiv -\infty$, the real-valued representative
$v : P \to \mathbb{R}$ of $\mathsf{val}$ is differentiable $\mu$-almost everywhere on $P$. -/
theorem rem_3_3_qcsvi_ae_differentiable {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} (hQ : IsQCSVI φ F C)
    (hnbot : ∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) :
    ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
      ∀ᵐ p ∂μ, DifferentiableAt ℝ v p := by
  obtain ⟨p₀, hp₀⟩ := hnbot
  rcases (thm_3_2_optimalValue_dichotomy_locallyLipschitz hQ).2.2 with hall_bot |
      ⟨v, hv_eq, hv_conv, _, _⟩
  · exact absurd (hall_bot p₀) hp₀
  · refine ⟨v, hv_eq, ?_⟩
    filter_upwards [hv_conv.ae_differentiableAt_of_mem (μ := μ)] with p hp
    exact hp (mem_univ p)

/-- **Remark 3.3 (`main.tex` lines 833–860, bundled summary)**: combines everywhere nonempty
subdifferentiability on normed spaces, Mazur generic Gâteaux differentiability on separable Banach
spaces, Asplund generic Fréchet differentiability on Banach spaces with separable strong dual, and
Rademacher full-measure differentiability on finite-dimensional normed spaces. -/
theorem rem_3_3_qcsvi_subdiff_and_generic_differentiability :
    (∀ {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y},
      IsQCSVI φ F C → (∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) →
      ∀ p : P,
        (TauCeti.subdifferential (topDualPairing ℝ P).flip (optimalValue φ F C) p).Nonempty) ∧
    (∀ {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [TopologicalSpace.SeparableSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y},
      IsQCSVI φ F C → (∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) →
      ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
        ∃ S : Set P, IsGδ S ∧ Dense S ∧ ∀ p ∈ S, GateauxDifferentiableAt ℝ v p) ∧
    (∀ {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [TopologicalSpace.SeparableSpace (StrongDual ℝ P)]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y},
      IsQCSVI φ F C → (∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) →
      ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
        ∃ S : Set P, IsGδ S ∧ Dense S ∧ ∀ p ∈ S, DifferentiableAt ℝ v p) ∧
    (∀ {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y},
      IsQCSVI φ F C → (∃ p₀ : P, optimalValue φ F C p₀ ≠ ⊥) →
      ∃ v : P → ℝ, (∀ p : P, optimalValue φ F C p = (v p : EReal)) ∧
        ∀ᵐ p ∂μ, DifferentiableAt ℝ v p) :=
  ⟨fun hQ hnb p ↦ rem_3_3_qcsvi_nonempty_subdifferential hQ hnb p,
   fun hQ hnb ↦ let ⟨v, hv, S, hgd, hd, hg, _⟩ :=
     rem_3_3_qcsvi_dense_gateaux_differentiable hQ hnb; ⟨v, hv, S, hgd, hd, hg⟩,
   fun hQ hnb ↦ rem_3_3_qcsvi_dense_frechet_differentiable hQ hnb,
   by intro P X Y _ _ _ _ _ μ _ _ _ _ _ _ φ F C hQ hnb
      exact rem_3_3_qcsvi_ae_differentiable μ hQ hnb⟩

/-- **Example 3.4 (`main.tex` lines 862–910) and `README.md#formalization-notes` Item 3**: on
$P = X = Y = \mathbb{R}$
with $\varphi(p, x) = p + x$, $F(p, x) = [p - x, +\infty)$, and $C = [0, +\infty)$, the problem is
q.c.s.v.i. with $\alpha_F = 2 > 1$, exact closed feasible ray $\mathsf{R}(p) = (-\infty, p]$
($p \in \mathsf{R}(p)$ and $\mathsf{R}(p) \ne (-\infty, p)$), and $\mathsf{val}(p) = -\infty$ for
all $p \in \mathbb{R}$ (witnessing the first branch of Theorem 3.2). -/
theorem example_3_4_unbounded_qcsvi_and_boundary_mem :
    let φ : ℝ → ℝ → ℝ := fun p x ↦ p + x
    let F : ℝ → ℝ → Set ℝ := fun p x ↦ Ici (p - x)
    let C : Set ℝ := Ici 0
    IsQCSVI φ F C ∧
    problemCIncreaseInf F C = 2 ∧
    (∀ p : ℝ, feasibleRegion F C p = Iic p) ∧
    (∀ p : ℝ, p ∈ feasibleRegion F C p ∧ feasibleRegion F C p ≠ Iio p) ∧
    (∀ p : ℝ, optimalValue φ F C p = ⊥) := by
  intro φ F C
  have hφ_conv : ConvexOn ℝ Set.univ (fun q : ℝ × ℝ ↦ φ q.1 q.2) :=
    ((LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).convexOn convex_univ)
  have hφ_cont : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) := continuous_fst.add continuous_snd
  have hCbd : ∀ p : ℝ, ∃ xHat : ℝ, IsCBounded C (F p xHat) := fun p ↦
    ⟨p, isCBounded_subset (by simp [F, C])⟩
  have hFlhc : ∀ p : ℝ, LowerHemicontinuous (F p) := fun p ↦ by
    rw [lowerHemicontinuous_iff]; intro x₀; rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨y₀, hy₀_mem, hy₀U⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀U
    filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
    refine ⟨max y₀ (p - x), le_max_right _ _, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
    rcases le_total y₀ (p - x) with hle | hle
    · rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hy₀_ge : p - x₀ ≤ y₀ := hy₀_mem
      linarith [(abs_lt.mp hx).1]
    · simpa [max_eq_left hle] using hε
  have hFcusc : ∀ x : ℝ, IsHausdorffCUSC (fun p ↦ F p x) C := fun x ↦ by
    have hshift : IsHausdorffCUSC (fun q : ℝ ↦ Ici q) C := isHausdorffCUSC_Ici_real
    rw [isHausdorffCUSC_iff] at hshift ⊢; intro p₀; rw [isHausdorffCUSCAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (isHausdorffCUSCAt_iff.mp (hshift (p₀ - x)) ε hε)
    filter_upwards [Metric.ball_mem_nhds p₀ hδ] with p hp
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq, sub_sub_sub_cancel_right] using hp)
  have hinc_eq : problemCIncreaseInf F C = 2 := problemCIncreaseInf_Ici_sub_real
  have hQ : IsQCSVI φ F C := isQCSVI_iff.mpr ⟨le_rfl, isClosed_Ici, convex_Ici 0,
    fun _ ht _ hc ↦ mul_nonneg ht hc, hφ_conv, hφ_cont, hCbd, hFlhc, isCConcave_Ici_sub_real,
    hFcusc, by rw [hinc_eq]; norm_num⟩
  have hR_eq : ∀ p : ℝ, feasibleRegion F C p = Iic p := fun p ↦ by
    ext x
    rw [mem_feasibleRegion_iff, mem_Iic]
    refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
    · have hp0 : 0 ≤ p - x := h (le_rfl : p - x ∈ F p x)
      linarith
    · change 0 ≤ y
      have hy' : p - x ≤ y := hy
      linarith
  have hR_bdry : ∀ p : ℝ, p ∈ feasibleRegion F C p ∧ feasibleRegion F C p ≠ Iio p := fun p ↦ by
    refine ⟨by rw [hR_eq]; exact le_rfl, fun heq ↦ ?_⟩
    have : p ∈ Iio p := heq ▸ (by rw [hR_eq]; exact le_rfl)
    exact lt_irrefl p this
  have hval_bot : ∀ p : ℝ, optimalValue φ F C p = ⊥ := fun p ↦ by
    rw [EReal.eq_bot_iff_forall_lt]
    intro M
    let x : ℝ := min p (M - p - 1)
    have hx : x ∈ feasibleRegion F C p := by rw [hR_eq]; exact min_le_left _ _
    refine (optimalValue_le_of_mem φ hx).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    dsimp [φ, x]
    linarith [min_le_right p (M - p - 1)]
  exact ⟨hQ, hinc_eq, hR_eq, hR_bdry, hval_bot⟩

end ConvexityAndLipschitz

/-! ### Lemma 3.5 and Theorem 3.6: Excess Convexity and Marginal Subdifferential Formula -/

section SubdifferentialSensitivity

/-- **Lemma 3.5 (`\label{lem:convexcF}`, `main.tex` lines 916–940)**: if $C \subseteq Y$ is a
convex cone containing $0$ and $F : P \times X \rightrightarrows Y$ is $C$-concave, then the excess
functional $(p, x) \mapsto \mathrm{exc}(F(p, x); C)$ satisfies the joint and slicewise Jensen
inequalities on $P \times X$, on $X$ for each $p \in P$, and on $P$ for each $x \in X$, and has
convex real epigraph in $(P \times X) \times \mathbb{R}$. -/
theorem lem_3_5_convex_excess {P X Y : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup X] [Module ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P → X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hF : IsCConcave (fun q : P × X ↦ F q.1 q.2) C) :
    (∀ (p₁ p₂ : P) (x₁ x₂ : X) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      eExcess (F (t • p₁ + (1 - t) • p₂) (t • x₁ + (1 - t) • x₂)) C ≤
        ENNReal.ofReal t * eExcess (F p₁ x₁) C + ENNReal.ofReal (1 - t) * eExcess (F p₂ x₂) C) ∧
    (∀ (p : P) (x₁ x₂ : X) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      eExcess (F p (t • x₁ + (1 - t) • x₂)) C ≤
        ENNReal.ofReal t * eExcess (F p x₁) C + ENNReal.ofReal (1 - t) * eExcess (F p x₂) C) ∧
    (∀ (x : X) (p₁ p₂ : P) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      eExcess (F (t • p₁ + (1 - t) • p₂) x) C ≤
        ENNReal.ofReal t * eExcess (F p₁ x) C + ENNReal.ofReal (1 - t) * eExcess (F p₂ x) C) ∧
    Convex ℝ {qr : (P × X) × ℝ | (eExcess (F qr.1.1 qr.1.2) C : EReal) ≤ (qr.2 : EReal)} := by
  have hjoint : ∀ (p₁ p₂ : P) (x₁ x₂ : X) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      eExcess (F (t • p₁ + (1 - t) • p₂) (t • x₁ + (1 - t) • x₂)) C ≤
        ENNReal.ofReal t * eExcess (F p₁ x₁) C +
          ENNReal.ofReal (1 - t) * eExcess (F p₂ x₂) C := by
    intro p₁ p₂ x₁ x₂ t ht0 ht1
    calc
      eExcess (F (t • p₁ + (1 - t) • p₂) (t • x₁ + (1 - t) • x₂)) C
        ≤ eExcess (t • F p₁ x₁ + (1 - t) • F p₂ x₂ + C) C :=
          eExcess_mono_left ((isCConcave_iff.mp hF) (p₁, x₁) (p₂, x₂) t ht0 ht1)
      _ = eExcess (t • F p₁ x₁ + (1 - t) • F p₂ x₂) C := eExcess_add_cone_eq _ hCconv hC0 hCcone
      _ ≤ eExcess (t • F p₁ x₁) C + eExcess ((1 - t) • F p₂ x₂) C :=
          eExcess_add_le_cone _ _ hCconv hCcone
      _ = ENNReal.ofReal t * eExcess (F p₁ x₁) C +
            ENNReal.ofReal (1 - t) * eExcess (F p₂ x₂) C := by
          rw [eExcess_smul_cone (F p₁ x₁) hC0 hCcone ht0,
            eExcess_smul_cone (F p₂ x₂) hC0 hCcone (sub_nonneg.mpr ht1)]
  refine ⟨hjoint, fun p x₁ x₂ {t} ht0 ht1 ↦ ?_, fun x p₁ p₂ {t} ht0 ht1 ↦ ?_,
    eExcess_convex_of_isCConcave hF hCconv hC0 hCcone⟩
  · have hp : t • p + (1 - t) • p = p := by rw [← add_smul, add_sub_cancel, one_smul]
    simpa only [hp] using hjoint p p x₁ x₂ ht0 ht1
  · have hx : t • x + (1 - t) • x = x := by rw [← add_smul, add_sub_cancel, one_smul]
    simpa only [hx] using hjoint p₁ p₂ x x ht0 ht1

/-- **Theorem 3.6 (`\label{eq:subdval}`, `main.tex` lines 946–1005)**: for any q.c.s.v.i. problem
with $\bar{p} \in P$ and $\bar{x} \in \mathsf{Argmin}(\bar{p})$ (which in particular forces
$\mathsf{val}(\bar{p}) = \varphi(\bar{p}, \bar{x}) > -\infty$), if $\mathrm{epi}\,\varphi$ and
$\mathrm{gph}\,\mathsf{R} \times \mathbb{R}$ are subtransversal at
$((\bar{p}, \bar{x}), \varphi(\bar{p}, \bar{x}))$, then
$$\partial\mathsf{val}(\bar{p}) = \{p^* + q^* \mid (p^*, x^*) \in \partial\varphi(\bar{p}, \bar{x}),
\ (q^*, -x^*) \in \mathrm{cone}\,\partial\mathrm{exc}(F(\cdot); C)(\bar{p}, \bar{x})\}.$$ -/
theorem thm_3_6_subdifferential_optimalValue {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → ℝ} {F : P → X → Set Y} {C : Set Y} (hQ : IsQCSVI φ F C)
    {pBar : P} {xBar : X} (hxBar : xBar ∈ argminSet φ F C pBar)
    (hSub : AreSubtransversalAt (epigraphProd (fun p x ↦ (φ p x : EReal)))
      (SetValuedMap.graph (feasibleRegion F C) ×ˢ (Set.univ : Set ℝ))
      ((pBar, xBar), φ pBar xBar)) :
    ∀ uStar : StrongDual ℝ P,
      uStar ∈ TauCeti.subdifferential (topDualPairing ℝ P).flip (optimalValue φ F C) pBar ↔
        ∃ (pStar : StrongDual ℝ P) (xStar : StrongDual ℝ X),
          pStar.coprod xStar ∈ TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
            (fun q : P × X ↦ (φ q.1 q.2 : EReal)) (pBar, xBar) ∧
          ∃ qStar : StrongDual ℝ P, qStar.coprod (-xStar) ∈ ProperCone.conicHull
            (TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
              (fun q : P × X ↦ (eExcess (F q.1 q.2) C : EReal)) (pBar, xBar)) ∧
            uStar = pStar + qStar := by
  obtain ⟨hC0, hCcl, hCconv, hCcone, hφ_conv, _, hCbd, hFlhc, hFconc, hFcusc, hinc⟩ :=
    isQCSVI_iff.mp hQ
  obtain ⟨α, _, h1_lt, hα_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (show (1 : ℝ≥0∞) < problemCIncreaseInf F C from hinc)
  have hα : 1 < α := by simpa using h1_lt
  obtain ⟨_, _, _, hEB⟩ := thm_2_8_continuous_selection_and_global_error_bound
    hC0 hCcl hCconv hCcone hCbd hFlhc (isCConcave_slice_of_joint hFconc) hFcusc hinc
  have hφ_epi : Convex ℝ (epigraphProd (fun p x ↦ (φ p x : EReal))) := by
    rw [epigraphProd_def]
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using
      convexOn_iff_convex_epigraph.mp hφ_conv
  obtain ⟨hx_feas, hval_eq⟩ := mem_argminSet_iff.mp hxBar
  have hR_eq : feasibleRegion F C = fun p ↦ SetValuedMap.core (F p) C :=
    funext fun p ↦ feasibleRegion_def F C p
  have hx_core : xBar ∈ SetValuedMap.core (F pBar) C := by rwa [← feasibleRegion_def]
  have hval_core : valueFun (fun p x ↦ (φ p x : EReal)) (fun p ↦ SetValuedMap.core (F p) C) pBar =
      (φ pBar xBar : EReal) := by
    rw [← hR_eq, ← optimalValue_def, hval_eq]
  have hSub' : AreSubtransversalAt (epigraphProd (fun p x ↦ (φ p x : EReal)))
      (SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C) ×ˢ (Set.univ : Set ℝ))
      ((pBar, xBar), ((φ pBar xBar : EReal)).toReal) := by
    simpa only [← hR_eq, EReal.toReal_coe] using hSub
  have hEB_core : ∀ (p : P) (x : X),
      Metric.infEDist x (SetValuedMap.core (F p) C) ≤
        eExcess (F p x) C / ENNReal.ofReal (α - 1) := by
    intro p x
    rw [← feasibleRegion_def]
    exact hEB α hα hα_lt p x
  intro uStar
  rw [show optimalValue φ F C =
    valueFun (fun p x ↦ (φ p x : EReal)) (fun p ↦ SetValuedMap.core (F p) C) from
      funext fun p ↦ by rw [optimalValue_def, hR_eq]]
  exact subdifferential_valueFun_core_eq hφ_epi (fun _ _ ↦ EReal.coe_ne_bot _) hCconv hCcone hFconc
    hx_core (EReal.coe_ne_top _) hval_core hSub' hα hEB_core uStar

end SubdifferentialSensitivity

/-! ### Example 3.7: Compactly Generated Parametric Fans, Erratum 2, and Numerical Benchmark -/

section ParametricFanAndNumericalExample

/-- **Example 3.7 (`\label{eq:subdvalexc}`, `main.tex` lines
1007–1084)**: for finite-dimensional real normed spaces $P, X$ ($X$ nontrivial) and a real normed
space $Y$, a nonempty convex compact generator set
$\mathcal{G} \subseteq \mathcal{L}(P \times X, Y)$, a closed convex cone $C \subseteq Y$
($0 \in C$), and a convex continuous objective $\varphi : P \times X \to \mathbb{R}$, under the
slicewise qualification conditions $\inf_{\Lambda \in \mathcal{G}_X} \mathrm{sur}(\Lambda) > 0$ and
$\mathrm{int}\bigl(\bigcap_{\Lambda \in \mathcal{G}_X} \Lambda^{-1}(C)\bigr) \ne \emptyset$ on
$\mathcal{G}_X := \{T \circ \mathrm{inr} : T \in \mathcal{G}\}$ (`README.md#formalization-notes`
Item 2):
1. each value $H_{\mathcal{G}}(p, x)$ (`paramFanMap G p x`) is nonempty, convex, and compact;
2. the family $(\mathsf{P}_p)$ is q.c.s.v.i. (`IsQCSVI φ (paramFanMap G) C`);
3. for any $\bar{p} \in P$ and $\bar{x} \in \mathsf{Argmin}(\bar{p})$ satisfying epigraph-graph
   subtransversality at $((\bar{p}, \bar{x}), \varphi(\bar{p}, \bar{x}))$, the active maximizer
   set $\mathcal{G}(\bar{p}, \bar{x})$ (`GAct`) is nonempty (and equals $\mathcal{G}$ by
   feasibility), the excess subdifferential equals $\mathrm{co}\,S_0 = \overline{\mathrm{co}}\,S_0$
   where $S_0 = \bigcup_{T \in \mathcal{G}(\bar{p}, \bar{x})}
   T^*[\mathrm{N}(C; T(\bar{p}, \bar{x})) \cap \mathbb{B}^*]$, and $\partial\mathsf{val}(\bar{p})$
   is given by `\label{eq:valsubdcomtpfan}`. -/
theorem example_3_7_parametric_fan_qcsvi_and_subdiff {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set ((P × X) →L[ℝ] Y)} (hGne : G.Nonempty) (hGconv : Convex ℝ G) (hGcpt : IsCompact G)
    {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    {φ : P → X → ℝ} (hφ_conv : ConvexOn ℝ Set.univ (fun q : P × X ↦ φ q.1 q.2))
    (hφ_cont : Continuous (fun q : P × X ↦ φ q.1 q.2))
    (hsur : 0 < ⨅ Λ ∈ (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G,
      exactSurjectionBound Λ)
    (hint : (interior (⋂ Λ ∈ (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G,
      Λ ⁻¹' C)).Nonempty) :
    (∀ (p : P) (x : X), (paramFanMap G p x).Nonempty ∧ Convex ℝ (paramFanMap G p x) ∧
      IsCompact (paramFanMap G p x)) ∧
    IsQCSVI φ (paramFanMap G) C ∧
    ∀ {pBar : P} {xBar : X}, xBar ∈ argminSet φ (paramFanMap G) C pBar →
      AreSubtransversalAt (epigraphProd (fun p x ↦ (φ p x : EReal)))
        (SetValuedMap.graph (feasibleRegion (paramFanMap G) C) ×ˢ (Set.univ : Set ℝ))
        ((pBar, xBar), φ pBar xBar) →
      let GAct : Set ((P × X) →L[ℝ] Y) :=
        {T ∈ G | Metric.infEDist (T (pBar, xBar)) C = eExcess (paramFanMap G pBar xBar) C}
      let S₀ : Set (StrongDual ℝ (P × X)) := ⋃ T ∈ GAct,
        adjointCLM T '' (dualNormalCone C (T (pBar, xBar)) ∩
          Metric.closedBall (0 : StrongDual ℝ Y) 1)
      GAct.Nonempty ∧ GAct = G ∧
      TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
          (fun q : P × X ↦ (eExcess (paramFanMap G q.1 q.2) C : EReal)) (pBar, xBar) =
        convexHull ℝ S₀ ∧
      TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
          (fun q : P × X ↦ (eExcess (paramFanMap G q.1 q.2) C : EReal)) (pBar, xBar) =
        closure (convexHull ℝ S₀) ∧
      ∀ uStar : StrongDual ℝ P,
        uStar ∈ TauCeti.subdifferential (topDualPairing ℝ P).flip
            (optimalValue φ (paramFanMap G) C) pBar ↔
          ∃ (pStar : StrongDual ℝ P) (xStar : StrongDual ℝ X),
            pStar.coprod xStar ∈ TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
              (fun q : P × X ↦ (φ q.1 q.2 : EReal)) (pBar, xBar) ∧
            ∃ qStar : StrongDual ℝ P,
              qStar.coprod (-xStar) ∈ ProperCone.conicHull (closure (convexHull ℝ S₀)) ∧
              uStar = pStar + qStar := by
  have hvals : ∀ (p : P) (x : X), (paramFanMap G p x).Nonempty ∧ Convex ℝ (paramFanMap G p x) ∧
      IsCompact (paramFanMap G p x) := fun p x ↦ by
    rw [paramFanMap_def, ← fanMap_def]
    exact ⟨nonempty_fanMap hGne (p, x), convex_fanMap hGconv (p, x), isCompact_fanMap hGcpt (p, x)⟩
  obtain ⟨v₀, hv₀, r₀, hr₀, hsub_ball⟩ :=
    exists_unit_closedBall_subset_biInter_preimage_of_nonempty_interior hCcone hint
  have hge_inc := problemCIncreaseInf_paramFanMap_ge hCcone hv₀ hr₀ hsub_ball hsur
  have hpos_prod :
      0 < (⨅ Λ ∈ (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G, exactSurjectionBound Λ) *
        ENNReal.ofReal r₀ :=
    ENNReal.mul_pos hsur.ne' (ENNReal.ofReal_pos.mpr hr₀).ne'
  have hinc : 1 < problemCIncreaseInf (paramFanMap G) C :=
    (ENNReal.lt_add_right ENNReal.one_ne_top hpos_prod.ne').trans_le hge_inc
  have hQ : IsQCSVI φ (paramFanMap G) C := isQCSVI_iff.mpr
    ⟨hC0, hCcl, hCconv, hCcone, hφ_conv, hφ_cont,
     fun p ↦ ⟨0, isCBounded_paramFanMap hGcpt C p 0⟩,
     lowerHemicontinuous_paramFanMap_snd G,
     isCConcave_paramFanMap G hC0,
     isHausdorffCUSC_paramFanMap_fst hGcpt hC0,
     hinc⟩
  refine ⟨hvals, hQ, fun {pBar xBar} hxBar hSub ↦ ?_⟩
  intro GAct S₀
  have hsubC : paramFanMap G pBar xBar ⊆ C :=
    mem_feasibleRegion_iff.mp (mem_argminSet_iff.mp hxBar).1
  have hexc0 : eExcess (paramFanMap G pBar xBar) C = 0 :=
    (eExcess_eq_zero_iff_subset hCcl).mpr hsubC
  have hGAct_eq : GAct = G := by
    ext T
    refine ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, ?_⟩⟩
    have hle : Metric.infEDist (T (pBar, xBar)) C ≤ eExcess (paramFanMap G pBar xBar) C :=
      infEDist_le_eExcess (mem_paramFanMap_iff.mpr ⟨T, hT, rfl⟩)
    rw [hexc0] at hle ⊢
    exact nonpos_iff_eq_zero.mp hle
  have hS₀_eq : S₀ = ⋃ T ∈ G, adjointCLM T '' (dualNormalCone C (T (pBar, xBar)) ∩
      Metric.closedBall (0 : StrongDual ℝ Y) 1) := by
    dsimp only [S₀]; rw [hGAct_eq]
  have hz_core : (pBar, xBar) ∈ SetValuedMap.core
      (fun z : P × X ↦ (fun T : (P × X) →L[ℝ] Y ↦ T z) '' G) C := by
    rw [SetValuedMap.mem_core_iff, ← paramFanMap_def]
    exact hsubC
  obtain ⟨hexc_conv, hexc_cl⟩ :=
    subdifferential_eExcess_compact_linear_of_mem_core hGne hGcpt hC0 hCconv hz_core
  have hparam_eq : (fun q : P × X ↦ (eExcess (paramFanMap G q.1 q.2) C : EReal)) =
      fun z : P × X ↦ (eExcess ((fun T : (P × X) →L[ℝ] Y ↦ T z) '' G) C : EReal) := by
    ext ⟨p, x⟩; rw [paramFanMap_def]
  rw [← hparam_eq, ← hS₀_eq] at hexc_conv hexc_cl
  refine ⟨hGAct_eq ▸ hGne, hGAct_eq, hexc_conv, hexc_cl, fun uStar ↦ ?_⟩
  rw [thm_3_6_subdifferential_optimalValue hQ hxBar hSub uStar, hexc_cl]

/-- **Counterexample for `README.md#formalization-notes` Item 2 (`main.tex` lines 1025–1042)**: on
$P = X = Y = \mathbb{R}$ with $C = [0, +\infty)$ and $\mathcal{G} = \{\mathrm{fst}\}$
($T(p, x) = p$), the joint operator satisfies $\inf_{T \in \mathcal{G}} \mathrm{sur}(T) = 1 > 0$
and $\mathrm{int}\bigl(\bigcap_{T \in \mathcal{G}} T^{-1}(C)\bigr) \ne \emptyset$, yet for
$p = -1$ the feasible set $\mathsf{R}(-1)$ is empty, $\mathrm{inc}(H_{\mathcal{G}}(-1, \cdot); x)
= 0$ for all $x \in \mathbb{R}$, and $\alpha_{H_{\mathcal{G}}} = 0$. -/
theorem parametric_fan_joint_surjective_infeasible_witness :
    let G : Set ((ℝ × ℝ) →L[ℝ] ℝ) := {ContinuousLinearMap.fst ℝ ℝ ℝ}
    let C : Set ℝ := Ici 0
    0 < (⨅ T ∈ G, exactSurjectionBound T) ∧
    (⨅ T ∈ G, exactSurjectionBound T) = 1 ∧
    (interior (⋂ T ∈ G, T ⁻¹' C)).Nonempty ∧
    feasibleRegion (paramFanMap G) C (-1) = ∅ ∧
    (∀ x : ℝ, exactCIncreaseBound (paramFanMap G (-1)) C x = 0) ∧
    problemCIncreaseInf (paramFanMap G) C = 0 := by
  intro G C
  have hsur_fst : exactSurjectionBound (ContinuousLinearMap.fst ℝ ℝ ℝ) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [exactSurjectionBound_def]
      refine sSup_le ?_
      rintro _ ⟨η, hη, hsub, rfl⟩
      have hmem : η ∈ closedBall (0 : ℝ) η := by
        rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg hη.le]
      obtain ⟨⟨p, x⟩, hpx, hp_eq⟩ := hsub hmem
      change p = η at hp_eq
      subst hp_eq
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        abs_of_pos hη] at hpx
      exact ENNReal.ofReal_le_one.mpr ((le_max_left _ _).trans hpx)
    · have hsub : closedBall (0 : ℝ) 1 ⊆
          (ContinuousLinearMap.fst ℝ ℝ ℝ) '' closedBall (0 : ℝ × ℝ) 1 := fun y hy ↦ by
        refine ⟨(y, 0), ?_, rfl⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
        rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
        simpa using hy
      simpa using ofReal_le_exactSurjectionBound zero_lt_one hsub
  have hsur_eq : (⨅ T ∈ G, exactSurjectionBound T) = 1 := by simp [G, hsur_fst]
  have hint : (interior (⋂ T ∈ G, T ⁻¹' C)).Nonempty := by
    refine ⟨(1, 0), mem_interior.mpr ⟨Metric.ball (1, 0) (1 / 2), ?_, isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro ⟨p, x⟩ hpx
    simp only [G, C, Set.mem_iInter, Set.mem_singleton_iff, forall_eq, Set.mem_preimage, mem_Ici]
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hpx
    have hp : |p - 1| < 1 / 2 := (le_max_left _ _).trans_lt hpx
    change 0 ≤ p
    linarith [(abs_lt.mp hp).1]
  have hfan_neg1 : paramFanMap G (-1) = fun _ : ℝ ↦ ({(-1 : ℝ)} : Set ℝ) := by
    ext x y; simp [paramFanMap_def, G]
  have hR_empty : feasibleRegion (paramFanMap G) C (-1) = ∅ := by
    ext x
    simp only [mem_feasibleRegion_iff, hfan_neg1, C, singleton_subset_iff, mem_Ici,
      mem_empty_iff_false, iff_false]
    norm_num
  have hinc0 : ∀ x : ℝ, exactCIncreaseBound (paramFanMap G (-1)) C x = 0 := fun x ↦ by
    rw [hfan_neg1, exactCIncreaseBound_eq_zero_iff]
    exact not_isMetricallyCIncreasingAt_const_real (-1) x
  have hprob0 : problemCIncreaseInf (paramFanMap G) C = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hn : ¬ paramFanMap G (-1) 0 ⊆ C := by
      rw [hfan_neg1]; simp [C]
    exact (problemCIncreaseInf_le_exactCIncreaseBound (paramFanMap G) C hn).trans_eq (hinc0 0)
  exact ⟨by rw [hsur_eq]; exact zero_lt_one, hsur_eq, hint, hR_empty, hinc0, hprob0⟩

/-- Generator set $\mathcal{G} = \{(-1, \lambda) : \lambda \in [1, 2]\} \subseteq
\mathcal{L}(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ of the Example 3.7 numerical benchmark
(`main.tex` line 1087). -/
def numexFanGen : Set ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (fun lam : ℝ ↦
    (-ContinuousLinearMap.id ℝ ℝ).coprod (lam • ContinuousLinearMap.id ℝ ℝ)) '' Icc (1 : ℝ) 2

lemma numexFanGen_def :
    numexFanGen = (fun lam : ℝ ↦
      (-ContinuousLinearMap.id ℝ ℝ).coprod (lam • ContinuousLinearMap.id ℝ ℝ)) '' Icc (1 : ℝ) 2 :=
  by rfl

@[simp, grind =] lemma mem_numexFanGen_iff {T : (ℝ × ℝ) →L[ℝ] ℝ} :
    T ∈ numexFanGen ↔ ∃ lam ∈ Icc (1 : ℝ) 2,
      (-ContinuousLinearMap.id ℝ ℝ).coprod (lam • ContinuousLinearMap.id ℝ ℝ) = T := Iff.rfl

/-- Objective function $\varphi(p, x) = |p| + x$ of the Example 3.7 numerical benchmark
(`main.tex` line 1091). -/
def numexObj (p x : ℝ) : ℝ := |p| + x

lemma numexObj_def (p x : ℝ) : numexObj p x = |p| + x := by rfl

private lemma mem_feasibleRegion_numex_iff (p x : ℝ) :
    x ∈ feasibleRegion (paramFanMap numexFanGen) (Ici 0) p ↔ max p (p / 2) ≤ x := by
  rw [mem_feasibleRegion_iff]
  refine ⟨fun h ↦ max_le ?_ ?_, fun h y hy ↦ ?_⟩
  · have h1 : -p + 1 * x ∈ paramFanMap numexFanGen p x := by
      refine mem_paramFanMap_iff.mpr ⟨_, mem_numexFanGen_iff.mpr ⟨1, ⟨le_rfl, one_le_two⟩, rfl⟩, ?_⟩
      simp [ContinuousLinearMap.coprod_apply]
    have hge : 0 ≤ -p + 1 * x := h h1
    linarith
  · have h2 : -p + 2 * x ∈ paramFanMap numexFanGen p x := by
      refine mem_paramFanMap_iff.mpr ⟨_, mem_numexFanGen_iff.mpr ⟨2, ⟨one_le_two, le_rfl⟩, rfl⟩, ?_⟩
      simp [ContinuousLinearMap.coprod_apply]
    have hge : 0 ≤ -p + 2 * x := h h2
    linarith
  · obtain ⟨T, hT, rfl⟩ := mem_paramFanMap_iff.mp hy
    obtain ⟨lam, ⟨hlam1, hlam2⟩, rfl⟩ := mem_numexFanGen_iff.mp hT
    change 0 ≤ -p + lam * x
    rcases le_or_gt 0 p with hp | hp
    · have hpx : p ≤ x := (le_max_left p (p / 2)).trans h
      have hx0 : 0 ≤ x := hp.trans hpx
      nlinarith
    · have hp2x : p / 2 ≤ x := (le_max_right p (p / 2)).trans h
      rcases le_or_gt 0 x with hx0 | hx0
      · nlinarith
      · nlinarith

private lemma areSubtransversalAt_numex_global (zBar : (ℝ × ℝ) × ℝ)
    (hzBar : zBar ∈ epigraphProd (fun p x ↦ (numexObj p x : EReal)) ∩
      (SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) ×ˢ
        (Set.univ : Set ℝ))) :
    AreSubtransversalAt (epigraphProd (fun p x ↦ (numexObj p x : EReal)))
      (SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) ×ˢ
        (Set.univ : Set ℝ)) zBar := by
  let A : Set ((ℝ × ℝ) × ℝ) := epigraphProd (fun p x ↦ (numexObj p x : EReal))
  let B : Set ((ℝ × ℝ) × ℝ) :=
    SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) ×ˢ (Set.univ : Set ℝ)
  refine (areSubtransversalAt_iff_exists_max_infDist A B zBar).mpr
    ⟨5, by norm_num, 1, zero_lt_one, fun z _ ↦ ?_⟩
  rcases z with ⟨⟨p, x⟩, r⟩
  let dA : ℝ := max 0 (|p| + x - r)
  let dB : ℝ := max 0 (max p (p / 2) - x)
  let x' : ℝ := x + dB
  let r' : ℝ := max r (|p| + x')
  let z' : (ℝ × ℝ) × ℝ := ((p, x'), r')
  have hdB0 : 0 ≤ dB := le_max_left _ _
  have hz'A : z' ∈ A := by
    rw [mem_epigraphProd_iff, numexObj_def, EReal.coe_le_coe_iff]
    exact le_max_right r (|p| + x')
  have hz'B : z' ∈ B := by
    refine ⟨SetValuedMap.mem_graph_iff.mpr ((mem_feasibleRegion_numex_iff p x').mpr ?_), trivial⟩
    have hle : max p (p / 2) - x ≤ dB := le_max_right _ _
    dsimp [x']; linarith
  have hdA_bd : dA ≤ 3 * Metric.infDist ((p, x), r) A := by
    refine max_le (mul_nonneg (by norm_num) Metric.infDist_nonneg) ?_
    have hdiv : (|p| + x - r) / 3 ≤ Metric.infDist ((p, x), r) A := by
      refine (Metric.le_infDist ⟨zBar, hzBar.1⟩).mpr fun ⟨⟨p₁, x₁⟩, r₁⟩ ha ↦ ?_
      have ha' : |p₁| + x₁ ≤ r₁ :=
        EReal.coe_le_coe_iff.mp (by simpa [A, mem_epigraphProd_iff, numexObj_def] using ha)
      let D : ℝ := dist ((p, x), r) ((p₁, x₁), r₁)
      have hD_eq : D = max (max |p - p₁| |x - x₁|) |r - r₁| := by
        simp [D, Prod.dist_eq, Real.dist_eq]
      have hpD : |p| - |p₁| ≤ D := (abs_sub_abs_le_abs_sub p p₁).trans
        (hD_eq ▸ (le_max_left |p - p₁| |x - x₁|).trans (le_max_left _ |r - r₁|))
      have hxD : x - x₁ ≤ D := (le_abs_self (x - x₁)).trans
        (hD_eq ▸ (le_max_right |p - p₁| |x - x₁|).trans (le_max_left _ |r - r₁|))
      have hrD : r₁ - r ≤ D := ((le_abs_self (r₁ - r)).trans_eq (abs_sub_comm r₁ r)).trans
        (hD_eq ▸ le_max_right (max |p - p₁| |x - x₁|) |r - r₁|)
      change (|p| + x - r) / 3 ≤ D
      linarith
    linarith
  have hdB_bd : dB ≤ 2 * Metric.infDist ((p, x), r) B := by
    refine max_le (mul_nonneg (by norm_num) Metric.infDist_nonneg) ?_
    have hdiv : (max p (p / 2) - x) / 2 ≤ Metric.infDist ((p, x), r) B := by
      refine (Metric.le_infDist ⟨zBar, hzBar.2⟩).mpr fun ⟨⟨p₁, x₁⟩, r₁⟩ hb ↦ ?_
      have hb' : max p₁ (p₁ / 2) ≤ x₁ :=
        (mem_feasibleRegion_numex_iff p₁ x₁).mp (SetValuedMap.mem_graph_iff.mp hb.1)
      let D : ℝ := dist ((p, x), r) ((p₁, x₁), r₁)
      have hD_eq : D = max (max |p - p₁| |x - x₁|) |r - r₁| := by
        simp [D, Prod.dist_eq, Real.dist_eq]
      have hpD : |p - p₁| ≤ D :=
        hD_eq ▸ (le_max_left |p - p₁| |x - x₁|).trans (le_max_left _ |r - r₁|)
      have hxD : x₁ - x ≤ D := ((le_abs_self (x₁ - x)).trans_eq (abs_sub_comm x₁ x)).trans
        (hD_eq ▸ (le_max_right |p - p₁| |x - x₁|).trans (le_max_left _ |r - r₁|))
      have hD0 : 0 ≤ D := dist_nonneg
      have hp1 : p₁ ≤ x₁ := (le_max_left _ _).trans hb'
      have hp2 : p₁ / 2 ≤ x₁ := (le_max_right _ _).trans hb'
      have h1 : p - x ≤ 2 * D := by linarith [le_abs_self (p - p₁)]
      have h2 : p / 2 - x ≤ 2 * D := by linarith [le_abs_self (p - p₁)]
      have hm : max p (p / 2) - x ≤ 2 * D := by
        rcases max_cases p (p / 2) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      change (max p (p / 2) - x) / 2 ≤ D
      linarith
    linarith
  let M : ℝ := max (Metric.infDist ((p, x), r) A) (Metric.infDist ((p, x), r) B)
  have hM0 : 0 ≤ M := Metric.infDist_nonneg.trans (le_max_left _ _)
  have hdA_M : dA ≤ 3 * M :=
    hdA_bd.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hdB_M : dB ≤ 2 * M :=
    hdB_bd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  change Metric.infDist ((p, x), r) (A ∩ B) ≤ 5 * M
  refine (Metric.infDist_le_dist_of_mem (⟨hz'A, hz'B⟩ : z' ∈ A ∩ B)).trans ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le (max_le ?_ ?_) ?_
  · simp [z', hM0]
  · simp only [z', x', Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg hdB0]
    linarith
  · simp only [z', Real.dist_eq]
    have hrr' : r ≤ r' := le_max_left r (|p| + x')
    rw [abs_of_nonpos (sub_nonpos.mpr hrr'), neg_sub]
    have hr'_sub : r' - r ≤ dA + dB := by
      dsimp [r', x']
      refine sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 (|p| + x - r)]) ?_)
      linarith [le_max_right 0 (|p| + x - r)]
    linarith

/-- **Example 3.7 numerical benchmark (`\label{eq:subdvalnumex}`, `main.tex` lines 1085–1307)**:
for $P = X = Y = \mathbb{R}$, $C = [0, +\infty)$, $\mathcal{G} = \{-1\} \times [1, 2]$
(`numexFanGen`), and $\varphi(p, x) = |p| + x$ (`numexObj`):
1. the problem is q.c.s.v.i.;
2. $\mathsf{R}(p) = [p, +\infty)$ for $p \ge 0$ and $[p/2, +\infty)$ for $p < 0$;
3. $\mathsf{Argmin}(p) = \{p\}$ for $p \ge 0$ and $\{p/2\}$ for $p < 0$;
4. $\mathsf{val}(p) = 2p$ for $p \ge 0$ and $-p/2$ for $p < 0$;
5. epigraph-graph subtransversality holds at $((\bar{p}, \bar{x}), \mathsf{val}(\bar{p}))$ for
   every $\bar{p} \in \mathbb{R}$;
6. at $(\bar{p}, \bar{x})$, both the conical hull slice
   $\{q^* \mid (q^*, -1) \in \mathrm{cone}(\overline{\mathrm{co}}\,S_0)\}$ and the value
   subdifferential $\partial\mathsf{val}(\bar{p})$ match the three-case evaluation in `main.tex`
   lines 1140–1307 (`{2}` for $\bar{p} > 0$, $[-1/2, 2]$ for $\bar{p} = 0$, and $\{-1/2\}$ for
   $\bar{p} < 0$). -/
theorem example_3_7_numex_all_cases :
    IsQCSVI numexObj (paramFanMap numexFanGen) (Ici (0 : ℝ)) ∧
    (∀ p : ℝ, feasibleRegion (paramFanMap numexFanGen) (Ici 0) p =
      if 0 ≤ p then Ici p else Ici (p / 2)) ∧
    (∀ p : ℝ, argminSet numexObj (paramFanMap numexFanGen) (Ici 0) p =
      if 0 ≤ p then {p} else {p / 2}) ∧
    (∀ p : ℝ, optimalValue numexObj (paramFanMap numexFanGen) (Ici 0) p =
      ((if 0 ≤ p then 2 * p else -(p / 2) : ℝ) : EReal)) ∧
    (∀ pBar : ℝ,
      let xBar : ℝ := if 0 ≤ pBar then pBar else pBar / 2
      let rBar : ℝ := if 0 ≤ pBar then 2 * pBar else -(pBar / 2)
      AreSubtransversalAt (epigraphProd (fun p x ↦ (numexObj p x : EReal)))
        (SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) ×ˢ
          (Set.univ : Set ℝ)) ((pBar, xBar), rBar)) ∧
    (∀ pBar : ℝ,
      let xBar : ℝ := if 0 ≤ pBar then pBar else pBar / 2
      let S₀ : Set (StrongDual ℝ (ℝ × ℝ)) := ⋃ T ∈ numexFanGen,
        adjointCLM T '' (dualNormalCone (Ici (0 : ℝ)) (T (pBar, xBar)) ∩
          Metric.closedBall (0 : StrongDual ℝ ℝ) 1)
      ((fun qStar : StrongDual ℝ ℝ ↦ qStar 1) ''
        {qStar : StrongDual ℝ ℝ |
          qStar.coprod (-ContinuousLinearMap.id ℝ ℝ) ∈
            ProperCone.conicHull (closure (convexHull ℝ S₀))} =
        if 0 < pBar then {(1 : ℝ)}
        else if pBar = 0 then Icc (1 / 2 : ℝ) 1
        else {(1 / 2 : ℝ)}) ∧
      ((fun uStar : StrongDual ℝ ℝ ↦ uStar 1) ''
        TauCeti.subdifferential (topDualPairing ℝ ℝ).flip
          (optimalValue numexObj (paramFanMap numexFanGen) (Ici 0)) pBar =
        if 0 < pBar then {(2 : ℝ)}
        else if pBar = 0 then Icc (-1 / 2 : ℝ) 2
        else {(-1 / 2 : ℝ)})) := by
  let genFn : ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun lam ↦
    (-ContinuousLinearMap.id ℝ ℝ).coprod (lam • ContinuousLinearMap.id ℝ ℝ)
  have hgen_cont : Continuous genFn := by
    rw [Metric.continuous_iff]
    intro lam ε hε
    refine ⟨ε, hε, fun lam' hlam' ↦ ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hlam'
    refine (ContinuousLinearMap.opNorm_le_bound (genFn lam' - genFn lam)
      (abs_nonneg (lam' - lam)) fun ⟨p, x⟩ ↦ ?_).trans_lt (by linarith)
    change |-p + lam' * x - (-p + lam * x)| ≤ |lam' - lam| * max |p| |x|
    rw [show -p + lam' * x - (-p + lam * x) = (lam' - lam) * x by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right |p| |x|) (abs_nonneg _)
  have hGne : numexFanGen.Nonempty :=
    ⟨genFn 1, mem_numexFanGen_iff.mpr ⟨1, ⟨le_rfl, one_le_two⟩, rfl⟩⟩
  have hGcpt : IsCompact numexFanGen := isCompact_Icc.image hgen_cont
  have hGconv : Convex ℝ numexFanGen := by
    rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ a b ha hb hab
    refine ⟨a * l₁ + b * l₂, (convex_Icc 1 2) hl₁ hl₂ ha hb hab, ?_⟩
    refine ContinuousLinearMap.ext fun ⟨p, x⟩ ↦ ?_
    change -p + (a * l₁ + b * l₂) * x = a * (-p + l₁ * x) + b * (-p + l₂ * x)
    calc -p + (a * l₁ + b * l₂) * x = (a + b) * (-p) + (a * l₁ + b * l₂) * x := by
          rw [hab, one_mul]
      _ = a * (-p + l₁ * x) + b * (-p + l₂ * x) := by ring
  have hφ_conv : ConvexOn ℝ Set.univ (fun q : ℝ × ℝ ↦ numexObj q.1 q.2) := by
    refine ⟨convex_univ, fun ⟨p₁, x₁⟩ _ ⟨p₂, x₂⟩ _ a b ha hb _ ↦ ?_⟩
    simp only [numexObj_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have habs : |a * p₁ + b * p₂| ≤ a * |p₁| + b * |p₂| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  have hφ_cont : Continuous (fun q : ℝ × ℝ ↦ numexObj q.1 q.2) :=
    continuous_fst.abs.add continuous_snd
  let GX : Set (ℝ →L[ℝ] ℝ) :=
    (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T.comp (.inr ℝ ℝ ℝ)) '' numexFanGen
  have hGX_mem : ∀ Λ ∈ GX, ∃ lam ∈ Icc (1 : ℝ) 2, Λ = lam • ContinuousLinearMap.id ℝ ℝ := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨lam, hlam, rfl⟩ := mem_numexFanGen_iff.mp hT
    exact ⟨lam, hlam, ContinuousLinearMap.ext fun x ↦ by simp⟩
  have hsur : 0 < ⨅ Λ ∈ GX, exactSurjectionBound Λ := by
    refine lt_of_lt_of_le zero_lt_one (le_iInf₂ fun Λ hΛ ↦ ?_)
    obtain ⟨lam, ⟨hlam1, _⟩, rfl⟩ := hGX_mem Λ hΛ
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
    have hsub : closedBall (0 : ℝ) 1 ⊆
        (lam • ContinuousLinearMap.id ℝ ℝ) '' closedBall (0 : ℝ) 1 := fun y hy ↦ by
      refine ⟨y / lam, ?_, by simp [mul_div_cancel₀ y hlam_pos.ne']⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy ⊢
      rw [abs_div, abs_of_pos hlam_pos]
      exact div_le_one_of_le₀ (hy.trans hlam1) hlam_pos.le
    simpa using ofReal_le_exactSurjectionBound zero_lt_one hsub
  have hint : (interior (⋂ Λ ∈ GX, Λ ⁻¹' Ici (0 : ℝ))).Nonempty := by
    refine ⟨1, mem_interior.mpr ⟨Metric.ball 1 (1 / 2), ?_, isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro Λ hΛ
    obtain ⟨lam, ⟨hlam1, _⟩, rfl⟩ := hGX_mem Λ hΛ
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx_pos : 0 < x := by linarith [(abs_lt.mp hx).1]
    change 0 ≤ lam * x
    exact mul_nonneg (zero_le_one.trans hlam1) hx_pos.le
  have hEx := example_3_7_parametric_fan_qcsvi_and_subdiff hGne hGconv hGcpt
    (le_rfl : (0 : ℝ) ∈ Ici 0) isClosed_Ici (convex_Ici 0) (fun _ ht _ hc ↦ mul_nonneg ht hc)
    hφ_conv hφ_cont hsur hint
  have hQ : IsQCSVI numexObj (paramFanMap numexFanGen) (Ici 0) := hEx.2.1
  have hmax_if : ∀ p : ℝ, max p (p / 2) = if 0 ≤ p then p else p / 2 := fun p ↦ by
    split_ifs with hp
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have hR_eq : ∀ p : ℝ, feasibleRegion (paramFanMap numexFanGen) (Ici 0) p =
      if 0 ≤ p then Ici p else Ici (p / 2) := fun p ↦ by
    ext x
    rw [mem_feasibleRegion_numex_iff, hmax_if]
    split_ifs <;> rfl
  have hval_real : ∀ p : ℝ, numexObj p (if 0 ≤ p then p else p / 2) =
      if 0 ≤ p then 2 * p else -(p / 2) := fun p ↦ by
    rw [numexObj_def]
    split_ifs with hp
    · rw [abs_of_nonneg hp]; ring
    · rw [abs_of_neg (lt_of_not_ge hp)]; ring
  have harg_eq : ∀ p : ℝ, argminSet numexObj (paramFanMap numexFanGen) (Ici 0) p =
      if 0 ≤ p then {p} else {p / 2} := fun p ↦ by
    let x₀ : ℝ := if 0 ≤ p then p else p / 2
    have hx₀_mem : x₀ ∈ feasibleRegion (paramFanMap numexFanGen) (Ici 0) p := by
      rw [mem_feasibleRegion_numex_iff, hmax_if]
    have hset : (if 0 ≤ p then ({p} : Set ℝ) else {p / 2}) = {x₀} := by
      dsimp [x₀]; split_ifs <;> rfl
    rw [hset]
    ext x
    rw [mem_argminSet_iff_forall_le, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx_feas, hle⟩ ↦ ?_, fun hxeq ↦ ?_⟩
    · rw [mem_feasibleRegion_numex_iff, hmax_if] at hx_feas
      have h1 : x ≤ x₀ := by
        have := hle x₀ hx₀_mem
        rw [numexObj_def, numexObj_def] at this; linarith
      exact le_antisymm h1 hx_feas
    · subst hxeq
      refine ⟨hx₀_mem, fun z hz ↦ ?_⟩
      rw [mem_feasibleRegion_numex_iff, hmax_if] at hz
      rw [numexObj_def, numexObj_def]; linarith
  have hval_eq : ∀ p : ℝ, optimalValue numexObj (paramFanMap numexFanGen) (Ici 0) p =
      ((if 0 ≤ p then 2 * p else -(p / 2) : ℝ) : EReal) := fun p ↦ by
    let x₀ : ℝ := if 0 ≤ p then p else p / 2
    have hx₀_arg : x₀ ∈ argminSet numexObj (paramFanMap numexFanGen) (Ici 0) p := by
      rw [harg_eq]; dsimp [x₀]; split_ifs <;> rfl
    rw [← (mem_argminSet_iff.mp hx₀_arg).2, hval_real]
  have hSub_all : ∀ pBar : ℝ,
      let xBar : ℝ := if 0 ≤ pBar then pBar else pBar / 2
      let rBar : ℝ := if 0 ≤ pBar then 2 * pBar else -(pBar / 2)
      AreSubtransversalAt (epigraphProd (fun p x ↦ (numexObj p x : EReal)))
        (SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) ×ˢ
          (Set.univ : Set ℝ)) ((pBar, xBar), rBar) := fun pBar ↦ by
    intro xBar rBar
    refine areSubtransversalAt_numex_global ((pBar, xBar), rBar) ⟨?_, ?_⟩
    · rw [mem_epigraphProd_iff, EReal.coe_le_coe_iff]
      exact (hval_real pBar).le
    · refine ⟨SetValuedMap.mem_graph_iff.mpr ?_, trivial⟩
      rw [mem_feasibleRegion_numex_iff, hmax_if]
  refine ⟨hQ, hR_eq, harg_eq, hval_eq, hSub_all, fun pBar ↦ ?_⟩
  intro xBar S₀
  have hxBar_arg : xBar ∈ argminSet numexObj (paramFanMap numexFanGen) (Ici 0) pBar := by
    rw [harg_eq]; dsimp [xBar]; split_ifs <;> rfl
  have hSub_bar : AreSubtransversalAt (epigraphProd (fun p x ↦ (numexObj p x : EReal)))
      (SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) ×ˢ
        (Set.univ : Set ℝ)) ((pBar, xBar), numexObj pBar xBar) := by
    rw [show numexObj pBar xBar = if 0 ≤ pBar then 2 * pBar else -(pBar / 2) from hval_real pBar]
    exact hSub_all pBar
  obtain ⟨_, hGAct_eq, _, hexc_cl, _⟩ := hEx.2.2 hxBar_arg hSub_bar
  rw [hGAct_eq] at hexc_cl
  obtain ⟨α, _, h1_lt, hα_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (show (1 : ℝ≥0∞) < problemCIncreaseInf (paramFanMap numexFanGen) (Ici 0) from
      (isQCSVI_iff.mp hQ).2.2.2.2.2.2.2.2.2.2)
  have hα : 1 < α := by simpa using h1_lt
  obtain ⟨_, _, _, hEB⟩ := thm_2_8_continuous_selection_and_global_error_bound
    (le_rfl : (0 : ℝ) ∈ Ici 0) isClosed_Ici (convex_Ici 0) (fun _ ht _ hc ↦ mul_nonneg ht hc)
    (fun p ↦ ⟨0, isCBounded_paramFanMap hGcpt (Ici 0) p 0⟩)
    (lowerHemicontinuous_paramFanMap_snd numexFanGen)
    (isCConcave_paramFanMap_snd numexFanGen le_rfl)
    (isHausdorffCUSC_paramFanMap_fst hGcpt le_rfl)
    (isQCSVI_iff.mp hQ).2.2.2.2.2.2.2.2.2.2
  have hR_core_eq : feasibleRegion (paramFanMap numexFanGen) (Ici 0) =
      fun p ↦ SetValuedMap.core (paramFanMap numexFanGen p) (Ici 0) :=
    funext fun p ↦ feasibleRegion_def _ _ p
  have hxBar_core : xBar ∈ SetValuedMap.core (paramFanMap numexFanGen pBar) (Ici 0) := by
    rw [← feasibleRegion_def]; exact (mem_argminSet_iff.mp hxBar_arg).1
  have hmem_gr : (pBar, xBar) ∈
      SetValuedMap.graph (fun p ↦ SetValuedMap.core (paramFanMap numexFanGen p) (Ici 0)) :=
    SetValuedMap.mem_graph_iff.mpr hxBar_core
  have hcone_eq : dualNormalCone
      (SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0))) (pBar, xBar) =
      ProperCone.conicHull (closure (convexHull ℝ S₀)) := by
    rw [hR_core_eq]
    exact (dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess hmem_gr hα
      fun p x ↦ by rw [← feasibleRegion_def]; exact hEB α hα hα_lt p x).trans
      (congrArg ProperCone.conicHull hexc_cl)
  have hdual_apply : ∀ (ℓ : StrongDual ℝ ℝ) (h : ℝ), ℓ h = ℓ 1 * h := fun ℓ h ↦ by
    calc ℓ h = ℓ (h • (1 : ℝ)) := by simp
      _ = h * ℓ 1 := by rw [map_smul, smul_eq_mul]
      _ = ℓ 1 * h := mul_comm _ _
  have hcone_iff : ∀ qStar : StrongDual ℝ ℝ,
      qStar.coprod (-ContinuousLinearMap.id ℝ ℝ) ∈
        ProperCone.conicHull (closure (convexHull ℝ S₀)) ↔
        ∀ p : ℝ, qStar 1 * (p - pBar) ≤ max p (p / 2) - xBar := fun qStar ↦ by
    rw [← hcone_eq, mem_dualNormalCone_iff]
    have hmem_bar : (pBar, xBar) ∈
        SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) :=
      SetValuedMap.mem_graph_iff.mpr (mem_argminSet_iff.mp hxBar_arg).1
    refine ⟨fun ⟨_, hle⟩ p ↦ ?_, fun hle ↦ ⟨hmem_bar, fun ⟨p, x⟩ hpx ↦ ?_⟩⟩
    · have hp_mem : (p, max p (p / 2)) ∈
          SetValuedMap.graph (feasibleRegion (paramFanMap numexFanGen) (Ici 0)) :=
        SetValuedMap.mem_graph_iff.mpr ((mem_feasibleRegion_numex_iff p _).mpr le_rfl)
      have h1 := hle (p, max p (p / 2)) hp_mem
      change qStar (p - pBar) + -(max p (p / 2) - xBar) ≤ 0 at h1
      rw [hdual_apply qStar (p - pBar)] at h1
      linarith
    · have hx_ge : max p (p / 2) ≤ x :=
        (mem_feasibleRegion_numex_iff p x).mp (SetValuedMap.mem_graph_iff.mp hpx)
      change qStar (p - pBar) + -(x - xBar) ≤ 0
      rw [hdual_apply qStar (p - pBar)]
      linarith [hle p]
  have hcone_eval :
      (fun qStar : StrongDual ℝ ℝ ↦ qStar 1) ''
        {qStar : StrongDual ℝ ℝ |
          qStar.coprod (-ContinuousLinearMap.id ℝ ℝ) ∈
            ProperCone.conicHull (closure (convexHull ℝ S₀))} =
        if 0 < pBar then {(1 : ℝ)}
        else if pBar = 0 then Icc (1 / 2 : ℝ) 1
        else {(1 / 2 : ℝ)} := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, hcone_iff]
    have hex_q : (∃ qStar : StrongDual ℝ ℝ,
        (∀ p : ℝ, qStar 1 * (p - pBar) ≤ max p (p / 2) - xBar) ∧ qStar 1 = q) ↔
        ∀ p : ℝ, q * (p - pBar) ≤ max p (p / 2) - xBar :=
      ⟨fun ⟨_, h, hq⟩ ↦ hq ▸ h,
       fun h ↦ ⟨q • ContinuousLinearMap.id ℝ ℝ, by simpa using h, by simp⟩⟩
    rw [hex_q]
    split_ifs with hp_pos hp_zero
    · have hxBar_eq : xBar = pBar := by simp [xBar, hp_pos.le]
      rw [hxBar_eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ le_antisymm ?_ ?_, fun hq p ↦ ?_⟩
      · have h1 := h (pBar + 1)
        rw [max_eq_left (by linarith)] at h1; linarith
      · have h2 := h (pBar / 2)
        rw [max_eq_left (by linarith)] at h2
        nlinarith
      · subst hq; linarith [le_max_left p (p / 2)]
    · subst hp_zero
      have hxBar_eq : xBar = 0 := by simp [xBar]
      rw [hxBar_eq, Set.mem_Icc]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hq1, hq2⟩ p ↦ ?_⟩
      · have h1 := h (-2); norm_num at h1; linarith
      · have h2 := h 1; norm_num at h2; linarith
      · rw [sub_zero, sub_zero]
        rcases le_or_gt 0 p with hp | hp
        · rw [max_eq_left (by linarith)]; nlinarith
        · rw [max_eq_right (by linarith)]; nlinarith
    · have hp_neg : pBar < 0 := lt_of_le_of_ne (le_of_not_gt hp_pos) hp_zero
      have hxBar_eq : xBar = pBar / 2 := by simp [xBar, not_le.mpr hp_neg]
      rw [hxBar_eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ le_antisymm ?_ ?_, fun hq p ↦ ?_⟩
      · have h1 := h 0; norm_num at h1; nlinarith
      · have h2 := h (2 * pBar)
        rw [max_eq_right (by linarith)] at h2; nlinarith
      · subst hq; linarith [le_max_right p (p / 2)]
  let v : ℝ → ℝ := fun p ↦ if 0 ≤ p then 2 * p else -(p / 2)
  have hval_fun : optimalValue numexObj (paramFanMap numexFanGen) (Ici 0) =
      fun p ↦ (v p : EReal) := funext hval_eq
  have hval_sub :
      (fun uStar : StrongDual ℝ ℝ ↦ uStar 1) ''
        TauCeti.subdifferential (topDualPairing ℝ ℝ).flip
          (optimalValue numexObj (paramFanMap numexFanGen) (Ici 0)) pBar =
        if 0 < pBar then {(2 : ℝ)}
        else if pBar = 0 then Icc (-1 / 2 : ℝ) 2
        else {(-1 / 2 : ℝ)} := by
    rw [hval_fun]
    ext m
    simp only [Set.mem_image]
    have hex_m : (∃ uStar : StrongDual ℝ ℝ,
        uStar ∈ TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (fun p ↦ (v p : EReal)) pBar ∧
          uStar 1 = m) ↔
        ∀ p : ℝ, v pBar + m * (p - pBar) ≤ v p := by
      refine ⟨fun ⟨uStar, hu, hm⟩ p ↦ ?_, fun h ↦
        ⟨m • ContinuousLinearMap.id ℝ ℝ, ?_, by simp⟩⟩
      · have hp := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ ℝ).flip v).mp hu p
        change v pBar + uStar (p - pBar) ≤ v p at hp
        rwa [hdual_apply uStar (p - pBar), hm] at hp
      · rw [TauCeti.mem_subdifferential_coe_iff]
        intro p
        simpa using h p
    rw [hex_m]
    split_ifs with hp_pos hp_zero
    · have hv_bar : v pBar = 2 * pBar := by simp [v, hp_pos.le]
      rw [hv_bar, Set.mem_singleton_iff]
      refine ⟨fun h ↦ le_antisymm ?_ ?_, fun hm p ↦ ?_⟩
      · have h1 := h (pBar + 1)
        have hv1 : v (pBar + 1) = 2 * (pBar + 1) := by simp [v, show 0 ≤ pBar + 1 by linarith]
        rw [hv1] at h1; linarith
      · have h2 := h (pBar / 2)
        have hv2 : v (pBar / 2) = 2 * (pBar / 2) := by simp [v, show 0 ≤ pBar / 2 by linarith]
        rw [hv2] at h2; nlinarith
      · subst hm
        dsimp [v]; split_ifs with hp <;> linarith
    · subst hp_zero
      have hv_bar : v 0 = 0 := by simp [v]
      rw [hv_bar, Set.mem_Icc]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hm1, hm2⟩ p ↦ ?_⟩
      · have h1 := h (-2)
        have hv1 : v (-2) = 1 := by dsimp [v]; norm_num
        rw [hv1] at h1; linarith
      · have h2 := h 1
        have hv2 : v 1 = 2 := by dsimp [v]; norm_num
        rw [hv2] at h2; linarith
      · rw [zero_add, sub_zero]
        dsimp [v]; split_ifs with hp
        · nlinarith
        · nlinarith
    · have hp_neg : pBar < 0 := lt_of_le_of_ne (le_of_not_gt hp_pos) hp_zero
      have hv_bar : v pBar = -(pBar / 2) := by simp [v, not_le.mpr hp_neg]
      rw [hv_bar, Set.mem_singleton_iff]
      refine ⟨fun h ↦ le_antisymm ?_ ?_, fun hm p ↦ ?_⟩
      · have h1 := h 0
        have hv1 : v 0 = 0 := by simp [v]
        rw [hv1] at h1; nlinarith
      · have h2 := h (2 * pBar)
        have hv2 : v (2 * pBar) = -(2 * pBar / 2) := by simp [v, show ¬ 0 ≤ 2 * pBar by linarith]
        rw [hv2] at h2; nlinarith
      · subst hm
        dsimp [v]; split_ifs with hp <;> linarith
  exact ⟨hcone_eval, hval_sub⟩

end ParametricFanAndNumericalExample

end Papers.arxiv_2412_04155

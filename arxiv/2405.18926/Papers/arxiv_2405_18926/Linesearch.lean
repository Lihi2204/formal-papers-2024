module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RootNewton

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Newton Line-Search Segments and Gradient-Regulated Line Search

Parameter-free Gradient-Regulated Line Search (`GRLS`) and its global
$\mathcal{O}(k^{-(q - 1)})$ convergence guarantees across unknown Hölder smoothness parameters
$q \in [2, 4]$ on `EuclideanSpace ℝ (Fin d)` (`UN.tex`,
`arXiv:2405.18926v1`).

## Main declarations

- **Newton line-search segments**:
  - `Papers.arxiv_2405_18926.newtonSegmentOn`, `Papers.arxiv_2405_18926.newtonSegment`,
    `Papers.arxiv_2405_18926.self_mem_newtonSegment`,
    `Papers.arxiv_2405_18926.isCompact_newtonSegmentOn`,
    `Papers.arxiv_2405_18926.isCompact_newtonSegment`,
    `Papers.arxiv_2405_18926.convex_newtonSegmentOn`,
    `Papers.arxiv_2405_18926.convex_newtonSegment`,
    `Papers.arxiv_2405_18926.rnStep_mem_newtonSegment`.
- **Gradient-Regulated Line Search (`GRLS`) and Corollary 1**:
  - `Papers.arxiv_2405_18926.IsGRLSStep`, `Papers.arxiv_2405_18926.isGRLSStep_iff_isMinOn_div`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.exists_isGRLSStep`,
    `Papers.arxiv_2405_18926.grlsStep`, `Papers.arxiv_2405_18926.grlsSeq`,
    `Papers.arxiv_2405_18926.IsGRLSSeq`,
    `Papers.arxiv_2405_18926.IsGRLSStep.decrease_ge`,
    `Papers.arxiv_2405_18926.IsGRLSSeq.hasOneStepDecrease`,
    `Papers.arxiv_2405_18926.rateTermSimplify`,
    `Papers.arxiv_2405_18926.IsGRLSSeq.suboptimality_le`,
    `Papers.arxiv_2405_18926.IsGRLSSeq.suboptimality_le_ciInf`,
    `Papers.arxiv_2405_18926.suboptimality_grlsSeq_le_ciInf`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 5 (`\label{eq:grls}`,
    lines 541–566).

## Formalization notes

- **Inherited placement of `γ⁻¹` in Corollary 1 (`UN.tex`, line 559, `arXiv:2405.18926v1`)**:
  Corollary 1 invokes Lemma 6, so the sublinear rate numerator
  carries `γ⁻¹` rather than `γ` (see `RateLemma.lean`).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Newton line-search segments and Gradient-Regulated Line Search (`GRLS`) -/

section GRLS

variable {d : ℕ}

/-- Newton search segment `{x - α • newtonDir f x | α ∈ [α_low, α_up]}` at `x`. -/
noncomputable def newtonSegmentOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α_low α_up : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun α : ℝ ↦ x - α • newtonDir f x) '' Icc α_low α_up

lemma newtonSegmentOn_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α_low α_up : ℝ) :
    newtonSegmentOn f x α_low α_up = (fun α : ℝ ↦ x - α • newtonDir f x) '' Icc α_low α_up := by
  unfold newtonSegmentOn; rfl

@[grind =]
lemma mem_newtonSegmentOn_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} {α_low α_up : ℝ} :
    y ∈ newtonSegmentOn f x α_low α_up ↔
      ∃ α ∈ Icc α_low α_up, x - α • newtonDir f x = y := by
  rw [newtonSegmentOn_def, mem_image]

/-- Unit-interval Newton search segment `{x - α • newtonDir f x | α ∈ [0, 1]}` at `x`. -/
noncomputable def newtonSegment (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  newtonSegmentOn f x 0 1

lemma newtonSegment_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonSegment f x = newtonSegmentOn f x 0 1 := by
  unfold newtonSegment; rfl

@[grind =]
lemma mem_newtonSegment_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ newtonSegment f x ↔ ∃ α ∈ Icc (0 : ℝ) 1, x - α • newtonDir f x = y := by
  rw [newtonSegment_def, mem_newtonSegmentOn_iff]

/-- The base point `x` (`α = 0`) belongs to `newtonSegment f x`. -/
theorem self_mem_newtonSegment (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : x ∈ newtonSegment f x :=
  mem_newtonSegment_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- For `0 ≤ M_q`, the Root Newton step `rnStep f q M_q x` belongs to `newtonSegment f x`. -/
theorem rnStep_mem_newtonSegment (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) {M_q : ℝ}
    (hM : 0 ≤ M_q) (x : EuclideanSpace ℝ (Fin d)) :
    rnStep f q M_q x ∈ newtonSegment f x :=
  mem_newtonSegment_iff.mpr ⟨rnStepsize f q M_q x,
    ⟨(rnStepsize_pos f q hM x).le, rnStepsize_le_one f q hM x⟩, (rnStep_def f q M_q x).symm⟩

/-- Compactness of `newtonSegmentOn f x α_low α_up`. -/
theorem isCompact_newtonSegmentOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α_low α_up : ℝ) :
    IsCompact (newtonSegmentOn f x α_low α_up) := by
  rw [newtonSegmentOn_def]
  exact isCompact_Icc.image (continuous_const.sub (continuous_id.smul continuous_const))

/-- Compactness of `newtonSegment f x`. -/
theorem isCompact_newtonSegment (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsCompact (newtonSegment f x) := by
  rw [newtonSegment_def]
  exact isCompact_newtonSegmentOn f x 0 1

/-- Convexity of `newtonSegmentOn f x α_low α_up`. -/
theorem convex_newtonSegmentOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α_low α_up : ℝ) :
    Convex ℝ (newtonSegmentOn f x α_low α_up) := by
  rintro _ ⟨α₁, hα₁, rfl⟩ _ ⟨α₂, hα₂, rfl⟩ a b ha hb hab
  refine ⟨a * α₁ + b * α₂, convex_Icc α_low α_up hα₁ hα₂ ha hb hab, ?_⟩
  calc x - (a * α₁ + b * α₂) • newtonDir f x
      = (a + b) • x - (a * α₁ + b * α₂) • newtonDir f x := by rw [hab, one_smul]
    _ = a • (x - α₁ • newtonDir f x) + b • (x - α₂ • newtonDir f x) := by
      simp only [add_smul, smul_sub, mul_smul]; abel

/-- Convexity of `newtonSegment f x`. -/
theorem convex_newtonSegment (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (newtonSegment f x) := by
  rw [newtonSegment_def]
  exact convex_newtonSegmentOn f x 0 1

/-- Totalization-safe optimality predicate for Gradient-Regulated Line Search:
`x_next` lies in `newtonSegment f x`, does not increase `f`, and minimizes
`(f y - f x) / ‖∇f(y)‖_x^{*2}` in cross-multiplied form across `newtonSegment f x` (handling points
where `∇f(y) = 0` without division-by-zero distortion). -/
def IsGRLSStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_next : EuclideanSpace ℝ (Fin d)) : Prop :=
  x_next ∈ newtonSegment f x ∧ f x_next ≤ f x ∧
    ∀ y ∈ newtonSegment f x,
      (f x_next - f x) * localDualNorm f x (gradient f y) ^ 2 ≤
        (f y - f x) * localDualNorm f x (gradient f x_next) ^ 2

lemma isGRLSStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_next : EuclideanSpace ℝ (Fin d)) :
    IsGRLSStep f x x_next =
      (x_next ∈ newtonSegment f x ∧ f x_next ≤ f x ∧
        ∀ y ∈ newtonSegment f x,
          (f x_next - f x) * localDualNorm f x (gradient f y) ^ 2 ≤
            (f y - f x) * localDualNorm f x (gradient f x_next) ^ 2) := by
  unfold IsGRLSStep; rfl

@[grind =]
lemma isGRLSStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x_next : EuclideanSpace ℝ (Fin d)} :
    IsGRLSStep f x x_next ↔
      x_next ∈ newtonSegment f x ∧ f x_next ≤ f x ∧
        ∀ y ∈ newtonSegment f x,
          (f x_next - f x) * localDualNorm f x (gradient f y) ^ 2 ≤
            (f y - f x) * localDualNorm f x (gradient f x_next) ^ 2 := by
  rw [isGRLSStep_def]

/-- Equivalence between `IsGRLSStep` and minimizing the literal quotient
`y ↦ (f y - f x) / localDualNorm f x (gradient f y) ^ 2` on `newtonSegment f x` whenever the
gradient does not vanish along `newtonSegment f x`. -/
theorem isGRLSStep_iff_isMinOn_div {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y ∈ newtonSegment f x, gradient f y ≠ 0) :
    IsGRLSStep f x x_next ↔
      x_next ∈ newtonSegment f x ∧
        IsMinOn (fun y ↦ (f y - f x) / localDualNorm f x (gradient f y) ^ 2)
          (newtonSegment f x) x_next := by
  rw [isGRLSStep_iff, isMinOn_iff]
  have hpos : ∀ y ∈ newtonSegment f x, 0 < localDualNorm f x (gradient f y) ^ 2 := fun y hy ↦
    sq_pos_of_pos ((hf.localDualNorm_pos_iff x).mpr (hgrad y hy))
  constructor
  · rintro ⟨hmem, -, hopt⟩
    refine ⟨hmem, fun y hy ↦ ?_⟩
    exact (div_le_div_iff₀ (hpos x_next hmem) (hpos y hy)).mpr (hopt y hy)
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem, ?_, fun y hy ↦ ?_⟩
    · have hx := hmin x (self_mem_newtonSegment f x)
      rw [sub_self, zero_div] at hx
      have hle : f x_next - f x ≤ 0 :=
        ((div_nonpos_iff.mp hx).resolve_left fun h ↦ absurd h.2 (not_le_of_gt (hpos x_next hmem))).1
      linarith
    · exact (div_le_div_iff₀ (hpos x_next hmem) (hpos y hy)).mp (hmin y hy)

private lemma continuous_localDualNorm_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ localDualNorm f x (gradient f y)) := by
  have hcg : Continuous (gradient f) :=
    Differentiable.continuous fun z ↦ differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      ((hf.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
  simp only [localDualNorm_def, dualOpNormCLM_def]
  exact Real.continuous_sqrt.comp (hcg.inner ((invCLM (gradHessian f x)).continuous.comp hcg))

private lemma isMinOn_univ_of_gradient_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {y : EuclideanSpace ℝ (Fin d)} (hy : gradient f y = 0) :
    IsMinOn f Set.univ y := by
  rw [isMinOn_iff]
  intro z _
  have h := hf.sub_le_inner_gradient y z
  rw [hy, inner_zero_left] at h
  exact sub_nonpos.mp h

/-- Unconditional existence of a `GRLS` step for any `HasPosDefHessian f`. -/
theorem HasPosDefHessian.exists_isGRLSStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ x_next, IsGRLSStep f x x_next := by
  by_cases hzero : ∃ y ∈ newtonSegment f x, gradient f y = 0
  · obtain ⟨y₀, hy₀_mem, hy₀_grad⟩ := hzero
    refine ⟨y₀, isGRLSStep_iff.mpr ⟨hy₀_mem, ?_, fun y _ ↦ ?_⟩⟩
    · exact isMinOn_univ_of_gradient_eq_zero hf hy₀_grad (mem_univ x)
    · have hfy : f y₀ - f x ≤ 0 :=
        sub_nonpos.mpr (isMinOn_univ_of_gradient_eq_zero hf hy₀_grad (mem_univ x))
      simp only [hy₀_grad, localDualNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hfy (sq_nonneg _)
  · push Not at hzero
    have hcont_den : ContinuousOn (fun y ↦ localDualNorm f x (gradient f y) ^ 2)
        (newtonSegment f x) :=
      ((continuous_localDualNorm_gradient hf x).pow 2).continuousOn
    have hne_den : ∀ y ∈ newtonSegment f x, localDualNorm f x (gradient f y) ^ 2 ≠ 0 :=
      fun y hy ↦ (sq_pos_of_pos ((hf.localDualNorm_pos_iff x).mpr (hzero y hy))).ne'
    have hcont_q : ContinuousOn
        (fun y ↦ (f y - f x) / localDualNorm f x (gradient f y) ^ 2) (newtonSegment f x) :=
      (hf.contDiff.continuous.sub continuous_const).continuousOn.div hcont_den hne_den
    obtain ⟨x_next, hmem, hmin⟩ := (isCompact_newtonSegment f x).exists_isMinOn
      ⟨x, self_mem_newtonSegment f x⟩ hcont_q
    exact ⟨x_next, (isGRLSStep_iff_isMinOn_div hf hzero).mpr ⟨hmem, hmin⟩⟩

/-- Canonical `GRLS` step operator: chooses an `IsGRLSStep` point when one
exists, defaulting to `x` otherwise. -/
noncomputable def grlsStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ x_next, IsGRLSStep f x x_next then Classical.choose h else x

lemma grlsStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    grlsStep f x = by
      classical
      exact if h : ∃ x_next, IsGRLSStep f x x_next then Classical.choose h else x := by
  unfold grlsStep; rfl

/-- Under `HasPosDefHessian f`, `grlsStep f x` satisfies `IsGRLSStep f x (grlsStep f x)`. -/
theorem HasPosDefHessian.isGRLSStep_grlsStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    IsGRLSStep f x (grlsStep f x) := by
  classical
  have hex := hf.exists_isGRLSStep x
  rw [grlsStep_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Iterate sequence generated by `grlsStep` starting from `x₀`. -/
noncomputable def grlsSeq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => grlsStep f (grlsSeq f x₀ k)

@[simp]
lemma grlsSeq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : grlsSeq f x₀ 0 = x₀ := by
  unfold grlsSeq; rfl

@[simp]
lemma grlsSeq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    grlsSeq f x₀ (k + 1) = grlsStep f (grlsSeq f x₀ k) := by
  conv_lhs => unfold grlsSeq

/-- Predicate characterizing any iterate sequence `x : ℕ → EuclideanSpace ℝ (Fin d)` generated by
Gradient-Regulated Line Search. -/
def IsGRLSSeq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, IsGRLSStep f (x k) (x (k + 1))

lemma isGRLSSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsGRLSSeq f x = ∀ k : ℕ, IsGRLSStep f (x k) (x (k + 1)) := by
  unfold IsGRLSSeq; rfl

@[grind =]
lemma isGRLSSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsGRLSSeq f x ↔ ∀ k : ℕ, IsGRLSStep f (x k) (x (k + 1)) := by
  rw [isGRLSSeq_def]

/-- Under `HasPosDefHessian f`, `grlsSeq f x₀` satisfies `IsGRLSSeq f (grlsSeq f x₀)`. -/
theorem HasPosDefHessian.isGRLSSeq_grlsSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsGRLSSeq f (grlsSeq f x₀) :=
  isGRLSSeq_iff.mpr fun k ↦ by rw [grlsSeq_succ]; exact hf.isGRLSStep_grlsStep _

/-- Parameter-free single-step decrease for `GRLS`: any `IsGRLSStep f x x_next` achieves the Root
Newton decrease inequality simultaneously for every valid smoothness pair `(q, M_q)` (`0 < M_q`)
without knowing `q` or `M_q`. -/
theorem IsGRLSStep.decrease_ge {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x_next : EuclideanSpace ℝ (Fin d)} (hstep : IsGRLSStep f x x_next)
    {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) :
    (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1)) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) ≤
      f x - f x_next := by
  obtain ⟨-, hfx, hopt⟩ := isGRLSStep_iff.mp hstep
  let y := rnStep f q M_q x
  have hy_mem : y ∈ newtonSegment f x := rnStep_mem_newtonSegment f q hM.le x
  have hcomp := hopt y hy_mem
  have hrn := hf.rnStep_decrease_ge hM x
  let c₅ : ℝ := (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))
  let g_pow : ℝ := localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))
  have hc₅_pos : 0 < c₅ := by dsimp [c₅]; positivity
  have hg_nonneg : 0 ≤ g_pow := Real.rpow_nonneg (localDualNorm_nonneg _ _ _) _
  rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f y)) with hy0 | hy_pos
  · have hgy0 : gradient f y = 0 :=
      (hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp hy0.symm
    have hfy_le : f y ≤ f x :=
      isMinOn_univ_of_gradient_eq_zero hf.hasPosDefHessian hgy0 (mem_univ x)
    rw [← hy0, sq, mul_zero, mul_zero] at hcomp
    rcases eq_or_lt_of_le hfy_le with hfy_eq | hfy_lt
    · have hmin_x : IsMinOn f Set.univ x := fun z hz ↦
        hfy_eq ▸ isMinOn_univ_of_gradient_eq_zero hf.hasPosDefHessian hgy0 hz
      have hgx0 : gradient f x = 0 := by
        have hfd : fderiv ℝ f x = 0 := (hmin_x.isLocalMin Filter.univ_mem).fderiv_eq_zero
        simp [gradient, hfd]
      have hfx_eq : f x_next = f x := le_antisymm hfx (hmin_x (mem_univ x_next))
      have hmin_next : IsMinOn f Set.univ x_next := fun z hz ↦ hfx_eq.symm ▸ hmin_x hz
      have hgnext0 : gradient f x_next = 0 := by
        have hfd : fderiv ℝ f x_next = 0 := (hmin_next.isLocalMin Filter.univ_mem).fderiv_eq_zero
        simp [gradient, hfd]
      rw [hgnext0, localDualNorm_zero, sq, mul_zero, zero_div, mul_zero, hfx_eq, sub_self]
    · have hsq0 : localDualNorm f x (gradient f x_next) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (localDualNorm f x (gradient f x_next))]
      have hsq_eq : localDualNorm f x (gradient f x_next) ^ 2 = 0 :=
        le_antisymm hsq0 (sq_nonneg _)
      rw [hsq_eq, zero_div, mul_zero]
      linarith
  · have hy_sq_pos : 0 < localDualNorm f x (gradient f y) ^ 2 := sq_pos_of_pos hy_pos
    have hmul_rn :=
      mul_le_mul_of_nonneg_right hrn (sq_nonneg (localDualNorm f x (gradient f x_next)))
    have hle_prod :
        c₅ * (localDualNorm f x (gradient f y) ^ 2 / g_pow) *
            localDualNorm f x (gradient f x_next) ^ 2 ≤
          (f x - f x_next) * localDualNorm f x (gradient f y) ^ 2 :=
      hmul_rn.trans (by linarith)
    have hrew :
        c₅ * (localDualNorm f x (gradient f y) ^ 2 / g_pow) *
            localDualNorm f x (gradient f x_next) ^ 2 =
          c₅ * (localDualNorm f x (gradient f x_next) ^ 2 / g_pow) *
            localDualNorm f x (gradient f y) ^ 2 := by ring
    rw [hrew] at hle_prod
    exact le_of_mul_le_mul_right hle_prod hy_sq_pos

/-- Parameter-free `HasOneStepDecrease` for any `IsGRLSSeq f x` and any valid smoothness pair
`(q, M_q)` with `0 < M_q`. -/
theorem IsGRLSSeq.hasOneStepDecrease {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsGRLSSeq f x)
    {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) :
    HasOneStepDecrease f x q ((1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))) :=
  hasOneStepDecrease_iff.mpr fun k ↦ (isGRLSSeq_iff.mp hseq k).decrease_ge hf hM

/-- Algebraic normalization rewriting the Lemma 6 rate term for `c₅ = (1 / (2 * c_scale)) *
(1 / (9 * M_q)) ^ (1 / (q - 1))` into `9 * M_q * D ^ q * (4 * γ⁻¹ * c_scale * (q - 1)) ^ (q - 1) /
k ^ (q - 1)`. -/
theorem rateTermSimplify {q M_q D γ c_scale : ℝ}
    (hq : 2 ≤ q) (hM : 0 < M_q) (hγ : 0 < γ) (hc : 0 < c_scale) (k : ℕ) (hk : 1 ≤ k) :
    let c₅ := (1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))
    D ^ q * (2 * γ⁻¹ * (q - 1)) ^ (q - 1) / (c₅ ^ (q - 1) * (k : ℝ) ^ (q - 1)) =
      9 * M_q * D ^ q * (4 * γ⁻¹ * c_scale * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) := by
  intro c₅
  have hq1 : 0 < q - 1 := by linarith
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hc₅_pow : c₅ ^ (q - 1) = (1 / (2 * c_scale)) ^ (q - 1) * (1 / (9 * M_q)) := by
    dsimp [c₅]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq1.ne', Real.rpow_one]
  have h2_inv : ((1 / (2 * c_scale)) ^ (q - 1))⁻¹ = (2 * c_scale) ^ (q - 1) := by
    rw [one_div, Real.inv_rpow (by positivity), inv_inv]
  have hprod_pow : (2 * γ⁻¹ * (q - 1)) ^ (q - 1) * (2 * c_scale) ^ (q - 1) =
      (4 * γ⁻¹ * c_scale * (q - 1)) ^ (q - 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  rw [hc₅_pow]
  have hk_ne : (k : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
  have h2_ne : (1 / (2 * c_scale)) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h9_ne : (9 * M_q : ℝ) ≠ 0 := by positivity
  calc D ^ q * (2 * γ⁻¹ * (q - 1)) ^ (q - 1) /
          (((1 / (2 * c_scale)) ^ (q - 1) * (1 / (9 * M_q))) * (k : ℝ) ^ (q - 1))
      = 9 * M_q * D ^ q *
          ((2 * γ⁻¹ * (q - 1)) ^ (q - 1) * ((1 / (2 * c_scale)) ^ (q - 1))⁻¹) /
          (k : ℝ) ^ (q - 1) := by
        field_simp [hk_ne, h2_ne, h9_ne]
    _ = 9 * M_q * D ^ q * (4 * γ⁻¹ * c_scale * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) := by
        rw [h2_inv, hprod_pow]

/-- Corollary 1 (`\label{col:linesearch}`, single-parameter form): any `GRLS` sequence converges at
rate `9 * M_q * D ^ q * (4 * γ⁻¹ * (q - 1)) ^ (q - 1) / k ^ (q - 1) + g₀ * D * exp(-k / 4)` for
every valid smoothness pair `(q, M_q)` (`0 < M_q`). -/
theorem IsGRLSSeq.suboptimality_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q D γ : ℝ}
    (hseq : IsGRLSSeq f x)
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hk : 1 ≤ k) :
    f (x k) - f x_star ≤
      9 * M_q * D ^ q * (4 * γ⁻¹ * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  have hc₅_pos : 0 < (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1)) := by positivity
  have hrate := (hseq.hasOneStepDecrease hf hM).suboptimality_le
    hf.hasPosDefHessian hmin hD hγ hk hf.q_ge_two hc₅_pos
  have hsimp := rateTermSimplify (D := D) (c_scale := 1) hf.q_ge_two hM hγ.pos one_pos k hk
  dsimp only at hsimp
  rw [mul_one, mul_one] at hsimp
  rwa [hsimp] at hrate

/-- Corollary 1 (`\label{col:linesearch}`, multi-parameter infimum
form): given any nonempty family `(q i, M i)` of valid Hölder smoothness parameters (`0 < M i`),
`GRLS` achieves the infimum of the rate bounds over `i` without knowing `(q i, M i)`. -/
theorem IsGRLSSeq.suboptimality_le_ciInf {ι : Sort*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M : ι → ℝ} {D γ : ℝ}
    (hseq : IsGRLSSeq f x)
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hM : ∀ i, 0 < M i)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hk : 1 ≤ k) :
    f (x k) - f x_star ≤
      (⨅ i, 9 * M i * D ^ (q i) * (4 * γ⁻¹ * (q i - 1)) ^ (q i - 1) / (k : ℝ) ^ (q i - 1)) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  have hle : f (x k) - f x_star -
      localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) ≤
      ⨅ i, 9 * M i * D ^ (q i) * (4 * γ⁻¹ * (q i - 1)) ^ (q i - 1) / (k : ℝ) ^ (q i - 1) := by
    refine le_ciInf fun i ↦ ?_
    linarith [hseq.suboptimality_le (hf i) (hM i) hmin hD hγ hk]
  linarith

/-- Specialization of Corollary 1 to `grlsSeq f x₀`. -/
theorem suboptimality_grlsSeq_le_ciInf {ι : Sort*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M : ι → ℝ} {D γ : ℝ}
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hM : ∀ i, 0 < M i)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D)
    (hγ : HasBoundedHessianChange f (grlsSeq f x₀) γ)
    (hk : 1 ≤ k) :
    f (grlsSeq f x₀ k) - f x_star ≤
      (⨅ i, 9 * M i * D ^ (q i) * (4 * γ⁻¹ * (q i - 1)) ^ (q i - 1) / (k : ℝ) ^ (q i - 1)) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [grlsSeq_zero] using
    ((hf i₀).hasPosDefHessian.isGRLSSeq_grlsSeq x₀).suboptimality_le_ciInf hf hM hmin
      (by simpa only [grlsSeq_zero] using hD) hγ hk

end GRLS

end Papers.arxiv_2405_18926

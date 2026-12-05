/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, Gajath Gunatillake,
   "Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
   closed span in $L^2 (a, b)$ and Spectral Synthesis", arXiv:2401.01132,
   https://arxiv.org/abs/2401.01132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.LuxemburgKorevaar.DirichletSpan
public import PaperLib.Analysis.InnerProductSpace.ExactSystem

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Basic Definitions, Closed Exponential Spans, and Luxemburg--Korevaar Preliminaries

This module formalizes Sections 1 and 2 of Elias Zikkos and Gajath Gunatillake,
*"Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
closed span in $L^2 (a, b)$ and Spectral Synthesis"* (`arXiv:2401.01132`):
1. The $L^2((a, b), \mathbb{C})$ ambient space, inner product $\langle f, g\rangle = \int_a^b f(x)
   \overline{g(x)}\,dx$, and the Luxemburg--Korevaar exponent condition (`lkCondition`).
2. The exponential system $E_\Lambda = \{e^{\Lambda_n t}\}_{n \in \mathbb{N}}$ (`expVec`), its
   closed span $\mathcal{H}_\Lambda(a, b)$ (`expClosedSpan`), subset closed spans
   (`expSubClosedSpan`), and the Hilbert-subspace indexing (`expClosedSpanVec`).
3. Non-completeness of $E_\Lambda$ in $L^2(a, b)$ (`expClosedSpan_ne_top`,
   `not_isCompleteFamily_expVec`), minimality in $L^2(a, b)$ (`isMinimalFamily_expVec`), and
   exactness in $\mathcal{H}_\Lambda(a, b)$ (`isExactFamily_expClosedSpanVec`).
4. The half-plane Dirichlet series space $L^2(a, b, E_\Lambda)$ (`dirichletL2Space`), the
   Luxemburg--Korevaar characterization (`expClosedSpan_eq_dirichletL2Space`), and the distance
   lower bound (`expSpanDist`, `luxemburgKorevaar_distBound`).

## Main declarations

* `Papers.arxiv_2401_01132.paperInner`, `Papers.arxiv_2401_01132.lkCondition`,
  `Papers.arxiv_2401_01132.expVec`, `Papers.arxiv_2401_01132.expClosedSpan`,
  `Papers.arxiv_2401_01132.expSubClosedSpan`, `Papers.arxiv_2401_01132.expClosedSpanVec`
* `Papers.arxiv_2401_01132.expClosedSpan_ne_top`,
  `Papers.arxiv_2401_01132.not_isCompleteFamily_expVec`,
  `Papers.arxiv_2401_01132.isMinimalFamily_expVec`,
  `Papers.arxiv_2401_01132.isExactFamily_expClosedSpanVec`
* `Papers.arxiv_2401_01132.dirichletL2Space`,
  `Papers.arxiv_2401_01132.expClosedSpan_eq_dirichletL2Space`,
  `Papers.arxiv_2401_01132.expSpanDist`,
  `Papers.arxiv_2401_01132.luxemburgKorevaar_distBound`,
  `Papers.arxiv_2401_01132.not_expVec_norm_lt_exp_small_lambda`

## Source correspondence (`main.tex`, `arXiv:2401.01132`)

* Section 1, inner product and `\label{LKcondition}`:
  `paperInner`, `paperInner_eq_integral`, `lkCondition`
* Section 1, $E_\Lambda$ and $\mathcal{H}_\Lambda(a, b)$:
  `expVec`, `expClosedSpan`, `expSubClosedSpan`, `expClosedSpanVec`,
  `expClosedSpan_ne_top`, `not_isCompleteFamily_expVec`, `isMinimalFamily_expVec`,
  `isExactFamily_expClosedSpanVec`
* Section 2, `thmErdos` (Theorem A) and `\label{distanceresult}`:
  `dirichletL2Space`, `expClosedSpan_eq_dirichletL2Space`, `expSpanDist`,
  `luxemburgKorevaar_distBound`

## Formalization Notes

Sections 1--2 statements hold verbatim. Theorem `not_expVec_norm_lt_exp_small_lambda` also
exhibits a concrete counterexample to the Section 4 proof inequality `‖e_n‖_{L²(a,b)} < e^{λ_n b}`
(`main.tex` lines 514, 684, 712) when `0 < λ_n < 1/2` (see `README.md#formalization-notes`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2401_01132

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Inner Product, Exponent Condition, and Closed Exponential Spans -/

section BasicObjects

/-- Sesquilinear inner product on `L²((a, b), ℂ)` following the first-slot-linear convention
`⟨f, g⟩ = ∫ x in (a, b), f x * star (g x)` (equal to `⟪g, f⟫_ℂ` in Mathlib). -/
def paperInner {a b : ℝ} (f g : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℂ :=
  ⟪g, f⟫_ℂ

/-- Definitional unfolding of `paperInner`. -/
theorem paperInner_def {a b : ℝ} (f g : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    paperInner f g = ⟪g, f⟫_ℂ := rfl

/-- Evaluation lemma for `paperInner`. -/
@[simp, grind =]
theorem paperInner_apply {a b : ℝ} (f g : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    paperInner f g = ⟪g, f⟫_ℂ := rfl

/-- Integral representation `paperInner f g = ∫ x in Ioo a b, f x * star (g x)`. -/
theorem paperInner_eq_integral {a b : ℝ} (f g : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    paperInner f g = ∫ x : ℝ in Set.Ioo a b, f x * star (g x) := by
  rw [paperInner_apply, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, starRingEnd_apply]

/-- The Luxemburg--Korevaar exponent condition on `Λ : ℕ → ℝ`: positivity `0 < Λ n`,
uniform separation `∃ c > 0, ∀ n, c ≤ Λ (n + 1) - Λ n`, and reciprocal summability
`Summable (fun n ↦ (Λ n)⁻¹)`. -/
def lkCondition (Λ : ℕ → ℝ) : Prop :=
  IsMuntzExpCondition Λ

/-- Definitional unfolding of `lkCondition`. -/
theorem lkCondition_def (Λ : ℕ → ℝ) :
    lkCondition Λ = IsMuntzExpCondition Λ := rfl

/-- Characterization of `lkCondition`. -/
@[simp, grind =]
theorem lkCondition_iff (Λ : ℕ → ℝ) :
    lkCondition Λ ↔ IsMuntzExpCondition Λ := Iff.rfl

/-- Strict monotonicity projection from `lkCondition`. -/
theorem lkCondition.strictMono {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) : StrictMono Λ :=
  IsMuntzExpCondition.strictMono hΛ

/-- Positivity projection from `lkCondition`. -/
theorem lkCondition.pos {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) (n : ℕ) : 0 < Λ n :=
  IsMuntzExpCondition.pos hΛ n

/-- Uniform separation projection from `lkCondition`. -/
theorem lkCondition.exists_sep {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    ∃ c > 0, ∀ n : ℕ, c ≤ Λ (n + 1) - Λ n :=
  IsMuntzExpCondition.exists_sep hΛ

/-- Reciprocal summability projection from `lkCondition`. -/
theorem lkCondition.summable_inv {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    Summable (fun n : ℕ ↦ (Λ n)⁻¹) :=
  IsMuntzExpCondition.summable_inv hΛ

/-- The exponential vector `t ↦ exp (Λ n * t)` in `L²((a, b), ℂ)`. -/
def expVec (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
  expIntervalLp a b (Λ n)

/-- Definitional unfolding of `expVec`. -/
theorem expVec_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expVec a b Λ n = expIntervalLp a b (Λ n) := rfl

/-- Evaluation lemma for `expVec`. -/
@[simp, grind =]
theorem expVec_apply (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expVec a b Λ n = expIntervalLp a b (Λ n) := rfl

/-- Universal `L²(a, b)` norm upper bound `‖expVec a b Λ n‖ ≤ √(b - a) * exp (Λ n * b)` for
`a ≤ b` and `0 ≤ Λ n`. -/
theorem expVec_norm_le {a b : ℝ} (hab : a ≤ b) {Λ : ℕ → ℝ} {n : ℕ} (hΛ : 0 ≤ Λ n) :
    ‖expVec a b Λ n‖ ≤ Real.sqrt (b - a) * Real.exp (Λ n * b) :=
  norm_expIntervalLp_le hab hΛ

/-- Sharp `L²(a, b)` norm upper bound `‖expVec a b Λ n‖ < exp (Λ n * b)` when `a < b` and
`1 / 2 ≤ Λ n`. -/
theorem expVec_norm_lt_exp_of_half_le {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} {n : ℕ}
    (hΛ : (1 / 2 : ℝ) ≤ Λ n) :
    ‖expVec a b Λ n‖ < Real.exp (Λ n * b) :=
  norm_expIntervalLp_lt_exp_of_half_le hab hΛ

/-- The closed complex linear span of `{expVec a b Λ n : n ∈ S}` in `L²((a, b), ℂ)`. -/
def expSubClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) (S : Set ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
  expIntervalSubSpanClosure a b Λ S

/-- Definitional unfolding of `expSubClosedSpan`. -/
theorem expSubClosedSpan_def (a b : ℝ) (Λ : ℕ → ℝ) (S : Set ℕ) :
    expSubClosedSpan a b Λ S = expIntervalSubSpanClosure a b Λ S := rfl

/-- The closed complex linear span `H_Λ(a, b)` of `{expVec a b Λ n : n ∈ ℕ}` in `L²((a, b), ℂ)`. -/
def expClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
  expIntervalSpanClosure a b Λ

/-- Definitional unfolding of `expClosedSpan`. -/
theorem expClosedSpan_def (a b : ℝ) (Λ : ℕ → ℝ) :
    expClosedSpan a b Λ = expIntervalSpanClosure a b Λ := rfl

/-- Closed-ness of `expClosedSpan a b Λ` in `L²((a, b), ℂ)`. -/
theorem isClosed_expClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) :
    IsClosed (expClosedSpan a b Λ : Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) :=
  Submodule.isClosed_topologicalClosure _

/-- Complete Hilbert-space instance on the closed subspace `expClosedSpan a b Λ`. -/
instance instCompleteSpaceExpClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) :
    CompleteSpace (expClosedSpan a b Λ) :=
  (isClosed_expClosedSpan a b Λ).completeSpace_coe

/-- Membership of `expVec a b Λ n` in `expClosedSpan a b Λ`. -/
theorem expVec_mem_expClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expVec a b Λ n ∈ expClosedSpan a b Λ :=
  expIntervalLp_mem_expIntervalSpanClosure a b Λ n

/-- Membership of `expVec a b Λ n` in `expSubClosedSpan a b Λ S` for `n ∈ S`. -/
theorem expVec_mem_expSubClosedSpan (a b : ℝ) (Λ : ℕ → ℝ) {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    expVec a b Λ n ∈ expSubClosedSpan a b Λ S :=
  expIntervalLp_mem_expIntervalSubSpanClosure a b Λ hn

/-- Each exponential vector `expVec a b Λ n` viewed inside the Hilbert subspace
`expClosedSpan a b Λ`. -/
def expClosedSpanVec (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) : expClosedSpan a b Λ :=
  ⟨expVec a b Λ n, expVec_mem_expClosedSpan a b Λ n⟩

/-- Definitional unfolding of `expClosedSpanVec`. -/
theorem expClosedSpanVec_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expClosedSpanVec a b Λ n = ⟨expVec a b Λ n, expVec_mem_expClosedSpan a b Λ n⟩ := rfl

/-- Coercion of `expClosedSpanVec a b Λ n` back to `L²((a, b), ℂ)`. -/
@[simp, grind =]
theorem coe_expClosedSpanVec (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    (expClosedSpanVec a b Λ n : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) = expVec a b Λ n := rfl

/-- Completeness of `expClosedSpanVec a b Λ` inside the Hilbert subspace `expClosedSpan a b Λ`. -/
theorem isCompleteFamily_expClosedSpanVec (a b : ℝ) (Λ : ℕ → ℝ) :
    InnerProductSpace.IsCompleteFamily ℂ (expClosedSpanVec a b Λ) := by
  rw [InnerProductSpace.isCompleteFamily_iff, Metric.dense_iff]
  intro x ε hε
  have hx_cl : (x : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) ∈
      closure (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIntervalLp a b (Λ n)) :
        Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) := by
    rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, ← expIntervalSpanClosure_def,
      ← expClosedSpan_def]
    exact x.2
  rw [Metric.mem_closure_iff] at hx_cl
  obtain ⟨y, hy_span, hdist⟩ := hx_cl ε hε
  have hy_sub : y ∈
      Submodule.map (expClosedSpan a b Λ).subtype
        (Submodule.span ℂ (Set.range (expClosedSpanVec a b Λ))) := by
    have hmap : Submodule.map (expClosedSpan a b Λ).subtype
        (Submodule.span ℂ (Set.range (expClosedSpanVec a b Λ))) =
        Submodule.span ℂ (Set.range fun n : ℕ ↦ expIntervalLp a b (Λ n)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rwa [hmap]
  obtain ⟨y', hy'_mem, hy'_eq⟩ := Submodule.mem_map.mp hy_sub
  have hy'_val : (y' : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) = y := hy'_eq
  refine ⟨y', ?_, hy'_mem⟩
  rw [Metric.mem_ball, dist_comm]
  change dist (x : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (y' : Lp _ _ _) < ε
  rwa [hy'_val]

end BasicObjects

/-! ### 2. Half-Plane Dirichlet Series Space, Distance Bound, and Minimality -/

section SpanProperties

/-- The space `L²(a, b, E_Λ)` of functions in `L²((a, b), ℂ)` agreeing almost everywhere on
`(a, b)` with a half-plane Dirichlet series on `{z | z.re < b}`. -/
def dirichletL2Space (a b : ℝ) (Λ : ℕ → ℝ) :
    Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
  {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) |
    ∃ (c : ℕ → ℂ) (g : ℂ → ℂ),
      IsHalfPlaneDirichletSeries b Λ c g ∧
      (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ)}

/-- Definitional unfolding of `dirichletL2Space`. -/
theorem dirichletL2Space_def (a b : ℝ) (Λ : ℕ → ℝ) :
    dirichletL2Space a b Λ =
      {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) |
        ∃ (c : ℕ → ℂ) (g : ℂ → ℂ),
          IsHalfPlaneDirichletSeries b Λ c g ∧
          (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ)} := rfl

/-- Membership characterization for `dirichletL2Space`. -/
@[simp, grind =]
theorem mem_dirichletL2Space_iff (a b : ℝ) (Λ : ℕ → ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    f ∈ dirichletL2Space a b Λ ↔
      ∃ (c : ℕ → ℂ) (g : ℂ → ℂ),
        IsHalfPlaneDirichletSeries b Λ c g ∧
        (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ) := Iff.rfl

/-- Luxemburg--Korevaar identification: for `a < b` and `Λ` satisfying `lkCondition Λ`,
`expClosedSpan a b Λ` coincides as a set in `L²((a, b), ℂ)` with `dirichletL2Space a b Λ`. -/
theorem expClosedSpan_eq_dirichletL2Space {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    (expClosedSpan a b Λ : Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) =
      dirichletL2Space a b Λ := by
  ext f
  exact mem_expIntervalSpanClosure_iff hab hΛ f

/-- The `L²(a, b)` distance `D_n` from `expVec a b Λ n` to the closed span of
`{expVec a b Λ k : k ≠ n}`. -/
def expSpanDist (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Metric.infDist (expVec a b Λ n) (expSubClosedSpan a b Λ {k : ℕ | k ≠ n} :
    Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b))))

/-- Definitional unfolding of `expSpanDist`. -/
theorem expSpanDist_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expSpanDist a b Λ n =
      Metric.infDist (expVec a b Λ n) (expSubClosedSpan a b Λ {k : ℕ | k ≠ n} :
        Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) := rfl

/-- Luxemburg--Korevaar distance lower bound: for `a < b`, `Λ` satisfying `lkCondition Λ`, and
every `ε > 0`, there exists `m > 0` independent of `n` such that
`m * exp ((b - ε) * Λ n) ≤ expSpanDist a b Λ n`. -/
theorem luxemburgKorevaar_distBound {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ n : ℕ, m * Real.exp ((b - ε) * Λ n) ≤ expSpanDist a b Λ n := by
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_dist_ge hab hΛ hε
  refine ⟨m, hm, fun n ↦ ?_⟩
  rw [expSpanDist_def]
  have hne : (expSubClosedSpan a b Λ {k : ℕ | k ≠ n} :
      Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))).Nonempty :=
    ⟨0, (expSubClosedSpan a b Λ {k : ℕ | k ≠ n}).zero_mem⟩
  refine (Metric.le_infDist hne).mpr fun g hg ↦ ?_
  rw [dist_eq_norm]
  exact hdist n g hg

/-- Minimality of `{expVec a b Λ n}` in `L²((a, b), ℂ)` under `a < b` and `lkCondition Λ`. -/
theorem isMinimalFamily_expVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    InnerProductSpace.IsMinimalFamily ℂ (expVec a b Λ) :=
  (isBiorthogonal_expIntervalLp_expIntervalDual hab hΛ).isMinimalFamily

/-- Minimality of `{expClosedSpanVec a b Λ n}` inside the Hilbert subspace `expClosedSpan a b Λ`. -/
theorem isMinimalFamily_expClosedSpanVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    InnerProductSpace.IsMinimalFamily ℂ (expClosedSpanVec a b Λ) := by
  rw [InnerProductSpace.isMinimalFamily_iff]
  intro n hmem
  have hmem_lp : expVec a b Λ n ∈
      (Submodule.span ℂ (expVec a b Λ '' {j : ℕ | j ≠ n})).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem ⊢
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun k ↦ (seq k : Lp ℂ 2 (volume.restrict (Set.Ioo a b))), fun k ↦ ?_,
        (continuous_subtype_val.tendsto _).comp hseq_tend⟩
    have hmem_span : seq k ∈ Submodule.span ℂ (expClosedSpanVec a b Λ '' {j : ℕ | j ≠ n}) :=
      hseq_mem k
    have hmap_mem := Submodule.mem_map_of_mem (f := (expClosedSpan a b Λ).subtype) hmem_span
    change (seq k : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) ∈
      Submodule.map (expClosedSpan a b Λ).subtype
        (Submodule.span ℂ (expClosedSpanVec a b Λ '' {j : ℕ | j ≠ n})) at hmap_mem
    rwa [Submodule.map_span, Set.image_image] at hmap_mem
  exact (InnerProductSpace.isMinimalFamily_iff.mp (isMinimalFamily_expVec hab hΛ)) n hmem_lp

/-- Exactness (completeness and minimality) of `expClosedSpanVec a b Λ` inside the Hilbert
subspace `expClosedSpan a b Λ`. -/
theorem isExactFamily_expClosedSpanVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    InnerProductSpace.IsExactFamily ℂ (expClosedSpanVec a b Λ) :=
  InnerProductSpace.isExactFamily_iff.mpr
    ⟨isCompleteFamily_expClosedSpanVec a b Λ, isMinimalFamily_expClosedSpanVec hab hΛ⟩

/-- Non-completeness of `expVec a b Λ` in `L²((a, b), ℂ)` under `a < b` and `lkCondition Λ`:
`expClosedSpan a b Λ` is a proper closed subspace of `L²((a, b), ℂ)`. -/
theorem expClosedSpan_ne_top {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    expClosedSpan a b Λ ≠ ⊤ := by
  let Λ' : ℕ → ℝ := fun k ↦ if k = 0 then Λ 0 / 2 else Λ (k - 1)
  have hpos0 : 0 < Λ 0 / 2 := half_pos (hΛ.pos 0)
  have hpos' : ∀ k : ℕ, 0 < Λ' k := fun k ↦ by
    cases k with
    | zero => simpa [Λ'] using hpos0
    | succ m => simpa [Λ'] using hΛ.pos m
  obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
  let c' : ℝ := min (Λ 0 / 2) c
  have hc' : 0 < c' := lt_min hpos0 hc
  have hsep' : ∀ k : ℕ, c' ≤ Λ' (k + 1) - Λ' k := fun k ↦ by
    cases k with
    | zero =>
        simp only [Λ', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        linarith [min_le_left (Λ 0 / 2) c]
    | succ m =>
        simp only [Λ', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact (min_le_right (Λ 0 / 2) c).trans (hsep m)
  have hsum' : Summable (fun k : ℕ ↦ (Λ' k)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [Λ'] using hΛ.summable_inv
  have hΛ' : IsMuntzExpCondition Λ' := ⟨hpos', ⟨c', hc', hsep'⟩, hsum'⟩
  have hsub_eq : expClosedSpan a b Λ = expIntervalSubSpanClosure a b Λ' {k : ℕ | k ≠ 0} := by
    rw [expClosedSpan_def, expIntervalSpanClosure_def, expIntervalSubSpanClosure_def]
    congr 2
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m + 1, Nat.succ_ne_zero m, ?_⟩
      simp [Λ']
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      refine ⟨m, ?_⟩
      simp [Λ']
  intro htop
  have hmem : expIntervalLp a b (Λ' 0) ∈ expClosedSpan a b Λ := by
    rw [htop]
    trivial
  rw [hsub_eq] at hmem
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_dist_ge hab hΛ' one_pos
  have hlow := hdist 0 (expIntervalLp a b (Λ' 0)) hmem
  rw [sub_self, norm_zero] at hlow
  have hm_pos : 0 < m * Real.exp ((b - 1) * Λ' 0) := mul_pos hm (Real.exp_pos _)
  linarith

/-- Non-completeness of `expVec a b Λ` in the ambient space `L²((a, b), ℂ)`. -/
theorem not_isCompleteFamily_expVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    ¬ InnerProductSpace.IsCompleteFamily ℂ (expVec a b Λ) := by
  rw [InnerProductSpace.isCompleteFamily_iff_topologicalClosure_eq_top]
  exact expClosedSpan_ne_top hab hΛ

/-- Counterexample to the unguarded proof inequality `‖e_n‖_{L²(a,b)} < e^{λ_n b}` when
`0 < λ_n < 1/2` (`main.tex` lines 514, 684, 712): for `a = 0`, `b = 10`, and
`Λ k = (k + 1)^2 / 4`, `Λ` satisfies `lkCondition Λ`, yet
`Real.exp (Λ 0 * 10) < ‖expVec 0 10 Λ 0‖` (so `‖expVec 0 10 Λ 0‖ < Real.exp (Λ 0 * 10)` fails).
-/
theorem not_expVec_norm_lt_exp_small_lambda :
    let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 / 4
    lkCondition Λ ∧ (0 : ℝ) < 10 ∧ Real.exp (Λ 0 * 10) < ‖expVec 0 10 Λ 0‖ := by
  intro Λ
  have hΛ : lkCondition Λ := by
    refine ⟨fun k ↦ by dsimp only [Λ]; positivity, ⟨3 / 4, by norm_num, fun k ↦ ?_⟩, ?_⟩
    · dsimp only [Λ]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      have hp' := ((summable_nat_add_iff 1).mpr hp).mul_left (4 : ℝ)
      refine hp'.hasSum.congr_fun (fun k ↦ ?_) |>.summable
      dsimp only [Λ]
      have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hk,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
  have hlam0 : Λ 0 = 1 / 4 := by norm_num [Λ]
  have hsq : ‖expVec 0 10 Λ 0‖ ^ 2 = 2 * Real.exp 5 - 2 := by
    rw [expVec_def, norm_expIntervalLp_sq_eq, hlam0, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (2 * (1 / 4 : ℝ) * t)) := by fun_prop
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 10,
        HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (x / 2)) (Real.exp (2 * (1 / 4 : ℝ) * t)) t :=
      fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp (t / 2)).comp t h1).const_mul (2 : ℝ)
      refine h2.congr_deriv ?_
      rw [show (2 : ℝ) * (1 / 4 : ℝ) * t = t / 2 by ring]
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 10)
    rw [hint]
    norm_num [Real.exp_zero]
  have hexp5 : (2 : ℝ) < Real.exp 5 := by
    linarith [Real.add_one_lt_exp (by norm_num : (5 : ℝ) ≠ 0)]
  have hlt_sq : (Real.exp (Λ 0 * 10)) ^ 2 < ‖expVec 0 10 Λ 0‖ ^ 2 := by
    rw [hsq, hlam0, show (1 / 4 : ℝ) * 10 = 5 / 2 by norm_num, sq, ← Real.exp_add,
      show (5 / 2 : ℝ) + 5 / 2 = 5 by norm_num]
    linarith
  have hlt : Real.exp (Λ 0 * 10) < ‖expVec 0 10 Λ 0‖ := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  exact ⟨hΛ, by norm_num, hlt⟩

end SpanProperties

end Papers.arxiv_2401_01132

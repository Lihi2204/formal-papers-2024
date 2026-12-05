module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Zhang, Liang Zhao,
Yingying Yu, Xi Lin, Yifan Chen, Han Zhao, and Qingfu Zhang, "LibMOON: A
Gradient-based MultiObjective OptimizatioN Library in PyTorch",
arXiv:2409.02969 (v1), https://arxiv.org/abs/2409.02969. Original paper
copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2409_02969/README.md.
-/

public import PaperLib.Optimization.Multiobjective.WeightedConstraint

/-!
# Multiobjective Aggregation Monotonicity, Pareto Optimality Theorems, and Core Scalarizations

This module formalizes the multiobjective optimization problem formulation (Section 1), the
monotonicity classes and Pareto/weak-Pareto optimality theorems for
aggregation functions (Section 3.2),
and the Linear, Tchebycheff, and Modified Tchebycheff scalarizations from Section 3.2, Section 4.1,
and Appendix A.2 (`\label{sec:agg}`, items 2–4) of `arXiv:2409.02969v1`:

- **Monotonicity classes and Theorems 1–2**:
  `IsStrictlyDecreasingAgg` (strict monotonicity with respect to strict Pareto dominance `<`),
  `IsStronglyDecreasingAgg` (strict monotonicity with respect to strong Pareto dominance
  `StronglyDominates`), and `IsDecreasingAgg` (non-strict monotonicity with respect to `<`);
  Pareto optimality of minimizers of strictly decreasing aggregation functions
  (`isEfficient_of_isMinOn_strictlyDecreasingAgg`), weak Pareto optimality of minimizers of
  strongly decreasing aggregation functions (`isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg`),
  Pareto and weak Pareto optimality of unique minimizers of decreasing aggregation functions
  (`isEfficient_of_unique_isMinOn_decreasingAgg`,
  `isWeaklyEfficient_of_unique_isMinOn_decreasingAgg`), and an explicit continuous convex
  non-constant counterexample (`exists_isDecreasingAgg_isMinOn_not_isWeaklyEfficient`) showing that
  the literal parenthetical condition `IsDecreasingAgg` in `\label{thm:wpo}` does not suffice for
  weak Pareto optimality without strictness under `StronglyDominates` or minimizer uniqueness.
- **Linear scalarization (`lsAgg`, Appendix A.2 item 2)**: bridge `lsAgg_eq_weightedObj`, strict
  and strong monotonicity, Pareto and weak Pareto optimality of minimizers, and convexity
  preservation `convexOn_lsAgg`.
- **Tchebycheff (`tcheAgg`, Appendix A.2 item 3) and Modified Tchebycheff (`mtcheAgg`, Appendix A.2
  item 4)**: bridges `tcheAgg_eq_chebyshevObj` and
  `mtcheAgg_eq_tcheAgg_inv`, monotonicity and weak Pareto optimality under positive or simplex
  weights, an explicit witness `exists_posSimplexSet_isMinOn_tcheAgg_not_isEfficient` showing that
  minimizing `tcheAgg` for `lam ∈ posSimplexSet (Fin 2)` need not yield a strictly Pareto-optimal
  solution, reciprocal-weight exact recovery (`isMinOn_tcheAgg_inv_sub_of_isWeaklyEfficient`,
  `isMinOn_mtcheAgg_sub_of_isWeaklyEfficient`), and convexity preservation (`convexOn_tcheAgg`,
  `convexOn_mtcheAgg`).

## Main declarations

- `Papers.arxiv_2409_02969.IsStrictlyDecreasingAgg`,
  `Papers.arxiv_2409_02969.IsStronglyDecreasingAgg`,
  `Papers.arxiv_2409_02969.IsDecreasingAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_strictlyDecreasingAgg`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_unique_isMinOn_decreasingAgg`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_of_unique_isMinOn_decreasingAgg`,
  `Papers.arxiv_2409_02969.exists_isDecreasingAgg_isMinOn_not_isWeaklyEfficient`.
- `Papers.arxiv_2409_02969.lsAgg`,
  `Papers.arxiv_2409_02969.isStrictlyDecreasingAgg_lsAgg`,
  `Papers.arxiv_2409_02969.isStronglyDecreasingAgg_lsAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_lsAgg`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_of_isMinOn_lsAgg`,
  `Papers.arxiv_2409_02969.convexOn_lsAgg`.
- `Papers.arxiv_2409_02969.tcheAgg`, `Papers.arxiv_2409_02969.mtcheAgg`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_of_isMinOn_tcheAgg_of_pos`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_of_isMinOn_tcheAgg_of_stdSimplexSet`,
  `Papers.arxiv_2409_02969.exists_posSimplexSet_isMinOn_tcheAgg_not_isEfficient`,
  `Papers.arxiv_2409_02969.isMinOn_tcheAgg_inv_sub_of_isWeaklyEfficient`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_of_isMinOn_mtcheAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_unique_isMinOn_mtcheAgg`,
  `Papers.arxiv_2409_02969.isMinOn_mtcheAgg_sub_of_isWeaklyEfficient`,
  `Papers.arxiv_2409_02969.convexOn_tcheAgg`,
  `Papers.arxiv_2409_02969.convexOn_mtcheAgg`.

## Source correspondence

Anchored to `main.tex`:
- Section 1 (`\label{eqn:mop}`, lines 103–123): multiobjective problem formulation and componentwise
  dominance relations `≤`, `<`, and `StronglyDominates`.
- Section 3.2 (`\label{sec:moo_solvers}`, lines 217–246):
  `IsStrictlyDecreasingAgg`, `IsStronglyDecreasingAgg`, `IsDecreasingAgg`,
  `isEfficient_of_isMinOn_strictlyDecreasingAgg`,
  `isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg`,
  `isEfficient_of_unique_isMinOn_decreasingAgg`,
  `isWeaklyEfficient_of_unique_isMinOn_decreasingAgg`,
  `exists_isDecreasingAgg_isMinOn_not_isWeaklyEfficient`,
  `isEfficient_of_isMinOn_lsAgg`,
  `isWeaklyEfficient_of_isMinOn_tcheAgg_of_stdSimplexSet`,
  `exists_posSimplexSet_isMinOn_tcheAgg_not_isEfficient`.
- Section 4.1 (lines 448–455): `isMinOn_tcheAgg_inv_sub_of_isWeaklyEfficient`,
  `convexOn_tcheAgg`, `convexOn_mtcheAgg`.
- Appendix A.2 (`\label{sec:agg}`, items 2–4, lines 646–661): `lsAgg` (item 2), `tcheAgg`
  (item 3), and `mtcheAgg` (item 4).

## Formalization notes

In Section 3.2 (`\label{thm:wpo}`, line 232), the parenthetical definition of a "decreasing"
aggregation function reads "$g_\lambda(L(\theta^{(a)})) \le g_\lambda(L(\theta^{(b)}))$ when
$L(\theta^{(a)}) \preceq_{\mathrm{strict}} L(\theta^{(b)})$". Under that weak inequality alone
(`IsDecreasingAgg`), a non-constant continuous convex order-monotone aggregation function can attain
its minimum on a flat plateau containing strictly dominated points; we prove this in
`exists_isDecreasingAgg_isMinOn_not_isWeaklyEfficient` and formalize both standard repaired forms of
the theorem from the cited reference (Miettinen 1999, Theorem 2.6.1, p. 22): strict monotonicity
with respect to strong Pareto dominance (`isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg`) and
unique minimization under `IsDecreasingAgg` (`isEfficient_of_unique_isMinOn_decreasingAgg`,
`isWeaklyEfficient_of_unique_isMinOn_decreasingAgg`).
-/

public section

namespace Papers.arxiv_2409_02969

open Multiobjective

/-! ### Monotonicity classes for aggregation functions and Theorems 1–2 -/

section MonotonicityClasses

/-- An aggregation function `g : (ι → ℝ) → ℝ` is strictly decreasing (in the paper's minimization
terminology, strictly order-preserving with respect to strict Pareto dominance `<`) if
`y₁ < y₂ → g y₁ < g y₂` for all objective vectors `y₁, y₂ : ι → ℝ`. -/
def IsStrictlyDecreasingAgg {ι : Type*} (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃y₁ y₂ : ι → ℝ⦄, y₁ < y₂ → g y₁ < g y₂

/-- Definitional equality for `IsStrictlyDecreasingAgg`. -/
theorem isStrictlyDecreasingAgg_def {ι : Type*} (g : (ι → ℝ) → ℝ) :
    IsStrictlyDecreasingAgg g = (∀ ⦃y₁ y₂ : ι → ℝ⦄, y₁ < y₂ → g y₁ < g y₂) := by rfl

/-- Logical characterization of `IsStrictlyDecreasingAgg`. -/
@[simp, grind =]
theorem isStrictlyDecreasingAgg_iff {ι : Type*} {g : (ι → ℝ) → ℝ} :
    IsStrictlyDecreasingAgg g ↔ ∀ ⦃y₁ y₂ : ι → ℝ⦄, y₁ < y₂ → g y₁ < g y₂ := by rfl

/-- An aggregation function `g : (ι → ℝ) → ℝ` is strongly decreasing (strictly order-preserving
with respect to strong componentwise Pareto dominance `StronglyDominates`) if
`StronglyDominates y₁ y₂ → g y₁ < g y₂` for all objective vectors `y₁, y₂ : ι → ℝ`. -/
def IsStronglyDecreasingAgg {ι : Type*} (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃y₁ y₂ : ι → ℝ⦄, StronglyDominates y₁ y₂ → g y₁ < g y₂

/-- Definitional equality for `IsStronglyDecreasingAgg`. -/
theorem isStronglyDecreasingAgg_def {ι : Type*} (g : (ι → ℝ) → ℝ) :
    IsStronglyDecreasingAgg g =
      (∀ ⦃y₁ y₂ : ι → ℝ⦄, StronglyDominates y₁ y₂ → g y₁ < g y₂) := by rfl

/-- Logical characterization of `IsStronglyDecreasingAgg`. -/
@[simp, grind =]
theorem isStronglyDecreasingAgg_iff {ι : Type*} {g : (ι → ℝ) → ℝ} :
    IsStronglyDecreasingAgg g ↔
      ∀ ⦃y₁ y₂ : ι → ℝ⦄, StronglyDominates y₁ y₂ → g y₁ < g y₂ := by rfl

/-- An aggregation function `g : (ι → ℝ) → ℝ` is decreasing in the sense of the literal
parenthetical condition of `\label{thm:wpo}` if `y₁ < y₂ → g y₁ ≤ g y₂` for all
`y₁, y₂ : ι → ℝ`. -/
def IsDecreasingAgg {ι : Type*} (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃y₁ y₂ : ι → ℝ⦄, y₁ < y₂ → g y₁ ≤ g y₂

/-- Definitional equality for `IsDecreasingAgg`. -/
theorem isDecreasingAgg_def {ι : Type*} (g : (ι → ℝ) → ℝ) :
    IsDecreasingAgg g = (∀ ⦃y₁ y₂ : ι → ℝ⦄, y₁ < y₂ → g y₁ ≤ g y₂) := by rfl

/-- Logical characterization of `IsDecreasingAgg`. -/
@[simp, grind =]
theorem isDecreasingAgg_iff {ι : Type*} {g : (ι → ℝ) → ℝ} :
    IsDecreasingAgg g ↔ ∀ ⦃y₁ y₂ : ι → ℝ⦄, y₁ < y₂ → g y₁ ≤ g y₂ := by rfl

/-- On `[Nonempty ι]`, every strictly decreasing aggregation function is strongly decreasing. -/
theorem IsStrictlyDecreasingAgg.isStronglyDecreasingAgg {ι : Type*} [Nonempty ι]
    {g : (ι → ℝ) → ℝ} (hg : IsStrictlyDecreasingAgg g) : IsStronglyDecreasingAgg g :=
  fun _ _ hdom ↦ hg hdom.lt

/-- Every strictly decreasing aggregation function is decreasing. -/
theorem IsStrictlyDecreasingAgg.isDecreasingAgg {ι : Type*} {g : (ι → ℝ) → ℝ}
    (hg : IsStrictlyDecreasingAgg g) : IsDecreasingAgg g :=
  fun _ _ hlt ↦ (hg hlt).le

/-- Every decreasing aggregation function is monotone with respect to the product partial order on
`ι → ℝ`. -/
theorem IsDecreasingAgg.mono {ι : Type*} {g : (ι → ℝ) → ℝ} (hg : IsDecreasingAgg g) :
    Monotone g := by
  intro y₁ y₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact hg hlt

/-- Every strictly decreasing aggregation function is monotone with respect to the product partial
order on `ι → ℝ`. -/
theorem IsStrictlyDecreasingAgg.mono {ι : Type*} {g : (ι → ℝ) → ℝ}
    (hg : IsStrictlyDecreasingAgg g) : Monotone g :=
  hg.isDecreasingAgg.mono

/-- Relative-to-`S` form of Pareto optimality via aggregation minimization: if `θStar ∈ S`
minimizes `θ ↦ g (L θ)` on `S` and `g` strictly preserves strict dominance against `L θStar` on
`S`, then `θStar` is Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_of_strictMonoOn {U ι : Type*} {S : Set U} {L : U → ι → ℝ}
    {g : (ι → ℝ) → ℝ} {θStar : U} (hθStar : θStar ∈ S)
    (hg : ∀ θ ∈ S, L θ < L θStar → g (L θ) < g (L θStar))
    (hmin : IsMinOn (fun θ ↦ g (L θ)) S θStar) : IsEfficient S L θStar :=
  isEfficient_iff.mpr ⟨hθStar, fun θ hθ hlt ↦ not_lt_of_ge (hmin hθ) (hg θ hθ hlt)⟩

/-- **Pareto optimality of minimizers of strictly decreasing aggregation functions**
(Section 3.2, adapted from Miettinen 1999, Theorem 2.6.2): if `g` satisfies
`IsStrictlyDecreasingAgg g` and `θStar ∈ S` minimizes `θ ↦ g (L θ)` over `S`, then `θStar` is
Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_strictlyDecreasingAgg {U ι : Type*} {S : Set U} {L : U → ι → ℝ}
    {g : (ι → ℝ) → ℝ} {θStar : U} (hg : IsStrictlyDecreasingAgg g) (hθStar : θStar ∈ S)
    (hmin : IsMinOn (fun θ ↦ g (L θ)) S θStar) : IsEfficient S L θStar :=
  isEfficient_of_isMinOn_of_strictMonoOn hθStar (fun _ _ hlt ↦ hg hlt) hmin

/-- Relative-to-`S` form of weak Pareto optimality via aggregation minimization: if `θStar ∈ S`
minimizes `θ ↦ g (L θ)` on `S` and `g` strictly preserves strong dominance against `L θStar` on
`S`, then `θStar` is weakly Pareto optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_isMinOn_of_stronglyDominates_lt {U ι : Type*} {S : Set U}
    {L : U → ι → ℝ} {g : (ι → ℝ) → ℝ} {θStar : U} (hθStar : θStar ∈ S)
    (hg : ∀ θ ∈ S, StronglyDominates (L θ) (L θStar) → g (L θ) < g (L θStar))
    (hmin : IsMinOn (fun θ ↦ g (L θ)) S θStar) : IsWeaklyEfficient S L θStar :=
  isWeaklyEfficient_iff.mpr ⟨hθStar, fun θ hθ hdom ↦ not_lt_of_ge (hmin hθ) (hg θ hθ hdom)⟩

/-- **Weak Pareto optimality of minimizers of strongly decreasing aggregation functions**
(repaired Section 3.2, following Miettinen 1999, Theorem 2.6.1, p. 22): if `g`
satisfies `IsStronglyDecreasingAgg g` and `θStar ∈ S` minimizes `θ ↦ g (L θ)` over `S`, then
`θStar` is weakly Pareto optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg {U ι : Type*} {S : Set U}
    {L : U → ι → ℝ} {g : (ι → ℝ) → ℝ} {θStar : U} (hg : IsStronglyDecreasingAgg g)
    (hθStar : θStar ∈ S) (hmin : IsMinOn (fun θ ↦ g (L θ)) S θStar) :
    IsWeaklyEfficient S L θStar :=
  isWeaklyEfficient_of_isMinOn_of_stronglyDominates_lt hθStar (fun _ _ hdom ↦ hg hdom) hmin

/-- **Pareto optimality of unique minimizers of decreasing aggregation functions**
(repaired Section 3.2, `\label{thm:wpo}` under minimizer uniqueness): if `g` satisfies
`IsDecreasingAgg g` and `θStar ∈ S` is the unique minimizer of `θ ↦ g (L θ)` on `S`, then `θStar`
is Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_unique_isMinOn_decreasingAgg {U ι : Type*} {S : Set U} {L : U → ι → ℝ}
    {g : (ι → ℝ) → ℝ} {θStar : U} (hg : IsDecreasingAgg g) (hθStar : θStar ∈ S)
    (hmin : IsMinOn (fun θ ↦ g (L θ)) S θStar)
    (huniq : ∀ θ ∈ S, IsMinOn (fun θ' ↦ g (L θ')) S θ → θ = θStar) :
    IsEfficient S L θStar := by
  refine isEfficient_iff.mpr ⟨hθStar, fun θ hθ hlt ↦ ?_⟩
  have hθ_min : IsMinOn (fun θ' ↦ g (L θ')) S θ :=
    isMinOn_iff.mpr fun θ' hθ' ↦ (hg hlt).trans (isMinOn_iff.mp hmin θ' hθ')
  have heq : θ = θStar := huniq θ hθ hθ_min
  exact lt_irrefl (L θStar) (heq ▸ hlt)

/-- **Weak Pareto optimality of unique minimizers of decreasing aggregation functions**
(repaired Section 3.2, `\label{thm:wpo}` under minimizer uniqueness on `[Nonempty ι]`): if `g`
satisfies `IsDecreasingAgg g` and `θStar ∈ S` is the unique minimizer of `θ ↦ g (L θ)` on `S`,
then `θStar` is weakly Pareto optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_unique_isMinOn_decreasingAgg {U ι : Type*} [Nonempty ι] {S : Set U}
    {L : U → ι → ℝ} {g : (ι → ℝ) → ℝ} {θStar : U} (hg : IsDecreasingAgg g) (hθStar : θStar ∈ S)
    (hmin : IsMinOn (fun θ ↦ g (L θ)) S θStar)
    (huniq : ∀ θ ∈ S, IsMinOn (fun θ' ↦ g (L θ')) S θ → θ = θStar) :
    IsWeaklyEfficient S L θStar :=
  (isEfficient_of_unique_isMinOn_decreasingAgg hg hθStar hmin huniq).isWeaklyEfficient

/-- **Counterexample to the unamended literal parenthetical of Theorem 2**:
the continuous, convex, non-constant, decreasing aggregation function
`g y = max (y 0 + y 1) 0` on `Fin 2 → ℝ` satisfies `IsDecreasingAgg g`, and on the convex compact
feasible set `S = [-2, 2]` with objective map `L θ = ![θ, θ]`, the point `θStar = -1 ∈ S`
minimizes `θ ↦ g (L θ)` on `S` (`g (L (-1)) = 0`), yet `θ = -2 ∈ S` strongly dominates `θStar`
(`L (-2) i = -2 < -1 = L (-1) i` for all `i`) and `θStar` is not weakly Pareto optimal. -/
theorem exists_isDecreasingAgg_isMinOn_not_isWeaklyEfficient :
    ∃ (g : (Fin 2 → ℝ) → ℝ) (S : Set ℝ) (L : ℝ → Fin 2 → ℝ) (θStar : ℝ),
      Continuous g ∧
      ConvexOn ℝ Set.univ g ∧
      IsDecreasingAgg g ∧
      (∃ y₁ y₂ : Fin 2 → ℝ, g y₁ < g y₂) ∧
      Convex ℝ S ∧
      IsCompact S ∧
      θStar ∈ S ∧
      IsMinOn (fun θ ↦ g (L θ)) S θStar ∧
      (∃ θ ∈ S, StronglyDominates (L θ) (L θStar)) ∧
      ¬ IsWeaklyEfficient S L θStar := by
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ max (y 0 + y 1) 0
  let S : Set ℝ := Set.Icc (-2 : ℝ) 2
  let L : ℝ → Fin 2 → ℝ := fun θ ↦ ![θ, θ]
  have hcont : Continuous g :=
    ((continuous_apply 0).add (continuous_apply 1)).max continuous_const
  have hconv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, max_le_iff]
    refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
    calc a * x 0 + b * y 0 + (a * x 1 + b * y 1)
        = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
      _ ≤ a * max (x 0 + x 1) 0 + b * max (y 0 + y 1) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hdec : IsDecreasingAgg g := fun y₁ y₂ hlt ↦
    max_le_max (add_le_add (hlt.le 0) (hlt.le 1)) le_rfl
  have hnonconst : ∃ y₁ y₂ : Fin 2 → ℝ, g y₁ < g y₂ :=
    ⟨![0, 0], ![1, 1], by dsimp [g]; norm_num⟩
  have hmem : (-1 : ℝ) ∈ S := by dsimp [S]; norm_num
  have hmin : IsMinOn (fun θ ↦ g (L θ)) S (-1) := by
    refine isMinOn_iff.mpr fun θ _ ↦ ?_
    have h0 : g (L (-1)) = 0 := by
      dsimp [g, L]
      norm_num
    rw [h0]
    exact le_max_right _ _
  have hdom : StronglyDominates (L (-2)) (L (-1)) := by
    rw [stronglyDominates_fin_two]
    dsimp [L]
    norm_num
  have hmem2 : (-2 : ℝ) ∈ S := by dsimp [S]; norm_num
  refine ⟨g, S, L, -1, hcont, hconv, hdec, hnonconst, convex_Icc (-2) 2, isCompact_Icc, hmem, hmin,
    ⟨-2, hmem2, hdom⟩, fun hW ↦ hW.not_stronglyDominates hmem2 hdom⟩

end MonotonicityClasses

/-! ### Linear scalarization (Appendix A.2 item 2) -/

section LinearScalarization

/-- Linear scalarization aggregation function `lsAgg lam L θ := ∑ i, lam i * L θ i`
(Appendix A.2 item 2, Eq. 5). -/
def lsAgg {U ι : Type*} [Fintype ι] (lam : ι → ℝ) (L : U → ι → ℝ) (θ : U) : ℝ :=
  ∑ i, lam i * L θ i

/-- Definitional equality for `lsAgg`. -/
theorem lsAgg_def {U ι : Type*} [Fintype ι] (lam : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    lsAgg lam L θ = ∑ i, lam i * L θ i := by rfl

/-- Evaluation lemma for `lsAgg`. -/
@[simp, grind =]
theorem lsAgg_apply {U ι : Type*} [Fintype ι] (lam : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    lsAgg lam L θ = ∑ i, lam i * L θ i := by rfl

/-- Bridge identifying `lsAgg` with `Multiobjective.weightedObj`. -/
theorem lsAgg_eq_weightedObj {U ι : Type*} [Fintype ι] (lam : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    lsAgg lam L θ = weightedObj lam L θ := by
  simp only [lsAgg_apply, weightedObj_apply]

/-- Helper extracting a strictly positive coordinate from a vector whose finite sum is positive. -/
private lemma exists_pos_of_sum_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hsum : 0 < ∑ i, lam i) : ∃ i₀, 0 < lam i₀ := by
  by_contra! hle
  have hnonpos : ∑ i, lam i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  linarith

/-- For strictly positive preference weights (`∀ i, 0 < lam i`), the linear scalarization
aggregation map `y ↦ ∑ i, lam i * y i` is strictly decreasing (`IsStrictlyDecreasingAgg`). -/
theorem isStrictlyDecreasingAgg_lsAgg {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    IsStrictlyDecreasingAgg (fun y : ι → ℝ ↦ ∑ i, lam i * y i) :=
  fun _ _ hlt ↦ weightedObj_strictMono_of_pos (J := id) hlam hlt

/-- For nonnegative weights with at least one positive entry, the linear scalarization aggregation
map `y ↦ ∑ i, lam i * y i` is strongly decreasing (`IsStronglyDecreasingAgg`). -/
theorem isStronglyDecreasingAgg_lsAgg_of_nonneg {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i₀, 0 < lam i₀) :
    IsStronglyDecreasingAgg (fun y : ι → ℝ ↦ ∑ i, lam i * y i) :=
  fun _ _ hdom ↦ weightedObj_lt_of_stronglyDominates (J := id) hlam hpos hdom

/-- For any preference vector `lam ∈ stdSimplexSet m`, the linear scalarization aggregation map
`y ↦ ∑ i, lam i * y i` is strongly decreasing (`IsStronglyDecreasingAgg`). -/
theorem isStronglyDecreasingAgg_lsAgg {m : ℕ} {lam : Fin m → ℝ}
    (hlam : lam ∈ stdSimplexSet m) :
    IsStronglyDecreasingAgg (fun y : Fin m → ℝ ↦ ∑ i, lam i * y i) := by
  rw [mem_stdSimplexSet_iff] at hlam
  exact isStronglyDecreasingAgg_lsAgg_of_nonneg hlam.1
    (exists_pos_of_sum_pos (by linarith [hlam.2]))

/-- **Pareto optimality of linear scalarization minimizers** (Section 3.2, line 239): for strictly
positive weights (`∀ i, 0 < lam i`), any feasible minimizer of `lsAgg lam L` on `S` is Pareto
optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_lsAgg {U ι : Type*} [Fintype ι] {S : Set U} {L : U → ι → ℝ}
    {lam : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hlam : ∀ i, 0 < lam i)
    (hmin : IsMinOn (lsAgg lam L) S θStar) : IsEfficient S L θStar :=
  isEfficient_of_isMinOn_strictlyDecreasingAgg (isStrictlyDecreasingAgg_lsAgg hlam) hθStar hmin

/-- Weak Pareto optimality of linear scalarization minimizers under nonnegative nonzero weights. -/
theorem isWeaklyEfficient_of_isMinOn_lsAgg_of_nonneg {U ι : Type*} [Fintype ι] {S : Set U}
    {L : U → ι → ℝ} {lam : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hlam : ∀ i, 0 ≤ lam i)
    (hpos : ∃ i₀, 0 < lam i₀) (hmin : IsMinOn (lsAgg lam L) S θStar) :
    IsWeaklyEfficient S L θStar :=
  isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg
    (isStronglyDecreasingAgg_lsAgg_of_nonneg hlam hpos) hθStar hmin

/-- Weak Pareto optimality of linear scalarization minimizers for `lam ∈ stdSimplexSet m`. -/
theorem isWeaklyEfficient_of_isMinOn_lsAgg {U : Type*} {m : ℕ} {S : Set U}
    {L : U → Fin m → ℝ} {lam : Fin m → ℝ} {θStar : U} (hθStar : θStar ∈ S)
    (hlam : lam ∈ stdSimplexSet m) (hmin : IsMinOn (lsAgg lam L) S θStar) :
    IsWeaklyEfficient S L θStar :=
  isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg
    (isStronglyDecreasingAgg_lsAgg hlam) hθStar hmin

/-- Linear scalarization preserves convexity on a convex set `S` when `∀ i, 0 ≤ lam i` and each
coordinate objective `θ ↦ L θ i` is convex on `S`. -/
theorem convexOn_lsAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] {S : Set E}
    {lam : ι → ℝ} {L : E → ι → ℝ} (hS : Convex ℝ S) (hlam : ∀ i, 0 ≤ lam i)
    (hL : ∀ i, ConvexOn ℝ S (fun θ ↦ L θ i)) : ConvexOn ℝ S (lsAgg lam L) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [lsAgg_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconv := (hL i).2 hx hy ha hb hab
  calc lam i * L (a • x + b • y) i
      ≤ lam i * (a * L x i + b * L y i) := mul_le_mul_of_nonneg_left hconv (hlam i)
    _ = a * (lam i * L x i) + b * (lam i * L y i) := by ring

end LinearScalarization

/-! ### Tchebycheff and Modified Tchebycheff aggregation (Appendix A.2 items 3–4) -/

section Tchebycheff

/-- Tchebycheff aggregation function
`tcheAgg lam z L θ := max_{i ∈ ι} lam i * (L θ i - z i)` relative to preference weights `lam` and
reference point `z` (Appendix A.2 item 3, Eq. 6). -/
noncomputable def tcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ lam i * (L θ i - z i)

/-- Definitional equality for `tcheAgg`. -/
theorem tcheAgg_def {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    tcheAgg lam z L θ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ lam i * (L θ i - z i) := by rfl

/-- Evaluation lemma for `tcheAgg`. -/
@[simp, grind =]
theorem tcheAgg_apply {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    tcheAgg lam z L θ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ lam i * (L θ i - z i) := by rfl

/-- Each weighted coordinate deviation `lam i * (L θ i - z i)` is bounded above by
`tcheAgg lam z L θ`. -/
theorem le_tcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) (i : ι) :
    lam i * (L θ i - z i) ≤ tcheAgg lam z L θ :=
  Finset.le_sup' (fun j ↦ lam j * (L θ j - z j)) (Finset.mem_univ i)

/-- Upper-bound characterization for `tcheAgg`. -/
theorem tcheAgg_le_iff {U ι : Type*} [Fintype ι] [Nonempty ι] {lam z : ι → ℝ}
    {L : U → ι → ℝ} {θ : U} {c : ℝ} :
    tcheAgg lam z L θ ≤ c ↔ ∀ i, lam i * (L θ i - z i) ≤ c := by
  simp only [tcheAgg_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Strict upper-bound characterization for `tcheAgg`. -/
theorem tcheAgg_lt_iff {U ι : Type*} [Fintype ι] [Nonempty ι] {lam z : ι → ℝ}
    {L : U → ι → ℝ} {θ : U} {c : ℝ} :
    tcheAgg lam z L θ < c ↔ ∀ i, lam i * (L θ i - z i) < c := by
  simp only [tcheAgg_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- When `z ≤ L θ` coordinatewise, `tcheAgg lam z L θ` coincides with
`Multiobjective.chebyshevObj lam z L θ`. -/
theorem tcheAgg_eq_chebyshevObj {U ι : Type*} [Fintype ι] [Nonempty ι] {lam z : ι → ℝ}
    {L : U → ι → ℝ} {θ : U} (hz : ∀ i, z i ≤ L θ i) :
    tcheAgg lam z L θ = chebyshevObj lam z L θ :=
  (chebyshevObj_eq_sup'_sub hz).symm

/-- For nonnegative weights `∀ i, 0 ≤ lam i`, the Tchebycheff aggregation function satisfies
`IsDecreasingAgg`. -/
theorem isDecreasingAgg_tcheAgg {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ} (z : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    IsDecreasingAgg
      (fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ lam i * (y i - z i)) := by
  intro y₁ y₂ hlt
  rw [Finset.sup'_le_iff]
  intro i _
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hlt.le i) (z i)) (hlam i)).trans
    (Finset.le_sup' (fun j ↦ lam j * (y₂ j - z j)) (Finset.mem_univ i))

/-- For strictly positive weights `∀ i, 0 < lam i`, the Tchebycheff aggregation function satisfies
`IsStronglyDecreasingAgg`. -/
theorem isStronglyDecreasingAgg_tcheAgg_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ}
    (z : ι → ℝ) (hlam : ∀ i, 0 < lam i) :
    IsStronglyDecreasingAgg
      (fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ lam i * (y i - z i)) := by
  intro y₁ y₂ hdom
  rw [Finset.sup'_lt_iff]
  intro i _
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right (hdom i) (z i)) (hlam i)).trans_le
    (Finset.le_sup' (fun j ↦ lam j * (y₂ j - z j)) (Finset.mem_univ i))

/-- For strictly positive weights `∀ i, 0 < lam i`, any feasible minimizer of `tcheAgg lam z L` on
`S` is weakly Pareto optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_isMinOn_tcheAgg_of_pos {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {L : U → ι → ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S)
    (hlam : ∀ i, 0 < lam i) (hmin : IsMinOn (tcheAgg lam z L) S θStar) :
    IsWeaklyEfficient S L θStar :=
  isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg
    (isStronglyDecreasingAgg_tcheAgg_of_pos z hlam) hθStar hmin

/-- For nonnegative nonzero weights (`∀ i, 0 ≤ lam i` and `∃ i₀, 0 < lam i₀`) and a lower reference
point (`∀ θ ∈ S, ∀ i, z i ≤ L θ i`), any feasible minimizer of `tcheAgg lam z L` on `S` is weakly
Pareto optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_isMinOn_tcheAgg_of_nonneg {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {L : U → ι → ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S)
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i₀, 0 < lam i₀)
    (hz : ∀ θ ∈ S, ∀ i, z i ≤ L θ i) (hmin : IsMinOn (tcheAgg lam z L) S θStar) :
    IsWeaklyEfficient S L θStar := by
  refine isWeaklyEfficient_of_isMinOn_of_stronglyDominates_lt
    (g := fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ lam i * (y i - z i))
    hθStar (fun θ hθ hdom ↦ ?_) hmin
  obtain ⟨i₀, hi₀⟩ := hpos
  have hpos_star : 0 < tcheAgg lam z L θStar := by
    have hsub : 0 < L θStar i₀ - z i₀ :=
      sub_pos.mpr ((hz θ hθ i₀).trans_lt (hdom i₀))
    exact (mul_pos hi₀ hsub).trans_le (le_tcheAgg lam z L θStar i₀)
  rw [Finset.sup'_lt_iff]
  intro i _
  rcases eq_or_lt_of_le (hlam i) with hzero | hpos_i
  · rw [← hzero, zero_mul]
    exact hpos_star
  · exact (mul_lt_mul_of_pos_left (sub_lt_sub_right (hdom i) (z i)) hpos_i).trans_le
      (le_tcheAgg lam z L θStar i)

/-- **Weak Pareto optimality of Tchebycheff minimizers on the preference simplex**
(Section 3.2, line 239): for any preference vector `lam ∈ stdSimplexSet m` and lower reference point
`∀ θ ∈ S, ∀ i, z i ≤ L θ i`, any feasible minimizer of `tcheAgg lam z L` on `S` is weakly Pareto
optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_isMinOn_tcheAgg_of_stdSimplexSet {U : Type*} {m : ℕ}
    [Nonempty (Fin m)] {S : Set U} {L : U → Fin m → ℝ} {lam z : Fin m → ℝ} {θStar : U}
    (hθStar : θStar ∈ S) (hlam : lam ∈ stdSimplexSet m) (hz : ∀ θ ∈ S, ∀ i, z i ≤ L θ i)
    (hmin : IsMinOn (tcheAgg lam z L) S θStar) : IsWeaklyEfficient S L θStar := by
  rw [mem_stdSimplexSet_iff] at hlam
  exact isWeaklyEfficient_of_isMinOn_tcheAgg_of_nonneg hθStar hlam.1
    (exists_pos_of_sum_pos (by linarith [hlam.2])) hz hmin

/-- **Minimizing `tcheAgg` on `posSimplexSet (Fin 2)` yields weak but not strict Pareto
optimality** (Section 3.2, line 239): for `lam = ![1 / 2, 1 / 2] ∈ posSimplexSet (Fin 2)` (hence
also in `stdSimplexSet 2`), reference point `z = ![0, 0]`, and feasible set
`S = {![2, 2], ![2, 1]}`, the point `θStar = ![2, 2] ∈ S` minimizes `tcheAgg lam z id` on `S` and
is weakly Pareto optimal, yet fails to be Pareto optimal (`¬ IsEfficient S id θStar`). -/
theorem exists_posSimplexSet_isMinOn_tcheAgg_not_isEfficient :
    ∃ (lam z : Fin 2 → ℝ) (S : Set (Fin 2 → ℝ)) (θStar : Fin 2 → ℝ),
      lam ∈ posSimplexSet (Fin 2) ∧
      lam ∈ stdSimplexSet 2 ∧
      (∀ θ ∈ S, ∀ i, z i ≤ θ i) ∧
      θStar ∈ S ∧
      IsMinOn (tcheAgg lam z id) S θStar ∧
      IsWeaklyEfficient S id θStar ∧
      ¬ IsEfficient S id θStar := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z : Fin 2 → ℝ := ![0, 0]
  let S : Set (Fin 2 → ℝ) := {![2, 2], ![2, 1]}
  have hlam_pos : lam ∈ posSimplexSet (Fin 2) := half_half_mem_posSimplexSet
  have hlam_std : lam ∈ stdSimplexSet 2 := posSimplexSet_subset_stdSimplexSet 2 hlam_pos
  have hz : ∀ θ ∈ S, ∀ i, z i ≤ θ i := by
    rintro θ (rfl | rfl) i <;> fin_cases i <;> norm_num [z]
  have hmem : (![2, 2] : Fin 2 → ℝ) ∈ S := Set.mem_insert _ _
  have hval_22 : tcheAgg lam z id ![2, 2] = 1 := by
    apply le_antisymm
    · rw [tcheAgg_le_iff]
      intro i; fin_cases i <;> norm_num [lam, z]
    · exact (by norm_num [lam, z] : (1 : ℝ) ≤ lam 0 * ((![2, 2] : Fin 2 → ℝ) 0 - z 0)).trans
        (le_tcheAgg lam z id ![2, 2] 0)
  have hmin : IsMinOn (tcheAgg lam z id) S ![2, 2] := by
    refine isMinOn_iff.mpr ?_
    rintro θ (rfl | rfl)
    · exact le_rfl
    · rw [hval_22]
      exact (by norm_num [lam, z] : (1 : ℝ) ≤ lam 0 * ((![2, 1] : Fin 2 → ℝ) 0 - z 0)).trans
        (le_tcheAgg lam z id ![2, 1] 0)
  exact ⟨lam, z, S, ![2, 2], hlam_pos, hlam_std, hz, hmem, hmin,
    isWeaklyEfficient_sharpness_uniqueness, not_isEfficient_sharpness_uniqueness⟩

/-- Helper evaluating `tcheAgg` at `θStar` with reciprocal weights `(L θStar i - z i)⁻¹` to `1`. -/
theorem tcheAgg_inv_sub_self {U ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℝ}
    {L : U → ι → ℝ} {θStar : U} (hz : ∀ i, z i < L θStar i) :
    tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L θStar = 1 := by
  apply le_antisymm
  · rw [tcheAgg_le_iff]
    intro i
    exact (inv_mul_cancel₀ (sub_pos.mpr (hz i)).ne').le
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    calc (1 : ℝ) = (L θStar i₀ - z i₀)⁻¹ * (L θStar i₀ - z i₀) :=
          (inv_mul_cancel₀ (sub_pos.mpr (hz i₀)).ne').symm
      _ ≤ tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L θStar :=
          le_tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L θStar i₀

/-- **Reciprocal-weight exact recovery for Tchebycheff scalarization** (Section 4.1, line 450):
every weakly Pareto-optimal solution `θStar` with `∀ i, z i < L θStar i` minimizes
`tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L` over `S` (with no convexity hypothesis). -/
theorem isMinOn_tcheAgg_inv_sub_of_isWeaklyEfficient {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {z : ι → ℝ} {L : U → ι → ℝ} {θStar : U} (hW : IsWeaklyEfficient S L θStar)
    (hz : ∀ i, z i < L θStar i) :
    IsMinOn (tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L) S θStar := by
  refine isMinOn_iff.mpr fun θ hθ ↦ ?_
  rw [tcheAgg_inv_sub_self hz]
  obtain ⟨i₀, hi₀⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 θ hθ
  have hpos : 0 < L θStar i₀ - z i₀ := sub_pos.mpr (hz i₀)
  calc (1 : ℝ) = (L θStar i₀ - z i₀)⁻¹ * (L θStar i₀ - z i₀) :=
        (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ (L θStar i₀ - z i₀)⁻¹ * (L θ i₀ - z i₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hi₀ (z i₀)) (inv_nonneg.mpr hpos.le)
    _ ≤ tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L θ :=
        le_tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L θ i₀

/-- **Convexity preservation of Tchebycheff scalarization** (Section 4.1, line 450): if `S` is
convex, `∀ i, 0 ≤ lam i`, and each objective `θ ↦ L θ i` is convex on `S`, then `tcheAgg lam z L`
is convex on `S`. -/
theorem convexOn_tcheAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {lam z : ι → ℝ} {L : E → ι → ℝ} (hS : Convex ℝ S) (hlam : ∀ i, 0 ≤ lam i)
    (hL : ∀ i, ConvexOn ℝ S (fun θ ↦ L θ i)) : ConvexOn ℝ S (tcheAgg lam z L) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, tcheAgg_le_iff]
  intro i
  have hconv := (hL i).2 hx hy ha hb hab
  have hsub : L (a • x + b • y) i - z i ≤ a * (L x i - z i) + b * (L y i - z i) := by
    calc L (a • x + b • y) i - z i
        ≤ (a * L x i + b * L y i) - (a + b) * z i := by
          rw [hab, one_mul]; exact sub_le_sub_right hconv (z i)
      _ = a * (L x i - z i) + b * (L y i - z i) := by ring
  calc lam i * (L (a • x + b • y) i - z i)
      ≤ lam i * (a * (L x i - z i) + b * (L y i - z i)) :=
        mul_le_mul_of_nonneg_left hsub (hlam i)
    _ = a * (lam i * (L x i - z i)) + b * (lam i * (L y i - z i)) := by ring
    _ ≤ a * tcheAgg lam z L x + b * tcheAgg lam z L y :=
        add_le_add (mul_le_mul_of_nonneg_left (le_tcheAgg lam z L x i) ha)
          (mul_le_mul_of_nonneg_left (le_tcheAgg lam z L y i) hb)

/-- Modified Tchebycheff aggregation function
`mtcheAgg lam z L θ := max_{i ∈ ι} (L θ i - z i) / lam i` relative to strictly positive preference
weights `lam` and reference point `z` (Appendix A.2 item 4, Eq. 7). -/
noncomputable def mtcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (L θ i - z i) / lam i

/-- Definitional equality for `mtcheAgg`. -/
theorem mtcheAgg_def {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    mtcheAgg lam z L θ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (L θ i - z i) / lam i := by rfl

/-- Evaluation lemma for `mtcheAgg`. -/
@[simp, grind =]
theorem mtcheAgg_apply {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    mtcheAgg lam z L θ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (L θ i - z i) / lam i := by rfl

/-- Bridge expressing `mtcheAgg lam z L θ` as `tcheAgg (fun i ↦ (lam i)⁻¹) z L θ`. -/
theorem mtcheAgg_eq_tcheAgg_inv {U ι : Type*} [Fintype ι] [Nonempty ι] (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    mtcheAgg lam z L θ = tcheAgg (fun i ↦ (lam i)⁻¹) z L θ := by
  simp only [mtcheAgg_apply, tcheAgg_apply, div_eq_inv_mul]

/-- For strictly positive weights `∀ i, 0 < lam i`, the modified Tchebycheff aggregation map
satisfies `IsDecreasingAgg`. -/
theorem isDecreasingAgg_mtcheAgg {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ} (z : ι → ℝ)
    (hlam : ∀ i, 0 < lam i) :
    IsDecreasingAgg
      (fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y i - z i) / lam i) := by
  have hfun :
      (fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y i - z i) / lam i) =
        (fun y : ι → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun i ↦ (lam i)⁻¹ * (y i - z i)) := by
    ext y; simp only [div_eq_inv_mul]
  rw [hfun]
  exact isDecreasingAgg_tcheAgg z fun i ↦ (inv_pos.mpr (hlam i)).le

/-- For strictly positive weights `∀ i, 0 < lam i`, the modified Tchebycheff aggregation map
satisfies `IsStronglyDecreasingAgg`. -/
theorem isStronglyDecreasingAgg_mtcheAgg {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ}
    (z : ι → ℝ) (hlam : ∀ i, 0 < lam i) :
    IsStronglyDecreasingAgg
      (fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y i - z i) / lam i) := by
  have hfun :
      (fun y : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y i - z i) / lam i) =
        (fun y : ι → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun i ↦ (lam i)⁻¹ * (y i - z i)) := by
    ext y; simp only [div_eq_inv_mul]
  rw [hfun]
  exact isStronglyDecreasingAgg_tcheAgg_of_pos z fun i ↦ inv_pos.mpr (hlam i)

/-- For strictly positive weights `∀ i, 0 < lam i`, any feasible minimizer of `mtcheAgg lam z L` on
`S` is weakly Pareto optimal (`IsWeaklyEfficient S L θStar`). -/
theorem isWeaklyEfficient_of_isMinOn_mtcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] {S : Set U}
    {L : U → ι → ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hlam : ∀ i, 0 < lam i)
    (hmin : IsMinOn (mtcheAgg lam z L) S θStar) : IsWeaklyEfficient S L θStar :=
  isWeaklyEfficient_of_isMinOn_stronglyDecreasingAgg
    (isStronglyDecreasingAgg_mtcheAgg z hlam) hθStar hmin

/-- For strictly positive weights `∀ i, 0 < lam i`, any unique feasible minimizer of
`mtcheAgg lam z L` on `S` is Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_unique_isMinOn_mtcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] {S : Set U}
    {L : U → ι → ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hlam : ∀ i, 0 < lam i)
    (hmin : IsMinOn (mtcheAgg lam z L) S θStar)
    (huniq : ∀ θ ∈ S, IsMinOn (mtcheAgg lam z L) S θ → θ = θStar) :
    IsEfficient S L θStar :=
  isEfficient_of_unique_isMinOn_decreasingAgg (isDecreasingAgg_mtcheAgg z hlam) hθStar hmin huniq

/-- **Direct-weight exact recovery for Modified Tchebycheff scalarization**: every weakly
Pareto-optimal solution `θStar` with `∀ i, z i < L θStar i` minimizes
`mtcheAgg (fun i ↦ L θStar i - z i) z L` over `S`. -/
theorem isMinOn_mtcheAgg_sub_of_isWeaklyEfficient {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {z : ι → ℝ} {L : U → ι → ℝ} {θStar : U} (hW : IsWeaklyEfficient S L θStar)
    (hz : ∀ i, z i < L θStar i) :
    IsMinOn (mtcheAgg (fun i ↦ L θStar i - z i) z L) S θStar := by
  have hfun :
      mtcheAgg (fun i ↦ L θStar i - z i) z L =
        tcheAgg (fun i ↦ (L θStar i - z i)⁻¹) z L := by
    ext θ; exact mtcheAgg_eq_tcheAgg_inv _ z L θ
  rw [hfun]
  exact isMinOn_tcheAgg_inv_sub_of_isWeaklyEfficient hW hz

/-- Convexity preservation of Modified Tchebycheff scalarization when `S` is convex,
`∀ i, 0 < lam i`, and each objective `θ ↦ L θ i` is convex on `S`. -/
theorem convexOn_mtcheAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {lam z : ι → ℝ} {L : E → ι → ℝ} (hS : Convex ℝ S) (hlam : ∀ i, 0 < lam i)
    (hL : ∀ i, ConvexOn ℝ S (fun θ ↦ L θ i)) : ConvexOn ℝ S (mtcheAgg lam z L) := by
  have hfun : mtcheAgg lam z L = tcheAgg (fun i ↦ (lam i)⁻¹) z L := by
    ext θ; exact mtcheAgg_eq_tcheAgg_inv lam z L θ
  rw [hfun]
  exact convexOn_tcheAgg hS (fun i ↦ (inv_pos.mpr (hlam i)).le) hL

end Tchebycheff

end Papers.arxiv_2409_02969

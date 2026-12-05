module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.FourierMotzkin
public import Papers.arxiv_2404_03767.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parametric Optimization Solution Graphs and Finite Polyhedral Unions

Formalizes Section 4.1 (`dev.tex:5-201`) of Forrest Laine, *Mathematical Program Networks*
(`arXiv:2404.03767v2`), under standard Lean axioms:

- **Parametric slices, Euclidean joint balls, and solution graphs**: parameter slices `slice`,
  joint Euclidean open balls `euclidProdBall`, parametric local-optimum solution graphs
  `parametricSolGraph`, closure-relaxed solution graphs `closedParametricSolGraph`, and localized
  solution graphs `localParametricSolGraph`.
- **Closure and localization reductions**: unconditional `closedParametricSolGraph_inter_subset`,
  slice-closure identity `parametricSolGraph_eq_closed_inter_of_slice_closure`, unconditional
  mixed-polyhedron identity `parametricSolGraph_eq_closed_inter_of_isMixedPolyhedron`, and exact
  localization `parametricSolGraph_inter_euclidProdBall_eq`.
- **Active closure pieces and finite unions**: active piece sets `activeClosurePieces`, local
  monotonicity `exists_pos_activeClosurePieces_subset`, unconditional sufficiency
  `mem_parametricSolGraph_biUnion_of_forall_activeClosurePieces`, slice-closure global/local
  powerset decompositions, unconditional mixed-polyhedron union formulas via `sliceClosureDomain`,
  and genuine-carrier counterexamples when slice-closure compatibility fails.

## Main declarations

- `Papers.arxiv_2404_03767.slice`, `Papers.arxiv_2404_03767.euclidProdBall`,
  `Papers.arxiv_2404_03767.parametricSolGraph`,
  `Papers.arxiv_2404_03767.closedParametricSolGraph`,
  `Papers.arxiv_2404_03767.localParametricSolGraph`.
- `Papers.arxiv_2404_03767.closedParametricSolGraph_inter_subset`,
  `Papers.arxiv_2404_03767.parametricSolGraph_eq_closed_inter_of_slice_closure`,
  `Papers.arxiv_2404_03767.parametricSolGraph_eq_closed_inter_of_isMixedPolyhedron`,
  `Papers.arxiv_2404_03767.parametricSolGraph_inter_euclidProdBall_eq`.
- `Papers.arxiv_2404_03767.activeClosurePieces`,
  `Papers.arxiv_2404_03767.exists_pos_activeClosurePieces_subset`,
  `Papers.arxiv_2404_03767.mem_parametricSolGraph_biUnion_of_forall_activeClosurePieces`,
  `Papers.arxiv_2404_03767.mem_parametricSolGraph_biUnion_iff_of_slice_closure`,
  `Papers.arxiv_2404_03767.parametricSolGraph_biUnion_eq_powerset_of_slice_closure`, and
  `exists_pos_parametricSolGraph_biUnion_inter_ball_eq_of_slice_closure`.
- `Papers.arxiv_2404_03767.sliceClosureDomain`,
  `Papers.arxiv_2404_03767.isMixedPolyhedron_sliceClosureDomain`,
  `Papers.arxiv_2404_03767.mem_parametricSolGraph_biUnion_iff_of_isMixedPolyhedron`,
  `Papers.arxiv_2404_03767.parametricSolGraph_biUnion_eq_of_isMixedPolyhedron`.
- `Papers.arxiv_2404_03767.exists_counterexample_lemma_closure`,
  `Papers.arxiv_2404_03767.exists_counterexample_biUnion_activeClosurePieces`.

## Source correspondence

- `dev.tex:6-21`: `slice`, `euclidProdBall`, `parametricSolGraph`.
- `dev.tex:23-53`:
  `closedParametricSolGraph`, `closedParametricSolGraph_inter_subset`,
  `parametricSolGraph_eq_closed_inter_of_slice_closure`,
  `parametricSolGraph_eq_closed_inter_of_isMixedPolyhedron`.
- `dev.tex:55-88`:
  `localParametricSolGraph`, `parametricSolGraph_inter_euclidProdBall_eq`.
- `dev.tex:90-144`: `activeClosurePieces`, `exists_pos_activeClosurePieces_subset`.
- `dev.tex:146-201`:
  `mem_parametricSolGraph_biUnion_of_forall_activeClosurePieces`,
  `mem_parametricSolGraph_biUnion_iff_of_slice_closure`,
  `parametricSolGraph_biUnion_eq_powerset_of_slice_closure`,
  `exists_pos_parametricSolGraph_biUnion_inter_ball_eq_of_slice_closure`,
  `sliceClosureDomain`, `mem_parametricSolGraph_biUnion_iff_of_isMixedPolyhedron`,
  `parametricSolGraph_biUnion_eq_of_isMixedPolyhedron`.

## Formalization Notes

- In `dev.tex:23-53`, line 52 assumes `slice (closure C) w ⊆
  closure (slice C w)`. This holds unconditionally when `C` is a single mixed polyhedron
  (`parametricSolGraph_eq_closed_inter_of_isMixedPolyhedron`), but can fail on finite unions of
  mixed polyhedra (`exists_counterexample_lemma_closure`).
- In `dev.tex:146-200`, `(⇒)` of Lemma 4.4 and `(⊆)` of Corollaries 4.5 and 4.6 inherit
  the same slice-closure issue when `(x*, w) ∈ closure (U j)` has empty `w`-slice in `U j`
  (`exists_counterexample_biUnion_activeClosurePieces`). Filtering pieces by `sliceClosureDomain`
  restores an unconditional mixed-polyhedron union formula
  (`mem_parametricSolGraph_biUnion_iff_of_isMixedPolyhedron`,
  `parametricSolGraph_biUnion_eq_of_isMixedPolyhedron`).
-/

public section

namespace Papers.arxiv_2404_03767

open Set

/-! ### 1. Slices, Euclidean joint balls, and parametric solution graphs -/

section BasicDefs

/-- The slice `C_w := {x | (x, w) ∈ C}` of a product set `C ⊆ α × β` at parameter `w : β`. -/
def slice {α β : Type*} (C : Set (α × β)) (w : β) : Set α := {x | (x, w) ∈ C}

theorem slice_def {α β : Type*} (C : Set (α × β)) (w : β) : slice C w = {x | (x, w) ∈ C} := by rfl

@[simp, grind =]
theorem mem_slice_iff {α β : Type*} {C : Set (α × β)} {w : β} {x : α} :
    x ∈ slice C w ↔ (x, w) ∈ C := by rfl

@[simp]
theorem slice_inter {α β : Type*} (C₁ C₂ : Set (α × β)) (w : β) :
    slice (C₁ ∩ C₂) w = slice C₁ w ∩ slice C₂ w := by rfl

@[simp]
theorem slice_iUnion {α β ι : Type*} (U : ι → Set (α × β)) (w : β) :
    slice (⋃ i, U i) w = ⋃ i, slice (U i) w := by ext x; simp

theorem slice_mono {α β : Type*} {C₁ C₂ : Set (α × β)} (h : C₁ ⊆ C₂) (w : β) :
    slice C₁ w ⊆ slice C₂ w := fun _ hx ↦ h hx

/-- Closure of a parameter slice is always contained in the parameter slice of the closure. -/
theorem closure_slice_subset_slice_closure {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (C : Set (α × β)) (w : β) : closure (slice C w) ⊆ slice (closure C) w :=
  (continuous_id.prodMk continuous_const).closure_preimage_subset C

variable {n m : ℕ}

/-- Open Euclidean `ε`-ball around `p = (x̃, w̃)` in `ℝ^n × ℝ^m` with respect to the joint
Euclidean norm `√(‖x - x̃‖^2 + ‖w - w̃‖^2)`. -/
def euclidProdBall (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {q | Real.sqrt (‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2) < ε}

theorem euclidProdBall_def (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    euclidProdBall p ε = {q | Real.sqrt (‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2) < ε} := by rfl

@[simp, grind =]
theorem mem_euclidProdBall_iff {p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} : q ∈ euclidProdBall p ε ↔ Real.sqrt (‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2) < ε := by rfl

/-- The center `p` belongs to `euclidProdBall p ε` whenever `0 < ε`. -/
theorem self_mem_euclidProdBall (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    {ε : ℝ} (hε : 0 < ε) : p ∈ euclidProdBall p ε := by simp [hε]

/-- Squared-norm characterization of membership in `euclidProdBall p ε` when `0 < ε`. -/
theorem mem_euclidProdBall_iff_sq {p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} (hε : 0 < ε) :
    q ∈ euclidProdBall p ε ↔ ‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2 < ε ^ 2 := by
  rw [mem_euclidProdBall_iff, Real.sqrt_lt' hε]

private theorem euclidProdBall_subset_ball
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    euclidProdBall p ε ⊆ Metric.ball p ε := by
  intro q hq
  rw [mem_euclidProdBall_iff] at hq
  have hε : 0 < ε := lt_of_le_of_lt (Real.sqrt_nonneg _) hq
  have hsq := (mem_euclidProdBall_iff_sq hε).mp hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨by nlinarith [norm_nonneg (q.1 - p.1), sq_nonneg ‖q.2 - p.2‖],
    by nlinarith [norm_nonneg (q.2 - p.2), sq_nonneg ‖q.1 - p.1‖]⟩

/-- Joint Euclidean open balls in `ℝ^n × ℝ^m` are open in the product topology. -/
theorem isOpen_euclidProdBall (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    IsOpen (euclidProdBall p ε) :=
  isOpen_Iio.preimage <| Real.continuous_sqrt.comp <|
    ((continuous_fst.sub continuous_const).norm.pow 2).add
      ((continuous_snd.sub continuous_const).norm.pow 2)

/-- Every parameter slice of a joint Euclidean open ball is open in `ℝ^n`. -/
theorem isOpen_slice_euclidProdBall (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (w : EuclideanSpace ℝ (Fin m)) : IsOpen (slice (euclidProdBall p ε) w) :=
  (isOpen_euclidProdBall p ε).preimage (continuous_id.prodMk continuous_const)

/-- Local-optimum solution graph `S` of the parametric optimization problem minimizing
`x ↦ f(x, w)` subject to `(x, w) ∈ C`. -/
def parametricSolGraph (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | p ∈ C ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
    ‖x - p.1‖ < ε → x ∈ slice C p.2 → f p ≤ f (x, p.2)}

theorem parametricSolGraph_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    parametricSolGraph f C =
      {p | p ∈ C ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖x - p.1‖ < ε → x ∈ slice C p.2 → f p ≤ f (x, p.2)} := by rfl

@[simp, grind =]
theorem mem_parametricSolGraph_iff {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ parametricSolGraph f C ↔
      p ∈ C ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖x - p.1‖ < ε → x ∈ slice C p.2 → f p ≤ f (x, p.2) := by rfl

/-- Every point of `parametricSolGraph f C` belongs to the feasible set `C`. -/
theorem parametricSolGraph_subset (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    parametricSolGraph f C ⊆ C := fun _ hp ↦ hp.1

/-- Solution graph `Ŝ` of the parametric optimization problem over `closure C`. -/
def closedParametricSolGraph (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  parametricSolGraph f (closure C)

theorem closedParametricSolGraph_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    closedParametricSolGraph f C = parametricSolGraph f (closure C) := by rfl

@[simp, grind =]
theorem mem_closedParametricSolGraph_iff
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ closedParametricSolGraph f C ↔
      p ∈ closure C ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖x - p.1‖ < ε → x ∈ slice (closure C) p.2 → f p ≤ f (x, p.2) := by rfl

end BasicDefs

/-! ### 2. Closure reduction for parametric solution graphs -/

section ClosureReduction

variable {n m : ℕ}

/-- Unconditional inclusion `Ŝ ∩ C ⊆ S`: any feasible point of `C` that is locally optimal in
`closure C` is locally optimal in `C`. -/
theorem closedParametricSolGraph_inter_subset
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    closedParametricSolGraph f C ∩ C ⊆ parametricSolGraph f C := by
  rintro p ⟨hp_cl, hpC⟩
  obtain ⟨_, ε, hε, hopt⟩ := mem_closedParametricSolGraph_iff.mp hp_cl
  exact ⟨hpC, ε, hε, fun x hx hxC ↦ hopt x hx (subset_closure hxC)⟩

private theorem le_on_ball_closure_of_continuous
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} (hf : Continuous fun x ↦ f (x, p.2))
    (hopt : ∀ y : EuclideanSpace ℝ (Fin n), ‖y - p.1‖ < ε → y ∈ S → f p ≤ f (y, p.2))
    {x : EuclideanSpace ℝ (Fin n)} (hx_norm : ‖x - p.1‖ < ε) (hx_cl : x ∈ closure S) :
    f p ≤ f (x, p.2) := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (Metric.ball p.1 ε ∩ {y : EuclideanSpace ℝ (Fin n) | f (y, p.2) < f p}) :=
    Metric.isOpen_ball.inter (isOpen_Iio.preimage hf)
  have hx_mem : x ∈ Metric.ball p.1 ε ∩ {y : EuclideanSpace ℝ (Fin n) | f (y, p.2) < f p} :=
    ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hx_norm, hlt⟩
  obtain ⟨y, ⟨hy_ball, hy_lt⟩, hyS⟩ := mem_closure_iff.mp hx_cl _ hopen hx_mem
  exact not_le_of_gt hy_lt (hopt y (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball) hyS)

/-- Under slice-wise continuity of `f` and slice-closure compatibility on nonempty slices,
`parametricSolGraph f C = closedParametricSolGraph f C ∩ C`. -/
theorem parametricSolGraph_eq_closed_inter_of_slice_closure
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w))
    (hslice : ∀ w, (slice C w).Nonempty → slice (closure C) w ⊆ closure (slice C w)) :
    parametricSolGraph f C = closedParametricSolGraph f C ∩ C := by
  refine Subset.antisymm ?_ (closedParametricSolGraph_inter_subset f C)
  rintro p ⟨hpC, ε, hε, hopt⟩
  refine ⟨mem_closedParametricSolGraph_iff.mpr
    ⟨subset_closure hpC, ε, hε, fun x hx hx_cl ↦ ?_⟩, hpC⟩
  exact le_on_ball_closure_of_continuous (hf p.2) hopt hx (hslice p.2 ⟨p.1, hpC⟩ hx_cl)

/-- Unconditional closure reduction for mixed halfspace polyhedra: if `f` is continuous in `x` for
each `w` and `C` is a mixed polyhedron, then
`parametricSolGraph f C = closedParametricSolGraph f C ∩ C`. -/
theorem parametricSolGraph_eq_closed_inter_of_isMixedPolyhedron
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w)) (hC : Convex.IsMixedPolyhedron C) :
    parametricSolGraph f C = closedParametricSolGraph f C ∩ C :=
  parametricSolGraph_eq_closed_inter_of_slice_closure hf
    fun _ hne ↦ (hC.closure_slice_eq_of_nonempty hne).symm.subset

end ClosureReduction

/-! ### 3. Localization to joint Euclidean balls -/

section Localization

variable {n m : ℕ}

/-- Localized parametric solution graph `S̃_ε(p)` over `C ∩ euclidProdBall p ε`. -/
def localParametricSolGraph (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  parametricSolGraph f (C ∩ euclidProdBall p ε)

theorem localParametricSolGraph_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    localParametricSolGraph f C p ε = parametricSolGraph f (C ∩ euclidProdBall p ε) := by rfl

@[simp, grind =]
theorem mem_localParametricSolGraph_iff
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {ε : ℝ} :
    q ∈ localParametricSolGraph f C p ε ↔
      q ∈ C ∩ euclidProdBall p ε ∧ ∃ ε' > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖x - q.1‖ < ε' → x ∈ slice (C ∩ euclidProdBall p ε) q.2 → f q ≤ f (x, q.2) := by rfl

/-- Intersecting `parametricSolGraph f C` with `euclidProdBall p ε` coincides with the solution
graph of `C ∩ euclidProdBall p ε`. -/
theorem parametricSolGraph_inter_euclidProdBall_eq
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    parametricSolGraph f C ∩ euclidProdBall p ε = localParametricSolGraph f C p ε := by
  ext q
  simp only [mem_inter_iff, mem_parametricSolGraph_iff, mem_localParametricSolGraph_iff,
    slice_inter]
  refine ⟨fun ⟨⟨hqC, ε', hε', hopt⟩, hqB⟩ ↦
    ⟨⟨hqC, hqB⟩, ε', hε', fun x hx ⟨hxC, _⟩ ↦ hopt x hx hxC⟩, ?_⟩
  rintro ⟨⟨hqC, hqB⟩, ε₁, hε₁, hopt⟩
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.mp (isOpen_slice_euclidProdBall p ε q.2) q.1 hqB
  refine ⟨⟨hqC, min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx hxC ↦ ?_⟩, hqB⟩
  have hxB := hball
    (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hx (min_le_right _ _))
  exact hopt x (lt_of_lt_of_le hx (min_le_left _ _)) ⟨hxC, hxB⟩

end Localization

/-! ### 4. Active closure pieces and local monotonicity -/

section ActiveClosurePieces

variable {n m : ℕ} {ι : Type*}

/-- Index subset `γ_U(p) := {j ∈ J | p ∈ closure (U j)}` of pieces whose closures contain `p`. -/
noncomputable def activeClosurePieces (J : Finset ι)
    (U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : Finset ι := by
  classical exact J.filter fun j ↦ p ∈ closure (U j)

@[simp, grind =]
theorem mem_activeClosurePieces_iff {J : Finset ι}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {j : ι} :
    j ∈ activeClosurePieces J U p ↔ j ∈ J ∧ p ∈ closure (U j) := by
  classical simp [activeClosurePieces]

/-- Every index in `activeClosurePieces J U p` belongs to `J`. -/
theorem activeClosurePieces_subset (J : Finset ι)
    (U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    activeClosurePieces J U p ⊆ J := fun _ hj ↦ (mem_activeClosurePieces_iff.mp hj).1

/-- Around any `p`, there exists `ε > 0` such that `activeClosurePieces J U q ⊆
activeClosurePieces J U p` for all `q ∈ euclidProdBall p ε`. -/
theorem exists_pos_activeClosurePieces_subset (J : Finset ι)
    (U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ∃ ε > 0, ∀ q ∈ euclidProdBall p ε,
      activeClosurePieces J U q ⊆ activeClosurePieces J U p := by
  classical
  let O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⋂ j ∈ J.filter (fun j ↦ p ∉ closure (U j)), (closure (U j))ᶜ
  have hO_open : IsOpen O := isOpen_biInter_finset fun _ _ ↦ isClosed_closure.isOpen_compl
  have hpO : p ∈ O := by
    simp only [O, mem_iInter, Finset.mem_filter, mem_compl_iff]
    exact fun _ ⟨_, hnot⟩ ↦ hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO_open p hpO
  refine ⟨ε, hε, fun q hq j hj ↦ ?_⟩
  rw [mem_activeClosurePieces_iff] at hj ⊢
  refine ⟨hj.1, by_contra fun hnot ↦ ?_⟩
  have hqO := hball (euclidProdBall_subset_ball p ε hq)
  simp only [O, mem_iInter, Finset.mem_filter, mem_compl_iff] at hqO
  exact hqO j ⟨hj.1, hnot⟩ hj.2

private theorem exists_pos_forall_finset (s : Finset ι) (P : ι → ℝ → Prop)
    (hmono : ∀ i ∈ s, ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → P i r₂ → P i r₁)
    (hex : ∀ i ∈ s, ∃ r > 0, P i r) : ∃ r > 0, ∀ i ∈ s, P i r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨r₁, hr₁, hP₁⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨r₂, hr₂, hP₂⟩ := ih (fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hex i (Finset.mem_insert_of_mem hi))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hmono i (Finset.mem_insert_self i s) (min_le_left _ _) hP₁
    · exact hmono i (Finset.mem_insert_of_mem his) (min_le_right _ _) (hP₂ i his)

end ActiveClosurePieces

/-! ### 5. Finite-union characterizations and mixed-polyhedron formulas -/

section FiniteUnions

variable {n m : ℕ} {ι : Type*}

/-- Unconditional sufficiency for finite unions: if `p ∈ ⋃ j ∈ J, U j` and `p` is locally optimal
in `closure (U j)` for every `j ∈ activeClosurePieces J U p`, then `p` is locally optimal in
`⋃ j ∈ J, U j`. -/
theorem mem_parametricSolGraph_biUnion_of_forall_activeClosurePieces {J : Finset ι}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hpU : p ∈ ⋃ j ∈ J, U j)
    (hall : ∀ j ∈ activeClosurePieces J U p, p ∈ parametricSolGraph f (closure (U j))) :
    p ∈ parametricSolGraph f (⋃ j ∈ J, U j) := by
  obtain ⟨ε₀, hε₀, hact⟩ := exists_pos_activeClosurePieces_subset J U p
  obtain ⟨ε₁, hε₁, hopt⟩ := exists_pos_forall_finset (activeClosurePieces J U p)
    (fun j r ↦ ∀ x, ‖x - p.1‖ < r → x ∈ slice (closure (U j)) p.2 → f p ≤ f (x, p.2))
    (fun _ _ _ _ hle hr x hx ↦ hr x (lt_of_lt_of_le hx hle)) (fun j hj ↦ (hall j hj).2)
  refine ⟨hpU, min ε₀ ε₁, lt_min hε₀ hε₁, fun x hx hxU ↦ ?_⟩
  simp only [mem_slice_iff, mem_iUnion] at hxU
  obtain ⟨j, hjJ, hxj⟩ := hxU
  have hx_ball : (x, p.2) ∈ euclidProdBall p ε₀ := by
    rw [mem_euclidProdBall_iff_sq hε₀]
    have hlt : ‖x - p.1‖ < ε₀ := lt_of_lt_of_le hx (min_le_left _ _)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    nlinarith [norm_nonneg (x - p.1)]
  have hj_p := hact (x, p.2) hx_ball (mem_activeClosurePieces_iff.mpr ⟨hjJ, subset_closure hxj⟩)
  exact hopt j hj_p x (lt_of_lt_of_le hx (min_le_right _ _)) (subset_closure hxj)

/-- Under slice-wise continuity of `f` and slice-closure compatibility across `U j`, local
optimality on `⋃ j ∈ J, U j` is equivalent to feasibility together with local optimality on
`closure (U j)` for all `j ∈ activeClosurePieces J U p`. -/
theorem mem_parametricSolGraph_biUnion_iff_of_slice_closure {J : Finset ι}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w))
    (hslice : ∀ j ∈ J, ∀ q ∈ closure (U j), q.1 ∈ closure (slice (U j) q.2))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ parametricSolGraph f (⋃ j ∈ J, U j) ↔
      p ∈ (⋃ j ∈ J, U j) ∧
        ∀ j ∈ activeClosurePieces J U p, p ∈ parametricSolGraph f (closure (U j)) := by
  refine ⟨fun ⟨hpU, ε, hε, hopt⟩ ↦ ⟨hpU, fun j hj ↦ ?_⟩,
    fun ⟨hpU, hall⟩ ↦ mem_parametricSolGraph_biUnion_of_forall_activeClosurePieces hpU hall⟩
  obtain ⟨hjJ, hp_cl⟩ := mem_activeClosurePieces_iff.mp hj
  refine ⟨hp_cl, ε, hε, fun x hx_norm hx_cl ↦ ?_⟩
  exact le_on_ball_closure_of_continuous (hf p.2)
    (fun y hy_norm hy_mem ↦ hopt y hy_norm (mem_biUnion hjJ hy_mem))
    hx_norm (hslice j hjJ (x, p.2) hx_cl)

/-- Global powerset decomposition of `parametricSolGraph f (⋃ j ∈ J, U j)` under slice-wise
continuity of `f` and slice-closure compatibility. -/
theorem parametricSolGraph_biUnion_eq_powerset_of_slice_closure [DecidableEq ι] {J : Finset ι}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w))
    (hslice : ∀ j ∈ J, ∀ q ∈ closure (U j), q.1 ∈ closure (slice (U j) q.2)) :
    parametricSolGraph f (⋃ j ∈ J, U j) =
      ⋃ J₁ ∈ J.powerset,
        (⋃ j ∈ J, U j) ∩
          (⋂ j₁ ∈ J₁, parametricSolGraph f (closure (U j₁))) ∩
          (⋂ j₂ ∈ J \ J₁, (closure (U j₂))ᶜ) := by
  ext p
  rw [mem_parametricSolGraph_biUnion_iff_of_slice_closure hf hslice]
  simp only [mem_iUnion, Finset.mem_powerset, mem_inter_iff, mem_iInter, Finset.mem_sdiff,
    mem_compl_iff]
  refine ⟨fun ⟨hpU, hall⟩ ↦ ⟨activeClosurePieces J U p, activeClosurePieces_subset J U p,
    ⟨hpU, hall⟩, fun j₂ ⟨hj₂J, hj₂_not⟩ hp_cl ↦
      hj₂_not (mem_activeClosurePieces_iff.mpr ⟨hj₂J, hp_cl⟩)⟩, ?_⟩
  rintro ⟨J₁, _, ⟨hpU, hJ₁⟩, hJ₂⟩
  refine ⟨hpU, fun j hj ↦ ?_⟩
  obtain ⟨hjJ, hp_cl⟩ := mem_activeClosurePieces_iff.mp hj
  exact if hj₁ : j ∈ J₁ then hJ₁ j hj₁ else False.elim (hJ₂ j ⟨hjJ, hj₁⟩ hp_cl)

/-- Local powerset decomposition of `parametricSolGraph f (⋃ j ∈ J, U j) ∩ euclidProdBall p ε`
indexed only over subsets of `activeClosurePieces J U p`. -/
theorem exists_pos_parametricSolGraph_biUnion_inter_ball_eq_of_slice_closure [DecidableEq ι]
    {J : Finset ι} {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w))
    (hslice : ∀ j ∈ J, ∀ q ∈ closure (U j), q.1 ∈ closure (slice (U j) q.2))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ∃ ε > 0,
      parametricSolGraph f (⋃ j ∈ J, U j) ∩ euclidProdBall p ε =
        ⋃ J₁ ∈ (activeClosurePieces J U p).powerset,
          (⋃ j ∈ J, U j) ∩
            (⋂ j₁ ∈ J₁, parametricSolGraph f (closure (U j₁))) ∩
            (⋂ j₂ ∈ activeClosurePieces J U p \ J₁, (closure (U j₂))ᶜ) ∩
            euclidProdBall p ε := by
  obtain ⟨ε, hε, hsub⟩ := exists_pos_activeClosurePieces_subset J U p
  refine ⟨ε, hε, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_parametricSolGraph_biUnion_iff_of_slice_closure hf hslice,
    mem_iUnion, Finset.mem_powerset, mem_iInter, Finset.mem_sdiff, mem_compl_iff]
  constructor
  · rintro ⟨⟨hqU, hall⟩, hqB⟩
    refine ⟨activeClosurePieces J U q, hsub q hqB, ⟨⟨hqU, hall⟩, fun j₂ ⟨hj₂_p, hj₂_not⟩ hq_cl ↦
      hj₂_not (mem_activeClosurePieces_iff.mpr ⟨activeClosurePieces_subset J U p hj₂_p, hq_cl⟩)⟩,
      hqB⟩
  · rintro ⟨J₁, _, ⟨⟨hqU, hJ₁⟩, hJ₂⟩, hqB⟩
    refine ⟨⟨hqU, fun j hj_q ↦ ?_⟩, hqB⟩
    exact if hj₁ : j ∈ J₁ then hJ₁ j hj₁
      else False.elim (hJ₂ j ⟨hsub q hqB hj_q, hj₁⟩ (mem_activeClosurePieces_iff.mp hj_q).2)

/-- Domain `{p | p.1 ∈ closure (slice V p.2)}` where `p.1` belongs to the closure of the
`p.2`-slice of `V`. -/
def sliceClosureDomain (V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ∈ closure (slice V p.2)}

theorem sliceClosureDomain_def (V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    sliceClosureDomain V = {p | p.1 ∈ closure (slice V p.2)} := by rfl

@[simp, grind =]
theorem mem_sliceClosureDomain_iff
    {V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ sliceClosureDomain V ↔ p.1 ∈ closure (slice V p.2) := by rfl

/-- Every point of `sliceClosureDomain V` belongs to `closure V`. -/
theorem sliceClosureDomain_subset_closure
    (V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    sliceClosureDomain V ⊆ closure V :=
  fun p hp ↦ closure_slice_subset_slice_closure V p.2 hp

/-- For a mixed halfspace polyhedron `V`, `sliceClosureDomain V` equals `closure V` intersected
with `Prod.snd ⁻¹' (Prod.snd '' V)`. -/
theorem sliceClosureDomain_eq_of_isMixedPolyhedron
    {V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hV : Convex.IsMixedPolyhedron V) :
    sliceClosureDomain V = closure V ∩ (Prod.snd ⁻¹' (Prod.snd '' V)) := by
  ext p
  simp only [mem_sliceClosureDomain_iff, mem_inter_iff, mem_preimage, mem_image]
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := closure_nonempty_iff.mp ⟨p.1, hp⟩
    exact ⟨closure_slice_subset_slice_closure V p.2 hp, (x, p.2), hx, rfl⟩
  · rintro ⟨hp_cl, ⟨x, _⟩, hxw, rfl⟩
    have hne : (slice V p.2).Nonempty := ⟨x, hxw⟩
    rw [slice_def, hV.closure_slice_eq_of_nonempty hne]
    exact hp_cl

/-- For every mixed halfspace polyhedron `V`, `sliceClosureDomain V` is a mixed polyhedron. -/
theorem isMixedPolyhedron_sliceClosureDomain
    {V : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hV : Convex.IsMixedPolyhedron V) :
    Convex.IsMixedPolyhedron (sliceClosureDomain V) := by
  rw [sliceClosureDomain_eq_of_isMixedPolyhedron hV]
  exact (Convex.IsMixedPolyhedron.of_isConvexPolyhedron hV.isConvexPolyhedron_closure).inter
    (hV.exists_snd_image_euclidean.preimage
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).toContinuousAffineMap)

/-- Unconditional mixed-polyhedron union characterization: if `f` is slice-wise continuous and
each `U j` (`j ∈ J`) is a mixed polyhedron, then `p ∈ parametricSolGraph f (⋃ j ∈ J, U j)` iff
`p ∈ ⋃ j ∈ J, U j` and `p ∈ parametricSolGraph f (closure (U j))` whenever
`p ∈ sliceClosureDomain (U j)`. -/
theorem mem_parametricSolGraph_biUnion_iff_of_isMixedPolyhedron {J : Finset ι}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w)) (hU : ∀ j ∈ J, Convex.IsMixedPolyhedron (U j))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ parametricSolGraph f (⋃ j ∈ J, U j) ↔
      p ∈ (⋃ j ∈ J, U j) ∧
        ∀ j ∈ J, p ∈ sliceClosureDomain (U j) → p ∈ parametricSolGraph f (closure (U j)) := by
  constructor
  · rintro ⟨hpU, ε, hε, hopt⟩
    refine ⟨hpU, fun j hj hp_scd ↦ ?_⟩
    rw [mem_sliceClosureDomain_iff] at hp_scd
    have hne : (slice (U j) p.2).Nonempty := closure_nonempty_iff.mp ⟨p.1, hp_scd⟩
    refine ⟨closure_slice_subset_slice_closure (U j) p.2 hp_scd, ε, hε, fun x hx_norm hx_cl ↦ ?_⟩
    have hx_cl_slice : x ∈ closure (slice (U j) p.2) := by
      rw [slice_def, (hU j hj).closure_slice_eq_of_nonempty hne]
      exact hx_cl
    exact le_on_ball_closure_of_continuous (hf p.2)
      (fun y hy_norm hy_mem ↦ hopt y hy_norm (mem_biUnion hj hy_mem)) hx_norm hx_cl_slice
  · rintro ⟨hpU, hall⟩
    have hex : ∀ j ∈ J, ∃ r > 0, ∀ x, ‖x - p.1‖ < r → x ∈ slice (U j) p.2 → f p ≤ f (x, p.2) := by
      intro j hj
      by_cases hp_scd : p ∈ sliceClosureDomain (U j)
      · obtain ⟨_, r, hr, hopt_j⟩ := hall j hj hp_scd
        exact ⟨r, hr, fun x hx hx_mem ↦ hopt_j x hx (subset_closure hx_mem)⟩
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl p.1 hp_scd
        exact ⟨r, hr, fun x hx hx_mem ↦ False.elim <| hball
          (by simpa [Metric.mem_ball, dist_eq_norm] using hx) (subset_closure hx_mem)⟩
    obtain ⟨ε, hε, hopt⟩ := exists_pos_forall_finset J
      (fun j r ↦ ∀ x, ‖x - p.1‖ < r → x ∈ slice (U j) p.2 → f p ≤ f (x, p.2))
      (fun _ _ _ _ hle hr x hx ↦ hr x (lt_of_lt_of_le hx hle)) hex
    refine ⟨hpU, ε, hε, fun x hx hxU ↦ ?_⟩
    simp only [mem_slice_iff, mem_iUnion] at hxU
    obtain ⟨j, hjJ, hxj⟩ := hxU
    exact hopt j hjJ x hx hxj

/-- Unconditional set-algebraic formula for the solution graph of a finite union of mixed
halfspace polyhedra. -/
theorem parametricSolGraph_biUnion_eq_of_isMixedPolyhedron {J : Finset ι}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {U : ι → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : ∀ w, Continuous fun x ↦ f (x, w)) (hU : ∀ j ∈ J, Convex.IsMixedPolyhedron (U j)) :
    parametricSolGraph f (⋃ j ∈ J, U j) =
      (⋃ j ∈ J, U j) ∩
        ⋂ j ∈ J, (parametricSolGraph f (closure (U j)) ∪ (sliceClosureDomain (U j))ᶜ) := by
  ext p
  rw [mem_parametricSolGraph_biUnion_iff_of_isMixedPolyhedron hf hU]
  simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ imp_iff_or_not)

end FiniteUnions

/-! ### 6. Counterexamples when slice-closure compatibility fails -/

section Counterexamples

private def counterexampleCost (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  p.1 0

private def counterexampleOriginPiece :
    Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := {(0, 0)}

private def counterexampleUpperHalfspace :
    Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := {p | 0 < p.2 0}

private theorem norm_const_fin_one (r : ℝ) :
    ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |r| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1)),
    abs_nonneg r]

private theorem isQuadraticFunc_counterexampleCost (w : EuclideanSpace ℝ (Fin 1)) :
    IsQuadraticFunc fun x : EuclideanSpace ℝ (Fin 1) ↦ counterexampleCost (x, w) := by
  rw [isQuadraticFunc_iff]
  refine ⟨0, WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ), 0, fun _ _ ↦ by simp, fun x ↦ ?_⟩
  simp [counterexampleCost, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private theorem isMixedPolyhedron_counterexampleOriginPiece :
    Convex.IsMixedPolyhedron counterexampleOriginPiece := by
  let e1 := EuclideanSpace ℝ (Fin 1)
  let l₁ : (e1 × e1) →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ e1 e1)
  let l₂ : (e1 × e1) →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ e1 e1)
  have heq : counterexampleOriginPiece =
      ({p | l₁.toContinuousAffineMap p ≤ 0} ∩ {p | (-l₁).toContinuousAffineMap p ≤ 0}) ∩
        ({p | l₂.toContinuousAffineMap p ≤ 0} ∩ {p | (-l₂).toContinuousAffineMap p ≤ 0}) := by
    ext ⟨x, w⟩
    change (x, w) = (0, 0) ↔ (x 0 ≤ 0 ∧ -(x 0) ≤ 0) ∧ (w 0 ≤ 0 ∧ -(w 0) ≤ 0)
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨hx, hw⟩ ↦ by subst hx hw; simp,
      fun ⟨⟨hx1, hx2⟩, ⟨hw1, hw2⟩⟩ ↦
        ⟨by ext i; fin_cases i; simp; linarith, by ext i; fin_cases i; simp; linarith⟩⟩
  rw [heq]
  exact ((Convex.isMixedPolyhedron_setOf_le _).inter (Convex.isMixedPolyhedron_setOf_le _)).inter
    ((Convex.isMixedPolyhedron_setOf_le _).inter (Convex.isMixedPolyhedron_setOf_le _))

private theorem isMixedPolyhedron_counterexampleUpperHalfspace :
    Convex.IsMixedPolyhedron counterexampleUpperHalfspace := by
  let e1 := EuclideanSpace ℝ (Fin 1)
  let l₂ : (e1 × e1) →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ e1 e1)
  have heq : counterexampleUpperHalfspace = {p | (-l₂).toContinuousAffineMap p < 0} := by
    ext ⟨x, w⟩; change 0 < w 0 ↔ -(w 0) < 0; exact neg_lt_zero.symm
  exact heq ▸ Convex.isMixedPolyhedron_setOf_lt _

private theorem mem_closure_counterexampleUpperHalfspace (x : EuclideanSpace ℝ (Fin 1)) :
    (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈ closure counterexampleUpperHalfspace := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  refine ⟨(x, WithLp.toLp 2 fun _ : Fin 1 ↦ δ / 2), half_pos hδ, ?_⟩
  rw [Prod.dist_eq, dist_self, max_lt_iff, dist_zero_left, norm_const_fin_one,
    abs_of_pos (half_pos hδ)]
  exact ⟨hδ, by linarith⟩

private theorem origin_mem_solGraph_union :
    ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      parametricSolGraph counterexampleCost
        (counterexampleOriginPiece ∪ counterexampleUpperHalfspace) := by
  refine ⟨Or.inl rfl, 1, one_pos, fun x _ hx ↦ ?_⟩
  rcases hx with hx0 | hx1
  · simp only [counterexampleOriginPiece, mem_singleton_iff, Prod.mk.injEq] at hx0
    rcases hx0 with ⟨rfl, _⟩; exact le_rfl
  · change 0 < (0 : EuclideanSpace ℝ (Fin 1)) 0 at hx1; simp at hx1

private theorem origin_notMem_solGraph_of_forall_slice_zero
    {V : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hV : ∀ x : EuclideanSpace ℝ (Fin 1), (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈ V) :
    ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∉
      parametricSolGraph counterexampleCost V := by
  rintro ⟨_, ε, hε, hopt⟩
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ -(ε / 2)
  have hx_norm : ‖x - (0, 0).1‖ < ε := by
    change ‖x - 0‖ < ε
    rw [sub_zero, norm_const_fin_one, abs_neg, abs_of_pos (half_pos hε)]; linarith
  have hle : (0 : ℝ) ≤ -(ε / 2) := by simpa [counterexampleCost, x] using hopt x hx_norm (hV x)
  linarith

/-- Genuine-carrier counterexample on `ℝ^1 × ℝ^1` showing that `parametricSolGraph f C` need not
equal `closedParametricSolGraph f C ∩ C` when `C` is a nonempty polyhedral union and `f` is a
continuous slice-wise quadratic linear cost. -/
theorem exists_counterexample_lemma_closure :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      Continuous f ∧ (∀ w, IsQuadraticFunc fun x ↦ f (x, w)) ∧
      Convex.IsPolyhedralUnion C ∧ C.Nonempty ∧
      (0, 0) ∈ parametricSolGraph f C ∧ (0, 0) ∉ closedParametricSolGraph f C ∩ C ∧
      parametricSolGraph f C ≠ closedParametricSolGraph f C ∩ C := by
  refine ⟨counterexampleCost, counterexampleOriginPiece ∪ counterexampleUpperHalfspace,
    (EuclideanSpace.proj 0).continuous.comp continuous_fst, isQuadraticFunc_counterexampleCost,
    isMixedPolyhedron_counterexampleOriginPiece.isPolyhedralUnion.union
      isMixedPolyhedron_counterexampleUpperHalfspace.isPolyhedralUnion,
    ⟨(0, 0), Or.inl rfl⟩, origin_mem_solGraph_union,
    fun ⟨hcl, _⟩ ↦ origin_notMem_solGraph_of_forall_slice_zero
      (fun x ↦ closure_mono subset_union_right (mem_closure_counterexampleUpperHalfspace x)) hcl,
    fun heq ↦ origin_notMem_solGraph_of_forall_slice_zero
      (fun x ↦ closure_mono subset_union_right (mem_closure_counterexampleUpperHalfspace x))
      (heq ▸ origin_mem_solGraph_union).1⟩

/-- Genuine-carrier counterexample on two mixed-polyhedron pieces `U : Fin 2 → Set (ℝ^1 × ℝ^1)`
showing that without slice-closure compatibility, `(0, 0)` belongs to
`parametricSolGraph f (⋃ j ∈ univ, U j)` with `1 ∈ activeClosurePieces univ U (0, 0)` while
`(0, 0) ∉ parametricSolGraph f (closure (U 1))`, refuting the unguarded `(⇒)` implication of
the union lemma as well as the unguarded global and local powerset decompositions. -/
theorem exists_counterexample_biUnion_activeClosurePieces :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (U : Fin 2 → Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      Continuous f ∧ (∀ w, IsQuadraticFunc fun x ↦ f (x, w)) ∧
      (∀ j, Convex.IsMixedPolyhedron (U j)) ∧
      (0, 0) ∈ parametricSolGraph f (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) ∧
      (1 : Fin 2) ∈ activeClosurePieces Finset.univ U (0, 0) ∧
      (0, 0) ∉ parametricSolGraph f (closure (U 1)) ∧
      parametricSolGraph f (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) ≠
        (⋃ J₁ ∈ (Finset.univ : Finset (Fin 2)).powerset,
          (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) ∩
            (⋂ j₁ ∈ J₁, parametricSolGraph f (closure (U j₁))) ∩
            (⋂ j₂ ∈ (Finset.univ : Finset (Fin 2)) \ J₁, (closure (U j₂))ᶜ)) ∧
      (∀ ε > 0,
        parametricSolGraph f (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) ∩
            euclidProdBall (0, 0) ε ≠
          ⋃ J₁ ∈ (activeClosurePieces Finset.univ U (0, 0)).powerset,
            (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) ∩
              (⋂ j₁ ∈ J₁, parametricSolGraph f (closure (U j₁))) ∩
              (⋂ j₂ ∈ activeClosurePieces Finset.univ U (0, 0) \ J₁, (closure (U j₂))ᶜ) ∩
              euclidProdBall (0, 0) ε) := by
  let U : Fin 2 → Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ![counterexampleOriginPiece, counterexampleUpperHalfspace]
  have hU_eq : (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) =
      counterexampleOriginPiece ∪ counterexampleUpperHalfspace := by
    ext p; simp [Fin.exists_fin_two, U]
  have h1_act : (1 : Fin 2) ∈ activeClosurePieces Finset.univ U (0, 0) :=
    mem_activeClosurePieces_iff.mpr
      ⟨Finset.mem_univ 1, mem_closure_counterexampleUpperHalfspace 0⟩
  have h1_not_sol : (0, 0) ∉ parametricSolGraph counterexampleCost (closure (U 1)) :=
    origin_notMem_solGraph_of_forall_slice_zero mem_closure_counterexampleUpperHalfspace
  have h0_sol : (0, 0) ∈
      parametricSolGraph counterexampleCost (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) :=
    hU_eq ▸ origin_mem_solGraph_union
  refine ⟨counterexampleCost, U, (EuclideanSpace.proj 0).continuous.comp continuous_fst,
    isQuadraticFunc_counterexampleCost, fun j ↦ ?_, h0_sol, h1_act, h1_not_sol, ?_, ?_⟩
  · fin_cases j
    · exact isMixedPolyhedron_counterexampleOriginPiece
    · exact isMixedPolyhedron_counterexampleUpperHalfspace
  · intro heq
    have hmem := heq ▸ h0_sol
    simp only [mem_iUnion, Finset.mem_powerset, mem_inter_iff, mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_compl_iff] at hmem
    obtain ⟨J₁, _, ⟨_, hJ₁⟩, hJ₂⟩ := hmem
    exact if h1 : (1 : Fin 2) ∈ J₁ then h1_not_sol (hJ₁ 1 h1)
      else hJ₂ 1 h1 (mem_closure_counterexampleUpperHalfspace 0)
  · intro ε hε heq
    have hmem : (0, 0) ∈
        parametricSolGraph counterexampleCost (⋃ j ∈ (Finset.univ : Finset (Fin 2)), U j) ∩
          euclidProdBall (0, 0) ε := ⟨h0_sol, self_mem_euclidProdBall (0, 0) hε⟩
    rw [heq] at hmem
    simp only [mem_iUnion, Finset.mem_powerset, mem_inter_iff, mem_iInter, Finset.mem_sdiff,
      mem_compl_iff] at hmem
    obtain ⟨J₁, _, ⟨⟨_, hJ₁⟩, hJ₂⟩, _⟩ := hmem
    exact if h1 : (1 : Fin 2) ∈ J₁ then h1_not_sol (hJ₁ 1 h1)
      else hJ₂ 1 ⟨h1_act, h1⟩ (mem_closure_counterexampleUpperHalfspace 0)

end Counterexamples

end Papers.arxiv_2404_03767

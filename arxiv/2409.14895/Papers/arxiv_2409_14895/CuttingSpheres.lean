module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2409_14895.OuterApproximation

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Cutting Spheres Algorithm and Global Convergence

Formalizes the cutting spheres outer approximation algorithm for weakly convex constrained
quadratic optimization problems and establishes its well-definedness, subdifferential stability for
quadratically tilted constraint functions, and global convergence of iterates and objective values.

## Main declarations

* `Papers.arxiv_2409_14895.HasCompactSublevelCont`,
  `Papers.arxiv_2409_14895.exists_mem_solutionSet_of_isClosed`: standing sublevel continuity
  condition and existence of global optimal solutions to Problem `(P)`.
* `Papers.arxiv_2409_14895.alg1OuterSet`, `Papers.arxiv_2409_14895.IsCuttingSpheresRun`,
  `Papers.arxiv_2409_14895.HasConstCurvature`: outer approximation sequence `O_{k-1}`, execution
  traces of the cutting spheres scheme, and constant-curvature minorant selection.
* `Papers.arxiv_2409_14895.exists_cuttingSpheresRun`,
  `Papers.arxiv_2409_14895.IsCuttingSpheresRun.cumulative_inclusions`,
  `Papers.arxiv_2409_14895.IsCuttingSpheresRun.isMinOn_alg1OuterSet`,
  `Papers.arxiv_2409_14895.IsCuttingSpheresRun.mem_quadObjSublevel`: well-definedness, cumulative
  outer approximation inclusions, and sublevel invariance of the cutting spheres algorithm.
* `Papers.arxiv_2409_14895.violatedSet_eq_empty_iff_mem_solutionSet`,
  `Papers.arxiv_2409_14895.optVal_eq_sInf_alg1OuterSet_of_violatedSet_eq_empty`,
  `Papers.arxiv_2409_14895.counterexample_lem_alg1_converse`: finite-termination optimality
  characterization, forward optimal-value identity, and explicit counterexample to the converse
  optimal-value implication.
* `Papers.arxiv_2409_14895.subdifferential_convergence_cluster`,
  `Papers.arxiv_2409_14895.subdifferential_convergence_of_differentiableAt`: sequential
  compactness, graph closedness, and gradient convergence of Moreau subgradients of `quadTilt`.
* `Papers.arxiv_2409_14895.cuttingSpheres_convergence_cluster`,
  `Papers.arxiv_2409_14895.cuttingSpheres_convergence_unique`,
  `Papers.arxiv_2409_14895.cuttingSpheres_convergence_obj`: cluster-point optimality, full
  sequence convergence under solution uniqueness, and monotone convergence of objective values.

## Source correspondence

Formalizes Sections 4 and 5 of `CopyWeakConv.tex`
(`arXiv:2409.14895v1`):
* Assumption  and solution existence (`CopyWeakConv.tex:646-654`).
* Algorithm  (`CopyWeakConv.tex:660-681`).
* Lemma  and cumulative inclusions
  (`CopyWeakConv.tex:683-713`).
* Lemma  (`CopyWeakConv.tex:718-741`).
* Theorem  (`CopyWeakConv.tex:748-788`).
* Remark  (`CopyWeakConv.tex:791-802`).
* Theorem  (`CopyWeakConv.tex:805-922`).

## Formalization notes

* In Lemma  (`CopyWeakConv.tex:718-741`), the forward implication
  `I(x_k) = ∅ ⇒ J^* = min_{x ∈ O_{k-1}} J(x)` holds
  (`optVal_eq_sInf_alg1OuterSet_of_violatedSet_eq_empty`), and `I(x_k) = ∅` is equivalent to
  `x_k ∈ S_A` (`violatedSet_eq_empty_iff_mem_solutionSet`), matching the prose motivation at
  `CopyWeakConv.tex:717`. However, the converse implication
  `J^* = min_{x ∈ O_{k-1}} J(x) ⇒ I(x_k) = ∅` (specifically `J(x_k) ≥ J^* ⇒ x_k ∈ A` at
  `CopyWeakConv.tex:738`) does not hold in general because the nonconvex sphere-complement set
  `O_{k-1}` can admit both feasible and infeasible global minimizers of `J` attaining `J^*`; see
  `counterexample_lem_alg1_converse` and `Papers/arxiv_2409_14895/README.md`.
* In Theorem  (`CopyWeakConv.tex:805-922`), the proof at line 864 invokes
  the constant-curvature minorant form of Remark , which is made explicit via
  `HasConstCurvature`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Standing Sublevel Continuity Assumption and Solution Existence -/

section StandingAssumption

variable {E : Type*} [NormedAddCommGroup E]

/-- Standing sublevel continuity condition on Problem `(P)` centered at `z` at level `α`: the
feasible set is nonempty, `optVal f z < α`, and all constraint functions `f i` are finite and
continuous as real-valued functions on a common open neighborhood `U` of `quadObjSublevel z α`. -/
def HasCompactSublevelCont {ι : Type*} (f : ι → E → EReal) (z : E) (α : ℝ) : Prop :=
  (feasibleSet f).Nonempty ∧ optVal f z < α ∧
    ∃ U : Set E, IsOpen U ∧ quadObjSublevel z α ⊆ U ∧
      ∀ i : ι, (∀ x ∈ U, f i x ≠ ⊥ ∧ f i x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (f i x).toReal) U

theorem hasCompactSublevelCont_def {ι : Type*} (f : ι → E → EReal) (z : E) (α : ℝ) :
    HasCompactSublevelCont f z α =
      ((feasibleSet f).Nonempty ∧ optVal f z < α ∧
        ∃ U : Set E, IsOpen U ∧ quadObjSublevel z α ⊆ U ∧
          ∀ i : ι, (∀ x ∈ U, f i x ≠ ⊥ ∧ f i x ≠ ⊤) ∧
            ContinuousOn (fun x ↦ (f i x).toReal) U) := by rfl

@[simp]
theorem hasCompactSublevelCont_iff {ι : Type*} {f : ι → E → EReal} {z : E} {α : ℝ} :
    HasCompactSublevelCont f z α ↔
      (feasibleSet f).Nonempty ∧ optVal f z < α ∧
        ∃ U : Set E, IsOpen U ∧ quadObjSublevel z α ⊆ U ∧
          ∀ i : ι, (∀ x ∈ U, f i x ≠ ⊥ ∧ f i x ≠ ⊤) ∧
            ContinuousOn (fun x ↦ (f i x).toReal) U := Iff.rfl

/-- Under `HasCompactSublevelCont f z α`, the level `α` is strictly positive and `z` belongs to
`quadObjSublevel z α`. -/
theorem HasCompactSublevelCont.center_mem_quadObjSublevel {ι : Type*} {f : ι → E → EReal}
    {z : E} {α : ℝ} (h : HasCompactSublevelCont f z α) :
    z ∈ quadObjSublevel z α := by
  rw [mem_quadObjSublevel_iff, quadObj_self]
  exact le_of_lt (lt_of_le_of_lt (optVal_nonneg f z) h.2.1)

/-- Under `HasCompactSublevelCont f z α`, the sublevel set `quadObjSublevel z α` is contained in
the interior of `effDom (f i)` for every constraint index `i`. -/
theorem HasCompactSublevelCont.sublevel_subset_interior_effDom {ι : Type*} {f : ι → E → EReal}
    {z : E} {α : ℝ} (h : HasCompactSublevelCont f z α) (i : ι) :
    quadObjSublevel z α ⊆ interior (effDom (f i)) := by
  obtain ⟨U, hU_open, hsub, hU⟩ := h.2.2
  refine hsub.trans (hU_open.subset_interior_iff.mpr fun x hx ↦ ?_)
  exact mem_effDom_iff.mpr ((hU i).1 x hx).2

end StandingAssumption

section SolutionExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- When all constraint functions are lower semicontinuous and the feasible set is nonempty,
Problem `(P)` admits at least one global optimal solution. -/
theorem exists_mem_solutionSet_of_isClosed {ι : Type*} {f : ι → E → EReal} (z : E)
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hne : (feasibleSet f).Nonempty) :
    (solutionSet f z).Nonempty := by
  obtain ⟨x₀, hx₀, hmin⟩ :=
    exists_isMinOn_quadObj_of_isClosed z (isClosed_feasibleSet hlsc) hne
  exact ⟨x₀, mem_solutionSet_iff.mpr ⟨hx₀, hmin⟩⟩

end SolutionExistence

/-! ### Cutting Spheres Algorithm and Outer Approximation Invariance -/

section CuttingSpheresDefs

variable {E : Type*}

/-- Shifted outer approximation sets of the cutting spheres scheme, indexing `O_{-1} = Set.univ`
at `0` and `O_k = outerApproxSet f x φ k` at `k + 1`. -/
def alg1OuterSet {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) : ℕ → Set E
  | 0 => Set.univ
  | k + 1 => outerApproxSet f x φ k

theorem alg1OuterSet_def {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) (k : ℕ) :
    alg1OuterSet f x φ k = match k with
      | 0 => Set.univ
      | m + 1 => outerApproxSet f x φ m := by
  cases k <;> rfl

@[simp]
theorem alg1OuterSet_zero {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) :
    alg1OuterSet f x φ 0 = Set.univ := by
  rw [alg1OuterSet_def]

@[simp]
theorem alg1OuterSet_succ {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) (k : ℕ) :
    alg1OuterSet f x φ (k + 1) = outerApproxSet f x φ k := by
  rw [alg1OuterSet_def]

/-- When no constraint is violated at `x k`, the outer approximation set is preserved unchanged:
`alg1OuterSet f x φ (k + 1) = alg1OuterSet f x φ k`. -/
theorem alg1OuterSet_succ_of_violatedSet_eq_empty {ι : Type*} {f : ι → E → EReal}
    {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {k : ℕ} (hempty : violatedSet f (x k) = ∅) :
    alg1OuterSet f x φ (k + 1) = alg1OuterSet f x φ k := by
  cases k with
  | zero =>
    rw [alg1OuterSet_succ, alg1OuterSet_zero]
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ mem_outerApproxSet_iff.mpr fun ℓ hℓ i hi ↦ ?_⟩
    rw [Nat.le_zero.mp hℓ, hempty] at hi
    exact False.elim hi
  | succ m =>
    rw [alg1OuterSet_succ, alg1OuterSet_succ, outerApproxSet_succ, hempty]
    ext y
    simp

/-- The shifted outer approximation sets `alg1OuterSet f x φ` form a decreasing sequence of sets. -/
theorem alg1OuterSet_antitone {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (φ : ℕ → ι → E → ℝ) :
    Antitone (alg1OuterSet f x φ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => exact Set.subset_univ _
  | succ m =>
    rw [alg1OuterSet_succ, alg1OuterSet_succ]
    exact outerApproxSet_antitone f x φ (Nat.le_succ m)

end CuttingSpheresDefs

section QuadObjMin

variable {E : Type*} [NormedAddCommGroup E]

/-- Minimizing `quadObj z` on a set `S` is equivalent to minimizing the squared Euclidean distance
`y ↦ ‖y - z‖ ^ 2` on `S`. -/
theorem isMinOn_quadObj_iff_norm_sq {z x₀ : E} {S : Set E} :
    IsMinOn (quadObj z) S x₀ ↔ IsMinOn (fun y : E ↦ ‖y - z‖ ^ 2) S x₀ := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hle : quadObj z x₀ ≤ quadObj z y := h hy
    rw [quadObj_apply, quadObj_apply] at hle
    change ‖x₀ - z‖ ^ 2 ≤ ‖y - z‖ ^ 2
    linarith
  · have hle : ‖x₀ - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := h hy
    change quadObj z x₀ ≤ quadObj z y
    rw [quadObj_apply, quadObj_apply]
    linarith

end QuadObjMin

section CuttingSpheresRun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Execution trace of the cutting spheres scheme on Problem `(P)` centered at `z`: starts at
`x 0 = z`, selects abstract subgradients `φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)` at violated
constraints, chooses `x (k + 1)` minimizing `quadObj z` over `outerApproxSet f x φ k` whenever
`violatedSet f (x k)` is nonempty, and repeats `x (k + 1) = x k` when `violatedSet f (x k) = ∅`. -/
def IsCuttingSpheresRun {ι : Type*} (ρ : ι → ℝ) (f : ι → E → EReal) (z : E)
    (x : ℕ → E) (φ : ℕ → ι → E → ℝ) : Prop :=
  x 0 = z ∧
    (∀ k : ℕ, ∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
    (∀ k : ℕ, (violatedSet f (x k)).Nonempty →
      x (k + 1) ∈ outerApproxSet f x φ k ∧
        IsMinOn (quadObj z) (outerApproxSet f x φ k) (x (k + 1))) ∧
    (∀ k : ℕ, violatedSet f (x k) = ∅ → x (k + 1) = x k)

theorem isCuttingSpheresRun_def {ι : Type*} (ρ : ι → ℝ) (f : ι → E → EReal) (z : E)
    (x : ℕ → E) (φ : ℕ → ι → E → ℝ) :
    IsCuttingSpheresRun ρ f z x φ =
      (x 0 = z ∧
        (∀ k : ℕ, ∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
        (∀ k : ℕ, (violatedSet f (x k)).Nonempty →
          x (k + 1) ∈ outerApproxSet f x φ k ∧
            IsMinOn (quadObj z) (outerApproxSet f x φ k) (x (k + 1))) ∧
        (∀ k : ℕ, violatedSet f (x k) = ∅ → x (k + 1) = x k)) := by rfl

@[simp]
theorem isCuttingSpheresRun_iff {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {z : E}
    {x : ℕ → E} {φ : ℕ → ι → E → ℝ} :
    IsCuttingSpheresRun ρ f z x φ ↔
      x 0 = z ∧
        (∀ k : ℕ, ∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
        (∀ k : ℕ, (violatedSet f (x k)).Nonempty →
          x (k + 1) ∈ outerApproxSet f x φ k ∧
            IsMinOn (quadObj z) (outerApproxSet f x φ k) (x (k + 1))) ∧
        (∀ k : ℕ, violatedSet f (x k) = ∅ → x (k + 1) = x k) := Iff.rfl

/-- Constant-curvature choice of quadratic elementary minorants across all iterations: for every
iteration `k` and constraint index `i`, `φ k i = quadMinorantFun (a i) (b k i) 0`. -/
def HasConstCurvature {ι : Type*} (a : ι → ℝ) (b : ℕ → ι → E)
    (φ : ℕ → ι → E → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i : ι, φ k i = quadMinorantFun (a i) (b k i) 0

theorem hasConstCurvature_def {ι : Type*} (a : ι → ℝ) (b : ℕ → ι → E)
    (φ : ℕ → ι → E → ℝ) :
    HasConstCurvature a b φ = (∀ k : ℕ, ∀ i : ι, φ k i = quadMinorantFun (a i) (b k i) 0) := by
  rfl

@[simp]
theorem hasConstCurvature_iff {ι : Type*} {a : ι → ℝ} {b : ℕ → ι → E}
    {φ : ℕ → ι → E → ℝ} :
    HasConstCurvature a b φ ↔ ∀ k : ℕ, ∀ i : ι, φ k i = quadMinorantFun (a i) (b k i) 0 := Iff.rfl

/-- Any cutting spheres run whose active minorants `φ k i` (`i ∈ violatedSet f (x k)`) have fixed
curvatures `a i` admits a canonical extension `(b, φ')` with identical iterates `x` satisfying
`HasConstCurvature a b φ'`. -/
theorem exists_hasConstCurvature_of_violatedSet {ι : Type*} {ρ a : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ)
    (hact : ∀ k : ℕ, ∀ i ∈ violatedSet f (x k), ∃ b : E, φ k i = quadMinorantFun (a i) b 0) :
    ∃ (b : ℕ → ι → E) (φ' : ℕ → ι → E → ℝ),
      IsCuttingSpheresRun ρ f z x φ' ∧ HasConstCurvature a b φ' := by
  classical
  let b : ℕ → ι → E := fun k i ↦
    if hi : i ∈ violatedSet f (x k) then (hact k i hi).choose else 0
  let φ' : ℕ → ι → E → ℝ := fun k i ↦ quadMinorantFun (a i) (b k i) 0
  have hagree : ∀ k : ℕ, ∀ i ∈ violatedSet f (x k), φ' k i = φ k i := by
    intro k i hi
    dsimp only [φ', b]
    rw [dite_eq_left hi, ← (hact k i hi).choose_spec]
  have houter : ∀ k : ℕ, outerApproxSet f x φ' k = outerApproxSet f x φ k := by
    intro k
    ext y
    simp only [mem_outerApproxSet_iff]
    refine forall₂_congr fun ℓ _ ↦ forall₂_congr fun i hi ↦ ?_
    rw [hagree ℓ i hi]
  refine ⟨b, φ', ⟨hrun.1, ?_, ?_, hrun.2.2.2⟩, fun _ _ ↦ rfl⟩
  · intro k i hi
    rw [hagree k i hi]
    exact hrun.2.1 k i hi
  · intro k hne
    rw [houter k]
    exact hrun.2.2.1 k hne

/-- Every outer approximation set `alg1OuterSet f x φ k` of a cutting spheres run contains the
feasible set `feasibleSet f`. -/
theorem IsCuttingSpheresRun.feasibleSet_subset_alg1OuterSet {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) (k : ℕ) :
    feasibleSet f ⊆ alg1OuterSet f x φ k := by
  cases k with
  | zero => exact Set.subset_univ _
  | succ m =>
    rw [alg1OuterSet_succ]
    exact feasibleSet_subset_outerApproxSet fun ℓ _ i hi ↦ hrun.2.1 ℓ i hi

/-- Cumulative outer approximation inclusions: `feasibleSet f ⊆ O_k ⊆ O_{k-1} ⊆ ... ⊆ O_{-1}` for
every cutting spheres run. -/
theorem IsCuttingSpheresRun.cumulative_inclusions {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) :
    (∀ k : ℕ, feasibleSet f ⊆ alg1OuterSet f x φ k) ∧ Antitone (alg1OuterSet f x φ) :=
  ⟨hrun.feasibleSet_subset_alg1OuterSet, alg1OuterSet_antitone f x φ⟩

/-- Every iterate `x k` of a cutting spheres run belongs to `alg1OuterSet f x φ k` and globally
minimizes `quadObj z` over `alg1OuterSet f x φ k`. -/
theorem IsCuttingSpheresRun.isMinOn_alg1OuterSet {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) (k : ℕ) :
    x k ∈ alg1OuterSet f x φ k ∧ IsMinOn (quadObj z) (alg1OuterSet f x φ k) (x k) := by
  induction k with
  | zero =>
    rw [hrun.1, alg1OuterSet_zero]
    refine ⟨Set.mem_univ z, fun y _ ↦ ?_⟩
    change quadObj z z ≤ quadObj z y
    rw [quadObj_self]
    exact quadObj_nonneg z y
  | succ m ih =>
    by_cases hne : (violatedSet f (x m)).Nonempty
    · rw [alg1OuterSet_succ]
      exact hrun.2.2.1 m hne
    · have hempty : violatedSet f (x m) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hrun.2.2.2 m hempty, alg1OuterSet_succ_of_violatedSet_eq_empty hempty]
      exact ih

/-- Along any cutting spheres run, the infimum of `quadObj z` over `alg1OuterSet f x φ k` is
attained at `x k`. -/
theorem IsCuttingSpheresRun.sInf_quadObj_alg1OuterSet {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) (k : ℕ) :
    sInf (quadObj z '' alg1OuterSet f x φ k) = quadObj z (x k) := by
  obtain ⟨hx_mem, hmin⟩ := hrun.isMinOn_alg1OuterSet k
  refine le_antisymm ?_ ?_
  · exact csInf_le (bddBelow_quadObj_image z _) ⟨x k, hx_mem, rfl⟩
  · refine le_csInf ⟨quadObj z (x k), x k, hx_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy

/-- The objective values `k ↦ quadObj z (x k)` along any cutting spheres run are nondecreasing. -/
theorem IsCuttingSpheresRun.monotone_quadObj {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) :
    Monotone (fun k : ℕ ↦ quadObj z (x k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hx_succ : x (k + 1) ∈ alg1OuterSet f x φ k :=
    alg1OuterSet_antitone f x φ (Nat.le_succ k) (hrun.isMinOn_alg1OuterSet (k + 1)).1
  exact (hrun.isMinOn_alg1OuterSet k).2 hx_succ

/-- When the feasible set is nonempty, every iterate `x k` satisfies
`quadObj z (x k) ≤ optVal f z`. -/
theorem IsCuttingSpheresRun.quadObj_le_optVal {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) (hne : (feasibleSet f).Nonempty) (k : ℕ) :
    quadObj z (x k) ≤ optVal f z := by
  rw [optVal_def]
  refine le_csInf (hne.image (quadObj z)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hrun.isMinOn_alg1OuterSet k).2 (hrun.feasibleSet_subset_alg1OuterSet k hy)

/-- When the feasible set is nonempty and `optVal f z < α`, every iterate `x k` belongs to the
sublevel set `quadObjSublevel z α` (with strict inequality `quadObj z (x k) < α`). -/
theorem IsCuttingSpheresRun.mem_quadObjSublevel {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {α : ℝ} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) (hne : (feasibleSet f).Nonempty)
    (hα : optVal f z < α) (k : ℕ) :
    x k ∈ quadObjSublevel z α :=
  mem_quadObjSublevel_iff.mpr (le_of_lt (lt_of_le_of_lt (hrun.quadObj_le_optVal hne k) hα))

/-- Once an iterate `x k` has no violated constraints, all subsequent iterates remain equal to
`x k`. -/
theorem IsCuttingSpheresRun.eq_of_violatedSet_eq_empty {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) {k m : ℕ}
    (hempty : violatedSet f (x k) = ∅) (hkm : k ≤ m) :
    x m = x k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have hn : violatedSet f (x n) = ∅ := ih ▸ hempty
    rw [hrun.2.2.2 n hn, ih]

end CuttingSpheresRun

/-! ### Existence of Cutting Spheres Runs -/

section WellDefinedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under properness, weak convexity, and `HasCompactSublevelCont`, for any fixed curvatures
`a i ≥ ρ i / 2` the cutting spheres algorithm is well-defined and generates an infinite run
`(x, b, φ)` in `quadObjSublevel z α` with constant curvatures `a`. -/
theorem exists_cuttingSpheresRun {ι : Type*} {ρ a : ι → ℝ} {f : ι → E → EReal}
    {z : E} {α : ℝ}
    (hprop : ∀ i : ι, IsProperEReal (f i))
    (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hcomp : HasCompactSublevelCont f z α)
    (ha : ∀ i : ι, ρ i / 2 ≤ a i) :
    ∃ (x : ℕ → E) (b : ℕ → ι → E) (φ : ℕ → ι → E → ℝ),
      IsCuttingSpheresRun ρ f z x φ ∧ HasConstCurvature a b φ ∧
        ∀ k : ℕ, x k ∈ quadObjSublevel z α := by
  classical
  have hsub_ne : ∀ y ∈ quadObjSublevel z α, ∀ i : ι,
      (TauCeti.subdifferential (innerₗ E) (quadTilt (a i) (f i)) y).Nonempty := by
    intro y hy i
    have hconv : Convex ℝ {p : E × ℝ | quadTilt (a i) (f i) p.1 ≤ p.2} :=
      (hwc i).convex_epigraph_quadTilt (hprop i).ne_bot (ha i)
    have hbot : ∀ w : E, quadTilt (a i) (f i) w ≠ ⊥ := (hprop i).quadTilt.ne_bot
    have hint : y ∈ interior {w : E | quadTilt (a i) (f i) w ≠ ⊤} := by
      have hdom : {w : E | quadTilt (a i) (f i) w ≠ ⊤} = effDom (f i) := by
        rw [← effDom_def, effDom_quadTilt]
      rw [hdom]
      exact hcomp.sublevel_subset_interior_effDom i hy
    exact TauCeti.nonempty_subdifferential_of_mem_interior hconv hbot hint
  let chooseSubgrad : E → ι → E := fun y i ↦
    if h : (TauCeti.subdifferential (innerₗ E) (quadTilt (a i) (f i)) y).Nonempty then
      h.some
    else 0
  let stepCut : E → Set E := fun y ↦
    {w : E | ∀ i ∈ violatedSet f y,
      quadTangent (quadMinorantFun (a i) (chooseSubgrad y i) 0) (f i) y w ≤ 0}
  let nextState : E × Set E → E × Set E := fun st ↦
    let O := stepCut st.1 ∩ st.2
    if (violatedSet f st.1).Nonempty then
      if hmin : ∃ w ∈ O, IsMinOn (quadObj z) O w then
        (hmin.choose, O)
      else (st.1, O)
    else (st.1, O)
  let state : ℕ → E × Set E := fun k ↦ Nat.rec (z, Set.univ) (fun _ st ↦ nextState st) k
  let x : ℕ → E := fun k ↦ (state k).1
  let b : ℕ → ι → E := fun k i ↦ chooseSubgrad (x k) i
  let φ : ℕ → ι → E → ℝ := fun k i ↦ quadMinorantFun (a i) (b k i) 0
  have hO_eq : ∀ k : ℕ, stepCut (x k) ∩ (state k).2 = outerApproxSet f x φ k := by
    intro k
    induction k with
    | zero =>
      change stepCut (x 0) ∩ Set.univ = outerApproxSet f x φ 0
      ext w
      simp [stepCut, φ, b, mem_outerApproxSet_iff]
    | succ m ih =>
      have hst : (state (m + 1)).2 = stepCut (x m) ∩ (state m).2 := by
        change (nextState (state m)).2 = _
        dsimp only [nextState]
        split_ifs <;> rfl
      rw [hst, ih, outerApproxSet_succ]
  have hsub_of_mem : ∀ k : ℕ, x k ∈ quadObjSublevel z α →
      ∀ i : ι, φ k i ∈ abstractSubdiff (ρ i) (f i) (x k) := by
    intro k hxk i
    rw [quadMinorantFun_mem_abstractSubdiff_iff (ha i)]
    dsimp only [b, chooseSubgrad]
    rw [dite_eq_left (hsub_ne (x k) hxk i)]
    exact (hsub_ne (x k) hxk i).some_mem
  have hmin_of_le : ∀ m : ℕ, (∀ ℓ ≤ m, x ℓ ∈ quadObjSublevel z α) →
      ∃ w ∈ stepCut (x m) ∩ (state m).2, IsMinOn (quadObj z) (stepCut (x m) ∩ (state m).2) w := by
    intro m hle
    rw [hO_eq m]
    have hφ_le : ∀ ℓ ≤ m, ∀ i ∈ violatedSet f (x ℓ),
        φ ℓ i ∈ abstractSubdiff (ρ i) (f i) (x ℓ) :=
      fun ℓ hℓ i _ ↦ hsub_of_mem ℓ (hle ℓ hℓ) i
    have hclosed : IsClosed (outerApproxSet f x φ m) :=
      isClosed_outerApproxSet fun ℓ _ i _ ↦ mem_phiLsc_iff.mpr ⟨a i, b ℓ i, 0, ha i, rfl⟩
    have hne : (outerApproxSet f x φ m).Nonempty :=
      hcomp.1.mono (feasibleSet_subset_outerApproxSet hφ_le)
    exact exists_isMinOn_quadObj_of_isClosed z hclosed hne
  have hx_mem : ∀ k : ℕ, x k ∈ quadObjSublevel z α := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact hcomp.center_mem_quadObjSublevel
      | succ m =>
        have hle : ∀ ℓ ≤ m, x ℓ ∈ quadObjSublevel z α :=
          fun ℓ hℓ ↦ ih ℓ (Nat.lt_succ_of_le hℓ)
        by_cases hne : (violatedSet f (x m)).Nonempty
        · have hmin := hmin_of_le m hle
          have hx_next : x (m + 1) = hmin.choose := by
            change (nextState (state m)).1 = hmin.choose
            dsimp only [nextState]
            rw [ite_eq_left hne, dite_eq_left hmin]
          have hspec : x (m + 1) ∈ outerApproxSet f x φ m ∧
              IsMinOn (quadObj z) (outerApproxSet f x φ m) (x (m + 1)) := by
            rw [hx_next, ← hO_eq m]
            exact hmin.choose_spec
          have hφ_le : ∀ ℓ ≤ m, ∀ i ∈ violatedSet f (x ℓ),
              φ ℓ i ∈ abstractSubdiff (ρ i) (f i) (x ℓ) :=
            fun ℓ hℓ i _ ↦ hsub_of_mem ℓ (hle ℓ hℓ) i
          have hsub_feas : feasibleSet f ⊆ outerApproxSet f x φ m :=
            feasibleSet_subset_outerApproxSet hφ_le
          have hopt : quadObj z (x (m + 1)) ≤ optVal f z := by
            rw [optVal_def]
            refine le_csInf (hcomp.1.image (quadObj z)) ?_
            rintro _ ⟨y, hy, rfl⟩
            exact hspec.2 (hsub_feas hy)
          exact mem_quadObjSublevel_iff.mpr (le_of_lt (lt_of_le_of_lt hopt hcomp.2.1))
        · have hx_eq : x (m + 1) = x m := by
            change (nextState (state m)).1 = (state m).1
            dsimp only [nextState]
            rw [ite_eq_right hne]
          rw [hx_eq]
          exact hle m le_rfl
  refine ⟨x, b, φ, ⟨rfl, ?_, ?_, ?_⟩, fun _ _ ↦ rfl, hx_mem⟩
  · intro k i _
    exact hsub_of_mem k (hx_mem k) i
  · intro k hne
    have hmin := hmin_of_le k fun ℓ _ ↦ hx_mem ℓ
    have hx_next : x (k + 1) = hmin.choose := by
      change (nextState (state k)).1 = hmin.choose
      dsimp only [nextState]
      rw [ite_eq_left hne, dite_eq_left hmin]
    rw [hx_next, ← hO_eq k]
    exact hmin.choose_spec
  · intro k hempty
    have hnot : ¬ (violatedSet f (x k)).Nonempty :=
      Set.not_nonempty_iff_eq_empty.mpr hempty
    change (nextState (state k)).1 = (state k).1
    dsimp only [nextState]
    rw [ite_eq_right hnot]

end WellDefinedness

/-! ### Finite Termination Criterion and Converse Counterexample -/

section FiniteTermination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along any cutting spheres run, the violated constraint set `violatedSet f (x k)` is empty if
and only if `x k` is a global optimal solution to Problem `(P)`. -/
theorem violatedSet_eq_empty_iff_mem_solutionSet {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) (k : ℕ) :
    violatedSet f (x k) = ∅ ↔ x k ∈ solutionSet f z := by
  constructor
  · intro hempty
    have hfeas : x k ∈ feasibleSet f :=
      violatedSet_eq_empty_iff_mem_feasibleSet.mp hempty
    refine mem_solutionSet_iff.mpr ⟨hfeas, fun y hy ↦ ?_⟩
    exact (hrun.isMinOn_alg1OuterSet k).2 (hrun.feasibleSet_subset_alg1OuterSet k hy)
  · intro hsol
    exact violatedSet_eq_empty_iff_mem_feasibleSet.mpr (mem_solutionSet_iff.mp hsol).1

/-- Forward implication of Lemma  (`CopyWeakConv.tex:718-741`): if
`violatedSet f (x k) = ∅`, then `optVal f z = sInf (quadObj z '' alg1OuterSet f x φ k)` and
`quadObj z (x k) = optVal f z`. -/
theorem optVal_eq_sInf_alg1OuterSet_of_violatedSet_eq_empty {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {z : E} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    (hrun : IsCuttingSpheresRun ρ f z x φ) {k : ℕ} (hempty : violatedSet f (x k) = ∅) :
    optVal f z = sInf (quadObj z '' alg1OuterSet f x φ k) ∧ quadObj z (x k) = optVal f z := by
  have hsol : x k ∈ solutionSet f z :=
    (violatedSet_eq_empty_iff_mem_solutionSet hrun k).mp hempty
  have hval : quadObj z (x k) = optVal f z := (mem_solutionSet_iff_optVal.mp hsol).2
  exact ⟨by rw [hrun.sInf_quadObj_alg1OuterSet k, hval], hval⟩

/-- Counterexample to the converse implication of Lemma
(`CopyWeakConv.tex:718-741`): under all standing assumptions of Section 4 (`E = ℝ`, `ι = Unit`,
`z = 0`, `ρ = 2`, `a = 1`, `α = 1`, `f () x = 1 + max 0 (-x) - x ^ 2`), there exists a
constant-curvature cutting spheres run `(x, b, φ)` and an iteration `k = 1` where
`optVal f z = sInf (quadObj z '' alg1OuterSet f x φ k)` yet `violatedSet f (x k) ≠ ∅`. -/
theorem counterexample_lem_alg1_converse :
    ∃ (f : Unit → ℝ → EReal) (ρ a : Unit → ℝ) (z α : ℝ)
      (x : ℕ → ℝ) (b : ℕ → Unit → ℝ) (φ : ℕ → Unit → ℝ → ℝ) (k : ℕ),
      (∀ i, IsProperEReal (f i)) ∧
      (∀ i, LowerSemicontinuous (f i)) ∧
      (∀ i, IsWeaklyConvexEReal (ρ i) (f i)) ∧
      (∀ i, ρ i / 2 ≤ a i) ∧
      HasCompactSublevelCont f z α ∧
      IsCuttingSpheresRun ρ f z x φ ∧
      HasConstCurvature a b φ ∧
      optVal f z = sInf (quadObj z '' alg1OuterSet f x φ k) ∧
      violatedSet f (x k) ≠ ∅ := by
  let g : ℝ → ℝ := fun y ↦ 1 + max 0 (-y) - y ^ 2
  let f : Unit → ℝ → EReal := fun _ y ↦ (g y : EReal)
  let ρ : Unit → ℝ := fun _ ↦ 2
  let a : Unit → ℝ := fun _ ↦ 1
  let x : ℕ → ℝ := fun
    | 0 => 0
    | 1 => -1
    | _ + 2 => 1
  let b : ℕ → Unit → ℝ := fun
    | 0, _ => 0
    | 1, _ => -1
    | _ + 2, _ => 0
  let φ : ℕ → Unit → ℝ → ℝ := fun k i ↦ quadMinorantFun (a i) (b k i) 0
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.max continuous_neg)).sub (continuous_pow 2)
  have h1_feas : (1 : ℝ) ∈ feasibleSet f := by
    rw [mem_feasibleSet_iff]
    intro _
    change ((1 + max (0 : ℝ) (-(1 : ℝ)) - (1 : ℝ) ^ 2 : ℝ) : EReal) ≤ (0 : EReal)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    norm_num
  have hfeas_ne : (feasibleSet f).Nonempty := ⟨1, h1_feas⟩
  have hfeas_norm : ∀ y ∈ feasibleSet f, (1 / 2 : ℝ) ≤ quadObj (0 : ℝ) y := by
    intro y hy
    have hgy : g y ≤ 0 := by
      have h0 := mem_feasibleSet_iff.mp hy ()
      exact EReal.coe_le_coe_iff.mp (by simpa [f] using h0)
    have hsq : 1 ≤ y ^ 2 := by
      have hmax : (0 : ℝ) ≤ max 0 (-y) := le_max_left 0 (-y)
      dsimp only [g] at hgy
      linarith
    rw [quadObj_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    linarith
  have hoptVal : optVal f (0 : ℝ) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have hle := optVal_le_of_mem_feasibleSet (z := (0 : ℝ)) h1_feas
      rw [quadObj_apply] at hle
      simpa using hle
    · rw [optVal_def]
      refine le_csInf (hfeas_ne.image (quadObj (0 : ℝ))) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hfeas_norm y hy
  have hprop : ∀ i : Unit, IsProperEReal (f i) := fun _ ↦
    isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hlsc : ∀ i : Unit, LowerSemicontinuous (f i) := fun _ ↦
    (EReal.continuous_coe_iff.mpr hg_cont).lowerSemicontinuous
  have hwc : ∀ i : Unit, IsWeaklyConvexEReal (ρ i) (f i) := by
    intro _
    rw [isWeaklyConvexEReal_coe_iff, NonsmoothOptimization.isWeaklyConvex_iff]
    have heq : (fun y : ℝ ↦ g y + (2 / 2 : ℝ) * ‖y‖ ^ 2) = fun y : ℝ ↦ 1 + max 0 (-y) := by
      ext y
      dsimp only [g]
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [heq]
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    have h1 : (0 : ℝ) ≤ s * max 0 (-u) + t * max 0 (-v) :=
      add_nonneg (mul_nonneg hs (le_max_left _ _)) (mul_nonneg ht (le_max_left _ _))
    have h2 : -(s * u + t * v) ≤ s * max 0 (-u) + t * max 0 (-v) := by
      have hu := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (-u)) hs
      have hv := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (-v)) ht
      linarith
    have hmax : max 0 (-(s * u + t * v)) ≤ s * max 0 (-u) + t * max 0 (-v) := max_le h1 h2
    nlinarith
  have ha : ∀ i : Unit, ρ i / 2 ≤ a i := fun _ ↦ by norm_num [ρ, a]
  have hcomp : HasCompactSublevelCont f (0 : ℝ) 1 := by
    refine ⟨hfeas_ne, by rw [hoptVal]; norm_num, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    intro _
    refine ⟨fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
    have hto : (fun y : ℝ ↦ (f () y).toReal) = g := by
      ext y
      simp [f]
    rw [hto]
    exact hg_cont.continuousOn
  have htilt_eq : quadTilt 1 (f ()) = fun y : ℝ ↦ ((1 + max 0 (-y) : ℝ) : EReal) := by
    ext y
    rw [quadTilt_apply]
    change (g y : EReal) + ((1 * ‖y‖ ^ 2 : ℝ) : EReal) = ((1 + max 0 (-y) : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp only [g]
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hviol0 : () ∈ violatedSet f (x 0) := by
    rw [mem_violatedSet_iff]
    change (0 : EReal) < ((1 + max (0 : ℝ) (-(0 : ℝ)) - (0 : ℝ) ^ 2 : ℝ) : EReal)
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  have hviol1 : () ∈ violatedSet f (x 1) := by
    rw [mem_violatedSet_iff]
    change (0 : EReal) < ((1 + max (0 : ℝ) (-((-1 : ℝ))) - (-1 : ℝ) ^ 2 : ℝ) : EReal)
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  have hviol2 : ∀ m : ℕ, violatedSet f (x (m + 2)) = ∅ := by
    intro m
    exact violatedSet_eq_empty_iff_mem_feasibleSet.mpr h1_feas
  have htan0 : ∀ y : ℝ, quadTangent (φ 0 ()) (f ()) (x 0) y = 1 - y ^ 2 := by
    intro y
    rw [quadTangent_quadMinorantFun]
    simp only [x, b, a, f, g, EReal.toReal_coe, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    ring
  have htan1 : ∀ y : ℝ, quadTangent (φ 1 ()) (f ()) (x 1) y = 1 - y - y ^ 2 := by
    intro y
    rw [quadTangent_quadMinorantFun]
    simp only [x, b, a, f, g, EReal.toReal_coe, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    ring
  have hrun : IsCuttingSpheresRun ρ f (0 : ℝ) x φ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro k i hi
      cases i
      rw [quadMinorantFun_mem_abstractSubdiff_iff (ha ()), htilt_eq,
        TauCeti.mem_subdifferential_coe_iff]
      match k with
      | 0 =>
        intro y
        simp only [x, b, innerₗ_apply_apply, Real.inner_apply]
        have : (0 : ℝ) ≤ max 0 (-y) := le_max_left _ _
        norm_num
      | 1 =>
        intro y
        simp only [x, b, innerₗ_apply_apply, Real.inner_apply]
        have : -y ≤ max 0 (-y) := le_max_right _ _
        norm_num
        linarith
      | m + 2 =>
        rw [hviol2 m] at hi
        exact False.elim hi
    · intro k hne
      match k with
      | 0 =>
        refine ⟨?_, ?_⟩
        · rw [mem_outerApproxSet_iff]
          intro ℓ hℓ i _
          cases i
          have hℓ0 : ℓ = 0 := Nat.le_zero.mp hℓ
          subst hℓ0
          rw [htan0]
          norm_num [x]
        · intro y hy
          have h0 : quadTangent (φ 0 ()) (f ()) (x 0) y ≤ 0 :=
            mem_outerApproxSet_iff.mp hy 0 le_rfl () hviol0
          rw [htan0] at h0
          change quadObj (0 : ℝ) (-1 : ℝ) ≤ quadObj (0 : ℝ) y
          rw [quadObj_apply, quadObj_apply, sub_zero, sub_zero, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs]
          linarith
      | 1 =>
        refine ⟨?_, ?_⟩
        · rw [mem_outerApproxSet_iff]
          intro ℓ hℓ i _
          cases i
          interval_cases ℓ
          · rw [htan0]; norm_num [x]
          · rw [htan1]; norm_num [x]
        · intro y hy
          have h0 : quadTangent (φ 0 ()) (f ()) (x 0) y ≤ 0 :=
            mem_outerApproxSet_iff.mp hy 0 (by omega) () hviol0
          rw [htan0] at h0
          change quadObj (0 : ℝ) (1 : ℝ) ≤ quadObj (0 : ℝ) y
          rw [quadObj_apply, quadObj_apply, sub_zero, sub_zero, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs]
          linarith
      | m + 2 =>
        rw [hviol2 m] at hne
        exact False.elim (Set.not_nonempty_empty hne)
    · intro k hempty
      match k with
      | 0 =>
        rw [hempty] at hviol0
        exact False.elim hviol0
      | 1 =>
        rw [hempty] at hviol1
        exact False.elim hviol1
      | m + 2 => rfl
  refine ⟨f, ρ, a, 0, 1, x, b, φ, 1, hprop, hlsc, hwc, ha, hcomp, hrun, fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [hrun.sInf_quadObj_alg1OuterSet 1, hoptVal, quadObj_apply]
    norm_num [x]
  · intro hempty
    rw [hempty] at hviol1
    exact hviol1

end FiniteTermination

/-! ### Subdifferential Stability for Quadratically Tilted Constraints -/

section SubdifferentialConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Part 1 of Theorem  (`CopyWeakConv.tex:748-788`):
for a proper `ρ`-weakly convex function `f` and `a ≥ ρ / 2`, if `x ℓ → xBar ∈ interior (effDom f)`
and `b ℓ ∈ ∂(quadTilt a f)(x ℓ)` for all `ℓ`, then `(b ℓ)` admits a convergent subsequence and
every convergent subsequence of `(b ℓ)` converges to an element of `∂(quadTilt a f)(xBar)`. -/
theorem subdifferential_convergence_cluster {ρ a : ℝ} {f : E → EReal}
    {x b : ℕ → E} {xBar : E}
    (hprop : IsProperEReal f)
    (hwc : IsWeaklyConvexEReal ρ f)
    (ha : ρ / 2 ≤ a)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hxBar : xBar ∈ interior (effDom f))
    (hb : ∀ ℓ : ℕ, b ℓ ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) (x ℓ)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ bBar ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) xBar,
        Tendsto (b ∘ φ) atTop (𝓝 bBar)) ∧
    (∀ (φ : ℕ → ℕ) (bBar : E), StrictMono φ → Tendsto (b ∘ φ) atTop (𝓝 bBar) →
      bBar ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) xBar) := by
  have hconv : Convex ℝ {p : E × ℝ | quadTilt a f p.1 ≤ p.2} :=
    hwc.convex_epigraph_quadTilt hprop.ne_bot ha
  have hbot : ∀ w : E, quadTilt a f w ≠ ⊥ := hprop.quadTilt.ne_bot
  have hdom : {w : E | quadTilt a f w ≠ ⊤} = effDom f := by
    rw [← effDom_def, effDom_quadTilt]
  have hxBar' : xBar ∈ interior {w : E | quadTilt a f w ≠ ⊤} := by
    rwa [hdom]
  obtain ⟨r, hr, hK_sub⟩ : ∃ r > 0, Metric.closedBall xBar r ⊆
      interior {w : E | quadTilt a f w ≠ ⊤} :=
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hxBar')
  have hK_compact : IsCompact (Metric.closedBall xBar r) := isCompact_closedBall xBar r
  have hG_closed : IsClosed
      {z : E × E | z.1 ∈ Metric.closedBall xBar r ∧
        z.2 ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) z.1} :=
    (TauCeti.isCompact_setOf_mem_subdifferential hconv hbot hK_compact hK_sub).isClosed
  have hcluster : ∀ (φ : ℕ → ℕ) (bBar : E), StrictMono φ → Tendsto (b ∘ φ) atTop (𝓝 bBar) →
      bBar ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) xBar := by
    intro φ bBar hφ hbφ
    have hxφ : Tendsto (x ∘ φ) atTop (𝓝 xBar) := hx.comp hφ.tendsto_atTop
    have hpair : Tendsto (fun k : ℕ ↦ (x (φ k), b (φ k))) atTop (𝓝 (xBar, bBar)) :=
      hxφ.prodMk_nhds hbφ
    have hev : ∀ᶠ k in atTop, (x (φ k), b (φ k)) ∈
        {z : E × E | z.1 ∈ Metric.closedBall xBar r ∧
          z.2 ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) z.1} := by
      filter_upwards [hxφ.eventually (Metric.closedBall_mem_nhds xBar hr)] with k hk
      exact ⟨hk, hb (φ k)⟩
    exact (hG_closed.mem_of_tendsto hpair hev).2
  refine ⟨?_, hcluster⟩
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hconv hbot hK_compact hK_sub
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ℓ ≥ N, x ℓ ∈ Metric.closedBall xBar r :=
    eventually_atTop.mp (hx.eventually (Metric.closedBall_mem_nhds xBar hr))
  have hb_mem : ∀ k : ℕ, b (k + N) ∈ Metric.closedBall (0 : E) R := fun k ↦
    mem_closedBall_zero_iff.mpr (hR (x (k + N)) (hN (k + N) (Nat.le_add_left N k))
      (b (k + N)) (hb (k + N)))
  obtain ⟨bBar, _, ψ, hψ, hbψ⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hb_mem
  let φ : ℕ → ℕ := fun k ↦ ψ k + N
  have hφ : StrictMono φ := fun _ _ hlt ↦ Nat.add_lt_add_right (hψ hlt) N
  have hbφ : Tendsto (b ∘ φ) atTop (𝓝 bBar) := hbψ
  exact ⟨φ, hφ, bBar, hcluster φ bBar hφ hbφ, hbφ⟩

/-- Part 2 of Theorem  (`CopyWeakConv.tex:748-788`):
if additionally `(quadTilt a f ·).toReal` is differentiable at `xBar ∈ interior (effDom f)`, then
the entire sequence `(b ℓ)` converges to `gradient (fun y ↦ (quadTilt a f y).toReal) xBar`. -/
theorem subdifferential_convergence_of_differentiableAt {ρ a : ℝ} {f : E → EReal}
    {x b : ℕ → E} {xBar : E}
    (hprop : IsProperEReal f)
    (hwc : IsWeaklyConvexEReal ρ f)
    (ha : ρ / 2 ≤ a)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hxBar : xBar ∈ interior (effDom f))
    (hb : ∀ ℓ : ℕ, b ℓ ∈ TauCeti.subdifferential (innerₗ E) (quadTilt a f) (x ℓ))
    (hdiff : DifferentiableAt ℝ (fun y : E ↦ (quadTilt a f y).toReal) xBar) :
    Tendsto b atTop (𝓝 (gradient (fun y : E ↦ (quadTilt a f y).toReal) xBar)) := by
  have hconv : Convex ℝ {p : E × ℝ | quadTilt a f p.1 ≤ p.2} :=
    hwc.convex_epigraph_quadTilt hprop.ne_bot ha
  have hbot : ∀ w : E, quadTilt a f w ≠ ⊥ := hprop.quadTilt.ne_bot
  have hdom_eq : {w : E | quadTilt a f w ≠ ⊤} = effDom f := by
    rw [← effDom_def, effDom_quadTilt]
  have hxBar' : xBar ∈ interior {w : E | quadTilt a f w ≠ ⊤} := by
    rwa [hdom_eq]
  have hdom : ∀ᶠ y in 𝓝 xBar, quadTilt a f y ≠ ⊤ :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hxBar') interior_subset
  have hxBar_ne_top : quadTilt a f xBar ≠ ⊤ := interior_subset hxBar'
  have hg_mem := TauCeti.gradient_toReal_mem_subdifferential hconv hbot hxBar_ne_top hdiff
  have hgrad := TauCeti.hasGradientAt_toReal_of_mem_subdifferential hg_mem hdom hdiff
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le hdom hgrad (half_pos hε)
  filter_upwards [hx.eventually hev] with ℓ hℓ
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hℓ (b ℓ) (hb ℓ)) (half_lt_self hε)

end SubdifferentialConvergence

/-! ### Global Convergence of the Cutting Spheres Algorithm -/

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∀ k : ℕ, P (η k) := by
  choose next hge hP using h
  let η : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨η, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
  · exact Nat.lt_of_succ_le (hge (η k + 1))
  · cases k with
    | zero => exact hP 0
    | succ m => exact hP (η m + 1)

/-- Part 1 of Theorem  (`CopyWeakConv.tex:805-922`): along any
constant-curvature cutting spheres run under Assumption `\ref{a:compact}`, `(x k)` possesses a
convergent subsequence, and every sequential cluster point of `(x k)` belongs to
`solutionSet f z`. -/
theorem cuttingSpheres_convergence_cluster {ι : Type*} {ρ a : ι → ℝ} {f : ι → E → EReal}
    {z : E} {α : ℝ} {x : ℕ → E} {b : ℕ → ι → E} {φ : ℕ → ι → E → ℝ}
    (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i))
    (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hcomp : HasCompactSublevelCont f z α)
    (hrun : IsCuttingSpheresRun ρ f z x φ)
    (hcurv : HasConstCurvature a b φ)
    (ha : ∀ i : ι, ρ i / 2 ≤ a i) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ xBar ∈ solutionSet f z, Tendsto (x ∘ ψ) atTop (𝓝 xBar)) ∧
    (∀ (ψ : ℕ → ℕ) (xBar : E), StrictMono ψ → Tendsto (x ∘ ψ) atTop (𝓝 xBar) →
      xBar ∈ solutionSet f z) := by
  have hx_sub : ∀ k : ℕ, x k ∈ quadObjSublevel z α :=
    fun k ↦ hrun.mem_quadObjSublevel hcomp.1 hcomp.2.1 k
  have hK_compact : IsCompact (quadObjSublevel z α) := isCompact_sublevel_quadObj z α
  have hcluster : ∀ (ψ : ℕ → ℕ) (xBar : E), StrictMono ψ → Tendsto (x ∘ ψ) atTop (𝓝 xBar) →
      xBar ∈ solutionSet f z := by
    intro ψ xBar hψ hψx
    by_cases hterm : ∃ k₀ : ℕ, violatedSet f (x k₀) = ∅
    · obtain ⟨k₀, hk₀⟩ := hterm
      have hev_eq : ∀ᶠ ℓ in atTop, x (ψ ℓ) = x k₀ := by
        filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop k₀)] with ℓ hℓ
        exact hrun.eq_of_violatedSet_eq_empty hk₀ hℓ
      have hlim_k₀ : Tendsto (x ∘ ψ) atTop (𝓝 (x k₀)) :=
        tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)
      have hxBar_eq : xBar = x k₀ := tendsto_nhds_unique hψx hlim_k₀
      rw [hxBar_eq]
      exact (violatedSet_eq_empty_iff_mem_solutionSet hrun k₀).mp hk₀
    · have hxBar_sub : xBar ∈ quadObjSublevel z α :=
        hK_compact.isClosed.mem_of_tendsto hψx (Eventually.of_forall fun ℓ ↦ hx_sub (ψ ℓ))
      obtain ⟨U, hU_open, hU_sub, hU⟩ := hcomp.2.2
      have hfeas : xBar ∈ feasibleSet f := by
        rw [mem_feasibleSet_iff]
        intro j
        by_cases hev_sat : ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, j ∉ violatedSet f (x (ψ ℓ))
        · obtain ⟨ℓ₀, hℓ₀⟩ := hev_sat
          have hmem : ∀ᶠ ℓ in atTop, x (ψ ℓ) ∈ {y : E | f j y ≤ (0 : EReal)} := by
            filter_upwards [eventually_ge_atTop ℓ₀] with ℓ hℓ
            exact not_lt.mp (by simpa only [mem_violatedSet_iff] using hℓ₀ ℓ hℓ)
          exact ((hlsc j).isClosed_preimage (0 : EReal)).mem_of_tendsto hψx hmem
        · push Not at hev_sat
          obtain ⟨η, hη, hj_viol⟩ := exists_strictMono_of_forall_exists_ge hev_sat
          let p : ℕ → ℕ := ψ ∘ η
          have hp : StrictMono p := hψ.comp hη
          have hxp : Tendsto (x ∘ p) atTop (𝓝 xBar) := hψx.comp hη.tendsto_atTop
          have hbar_le : ∀ ℓ : ℕ, quadTangent (φ (p ℓ) j) (f j) (x (p ℓ)) xBar ≤ 0 := by
            intro ℓ
            have ⟨a', b', ha', hφ'⟩ := mem_phiLscZero_iff.mp
              (mem_abstractSubdiff_iff.mp (hrun.2.1 (p ℓ) j (hj_viol ℓ))).1
            have hφ_mem : φ (p ℓ) j ∈ PhiLsc (ρ j) :=
              mem_phiLsc_iff.mpr ⟨a', b', 0, ha', hφ'⟩
            have hcont := continuous_quadTangent_of_mem_phiLsc hφ_mem (f j) (x (p ℓ))
            have hlim := hcont.continuousAt.tendsto.comp hxp
            refine isClosed_Iic.mem_of_tendsto hlim ?_
            filter_upwards [eventually_ge_atTop (ℓ + 1)] with m hm
            have hplt : p ℓ < p m := hp (Nat.lt_of_succ_le hm)
            have hmem_alg : x (p m) ∈ alg1OuterSet f x φ (p ℓ + 1) :=
              alg1OuterSet_antitone f x φ (Nat.succ_le_of_lt hplt)
                (hrun.isMinOn_alg1OuterSet (p m)).1
            rw [alg1OuterSet_succ, mem_outerApproxSet_iff] at hmem_alg
            exact hmem_alg (p ℓ) le_rfl j (hj_viol ℓ)
          have hbp : ∀ ℓ : ℕ,
              b (p ℓ) j ∈ TauCeti.subdifferential (innerₗ E) (quadTilt (a j) (f j)) (x (p ℓ)) := by
            intro ℓ
            rw [← quadMinorantFun_mem_abstractSubdiff_iff (ha j), ← hcurv (p ℓ) j]
            exact hrun.2.1 (p ℓ) j (hj_viol ℓ)
          have hxBar_int : xBar ∈ interior (effDom (f j)) :=
            hcomp.sublevel_subset_interior_effDom j hxBar_sub
          obtain ⟨ξ, hξ, bBar, _, hbξ⟩ :=
            (subdifferential_convergence_cluster (hprop j) (hwc j) (ha j) hxp hxBar_int hbp).1
          let q : ℕ → ℕ := p ∘ ξ
          have hxq : Tendsto (x ∘ q) atTop (𝓝 xBar) := hxp.comp hξ.tendsto_atTop
          have hbq : Tendsto (fun m : ℕ ↦ b (q m) j) atTop (𝓝 bBar) := hbξ
          have hfj_cont : ContinuousAt (fun y : E ↦ (f j y).toReal) xBar :=
            (hU j).2.continuousAt (hU_open.mem_nhds (hU_sub hxBar_sub))
          have hfj_lim : Tendsto (fun m : ℕ ↦ (f j (x (q m))).toReal) atTop
              (𝓝 (f j xBar).toReal) :=
            hfj_cont.tendsto.comp hxq
          let φBar : E → ℝ := quadMinorantFun (a j) bBar 0
          have hdiff_lim : Tendsto (fun m : ℕ ↦ φ (q m) j xBar - φ (q m) j (x (q m)))
              atTop (𝓝 0) := by
            have hbound : ∀ m : ℕ, |φ (q m) j xBar - φ (q m) j (x (q m))| ≤
                |⟪b (q m) j - bBar, xBar⟫| + |φBar xBar - φBar (x (q m))| +
                |⟪bBar - b (q m) j, x (q m)⟫| := by
              intro m
              have h1 : φ (q m) j xBar - φBar xBar = ⟪b (q m) j - bBar, xBar⟫ := by
                dsimp only [φBar]
                rw [hcurv (q m) j, quadMinorantFun_apply, quadMinorantFun_apply, inner_sub_left]
                ring
              have h3 : φBar (x (q m)) - φ (q m) j (x (q m)) =
                  ⟪bBar - b (q m) j, x (q m)⟫ := by
                dsimp only [φBar]
                rw [hcurv (q m) j, quadMinorantFun_apply, quadMinorantFun_apply, inner_sub_left]
                ring
              calc |φ (q m) j xBar - φ (q m) j (x (q m))|
                  ≤ |φ (q m) j xBar - φBar xBar| + |φBar xBar - φ (q m) j (x (q m))| :=
                    abs_sub_le _ _ _
                _ ≤ |φ (q m) j xBar - φBar xBar| +
                    (|φBar xBar - φBar (x (q m))| + |φBar (x (q m)) - φ (q m) j (x (q m))|) := by
                    gcongr
                    exact abs_sub_le _ _ _
                _ = |⟪b (q m) j - bBar, xBar⟫| + |φBar xBar - φBar (x (q m))| +
                    |⟪bBar - b (q m) j, x (q m)⟫| := by
                    rw [h1, h3]
                    ring
            have ht1 : Tendsto (fun m : ℕ ↦ |⟪b (q m) j - bBar, xBar⟫|) atTop (𝓝 0) := by
              have h := ((hbq.sub (tendsto_const_nhds (x := bBar))).inner (𝕜 := ℝ)
                (tendsto_const_nhds (x := xBar))).abs
              simpa only [sub_self, inner_zero_left, abs_zero] using h
            have ht2 : Tendsto (fun m : ℕ ↦ |φBar xBar - φBar (x (q m))|) atTop (𝓝 0) := by
              have hφc : Tendsto (fun m : ℕ ↦ φBar (x (q m))) atTop (𝓝 (φBar xBar)) :=
                (continuous_quadMinorantFun (a j) bBar 0).continuousAt.tendsto.comp hxq
              have h := ((tendsto_const_nhds (x := φBar xBar)).sub hφc).abs
              simpa only [sub_self, abs_zero] using h
            have ht3 : Tendsto (fun m : ℕ ↦ |⟪bBar - b (q m) j, x (q m)⟫|) atTop (𝓝 0) := by
              have h := (((tendsto_const_nhds (x := bBar)).sub hbq).inner (𝕜 := ℝ) hxq).abs
              simpa only [Function.comp_apply, sub_self, inner_zero_left, abs_zero] using h
            have hrhs : Tendsto (fun m : ℕ ↦
                |⟪b (q m) j - bBar, xBar⟫| + |φBar xBar - φBar (x (q m))| +
                |⟪bBar - b (q m) j, x (q m)⟫|) atTop (𝓝 0) := by
              simpa only [add_zero] using (ht1.add ht2).add ht3
            refine squeeze_zero_norm (fun m ↦ ?_) hrhs
            simpa only [Real.norm_eq_abs] using hbound m
          have hsum_lim : Tendsto
              (fun m : ℕ ↦ (f j (x (q m))).toReal + (φ (q m) j xBar - φ (q m) j (x (q m))))
              atTop (𝓝 ((f j xBar).toReal + 0)) :=
            hfj_lim.add hdiff_lim
          have hsum_nonpos : ∀ m : ℕ,
              (f j (x (q m))).toReal + (φ (q m) j xBar - φ (q m) j (x (q m))) ≤ 0 := by
            intro m
            have hle := hbar_le (ξ m)
            rw [quadTangent_apply] at hle
            dsimp only [q, Function.comp_apply]
            linarith
          have htoReal_le : (f j xBar).toReal ≤ 0 := by
            have h := le_of_tendsto hsum_lim (Eventually.of_forall hsum_nonpos)
            linarith
          have hfin := (hU j).1 xBar (hU_sub hxBar_sub)
          rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          exact htoReal_le
      have hge : optVal f z ≤ quadObj z xBar := optVal_le_of_mem_feasibleSet hfeas
      have hle : quadObj z xBar ≤ optVal f z := by
        have hJ_lim : Tendsto (fun ℓ : ℕ ↦ quadObj z (x (ψ ℓ))) atTop (𝓝 (quadObj z xBar)) :=
          (continuous_quadObj z).continuousAt.tendsto.comp hψx
        exact le_of_tendsto hJ_lim
          (Eventually.of_forall fun ℓ ↦ hrun.quadObj_le_optVal hcomp.1 (ψ ℓ))
      exact mem_solutionSet_iff_optVal.mpr ⟨hfeas, le_antisymm hle hge⟩
  refine ⟨?_, hcluster⟩
  obtain ⟨xBar, _, ψ, hψ, hψx⟩ := hK_compact.tendsto_subseq hx_sub
  exact ⟨ψ, hψ, xBar, hcluster ψ xBar hψ hψx, hψx⟩

/-- Part 2 of Theorem  (`CopyWeakConv.tex:805-922`): if Problem `(P)` has
a unique global optimal solution `xStar`, then the entire sequence `(x k)` converges to `xStar`. -/
theorem cuttingSpheres_convergence_unique {ι : Type*} {ρ a : ι → ℝ} {f : ι → E → EReal}
    {z : E} {α : ℝ} {x : ℕ → E} {b : ℕ → ι → E} {φ : ℕ → ι → E → ℝ} {xStar : E}
    (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i))
    (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hcomp : HasCompactSublevelCont f z α)
    (hrun : IsCuttingSpheresRun ρ f z x φ)
    (hcurv : HasConstCurvature a b φ)
    (ha : ∀ i : ι, ρ i / 2 ≤ a i)
    (huniq : solutionSet f z = {xStar}) :
    Tendsto x atTop (𝓝 xStar) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hfar⟩ := exists_strictMono_of_forall_exists_ge hfreq
  have hxψ_sub : ∀ ℓ : ℕ, x (ψ ℓ) ∈ quadObjSublevel z α :=
    fun ℓ ↦ hrun.mem_quadObjSublevel hcomp.1 hcomp.2.1 (ψ ℓ)
  obtain ⟨xBar, _, η, hη, hlim⟩ := (isCompact_sublevel_quadObj z α).tendsto_subseq hxψ_sub
  have hsol : xBar ∈ solutionSet f z :=
    (cuttingSpheres_convergence_cluster hprop hlsc hwc hcomp hrun hcurv ha).2
      (ψ ∘ η) xBar (hψ.comp hη) hlim
  rw [huniq, Set.mem_singleton_iff] at hsol
  rw [hsol] at hlim
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hlim ε hε
  exact not_lt_of_ge (hfar (η m)) (hm m le_rfl)

/-- Part 3 of Theorem  (`CopyWeakConv.tex:805-922`): along any
constant-curvature cutting spheres run under Assumption `\ref{a:compact}`, the objective values
`quadObj z (x k)` form a nondecreasing sequence converging to `optVal f z`. -/
theorem cuttingSpheres_convergence_obj {ι : Type*} {ρ a : ι → ℝ} {f : ι → E → EReal}
    {z : E} {α : ℝ} {x : ℕ → E} {b : ℕ → ι → E} {φ : ℕ → ι → E → ℝ}
    (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i))
    (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hcomp : HasCompactSublevelCont f z α)
    (hrun : IsCuttingSpheresRun ρ f z x φ)
    (hcurv : HasConstCurvature a b φ)
    (ha : ∀ i : ι, ρ i / 2 ≤ a i) :
    Monotone (fun k : ℕ ↦ quadObj z (x k)) ∧
      Tendsto (fun k : ℕ ↦ quadObj z (x k)) atTop (𝓝 (optVal f z)) := by
  have hmono : Monotone (fun k : ℕ ↦ quadObj z (x k)) := hrun.monotone_quadObj
  refine ⟨hmono, ?_⟩
  have hbdd : BddAbove (Set.range (fun k : ℕ ↦ quadObj z (x k))) :=
    ⟨optVal f z, by rintro _ ⟨k, rfl⟩; exact hrun.quadObj_le_optVal hcomp.1 k⟩
  have hsup : Tendsto (fun k : ℕ ↦ quadObj z (x k)) atTop (𝓝 (⨆ k : ℕ, quadObj z (x k))) :=
    tendsto_atTop_ciSup hmono hbdd
  obtain ⟨ψ, hψ, xBar, hxBar_sol, hψx⟩ :=
    (cuttingSpheres_convergence_cluster hprop hlsc hwc hcomp hrun hcurv ha).1
  have hsub_sup : Tendsto (fun ℓ : ℕ ↦ quadObj z (x (ψ ℓ))) atTop
      (𝓝 (⨆ k : ℕ, quadObj z (x k))) :=
    hsup.comp hψ.tendsto_atTop
  have hsub_opt : Tendsto (fun ℓ : ℕ ↦ quadObj z (x (ψ ℓ))) atTop (𝓝 (optVal f z)) := by
    rw [← (mem_solutionSet_iff_optVal.mp hxBar_sol).2]
    exact (continuous_quadObj z).continuousAt.tendsto.comp hψx
  have heq : (⨆ k : ℕ, quadObj z (x k)) = optVal f z := tendsto_nhds_unique hsub_sup hsub_opt
  rwa [heq] at hsup

end GlobalConvergence

end Papers.arxiv_2409_14895

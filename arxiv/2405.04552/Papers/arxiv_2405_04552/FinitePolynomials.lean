module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Nonstandard arguments for
   results about infinite systems of equations in infinitely many variables", arXiv:2405.04552,
   https://arxiv.org/abs/2405.04552. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.FreeRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
import PaperLib.ModelTheory.Saturation.TopologicalMonad
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Discrete

/-!
# Finite Polynomial and Finitely-Supported Function Systems

This module formalizes Section 1 of David A. Ross, *"Nonstandard arguments for results about
infinite systems of equations in infinitely many variables"*
(`main.tex`, `arXiv:2405.04552`, lines 68–116), in Lean with
standard axioms.

It proves Abian's finite-ring polynomial compactness theorem (for both commutative polynomials in
`MvPolynomial I R` and general noncommutative finite rings via `FreeRing (R ⊕ I)` evaluation),
formalizes Abian's real counterexample $(x - n) - y_n^2 = 0$ showing why compactness or bounds are
needed over infinite rings, establishes the bounded real and complex polynomial compactness
theorems (with both uniform and coordinate-dependent bounds), and proves the general compactness
theorem for finitely-dependent, continuous functions over a compact subset of $\mathbb{R}^I$
alongside an erratum counterexample showing that separate continuity alone does not suffice.

## Main declarations

- `Papers.arxiv_2405_04552.DependsOnFinset`: predicate asserting that a function
  $f : (I \to \alpha) \to \beta$ depends only on the coordinates in a finite set $s \subseteq I$.
- `Papers.arxiv_2405_04552.SeparatelyContinuous`: predicate asserting that a function
  $f : (I \to X) \to Y$ is continuous in each coordinate $i \in I$ separately.
- `Papers.arxiv_2405_04552.abian_finiteRing_freeRing`,
  `Papers.arxiv_2405_04552.abian_finiteRing`: Abian's compactness theorem for finite
  (possibly noncommutative) rings and for commutative finite rings (`MvPolynomial`), proved via a
  saturated ultrapower.
- `Papers.arxiv_2405_04552.abianCounterexamplePoly`,
  `Papers.arxiv_2405_04552.abianCounterexample_finite_solvable`,
  `Papers.arxiv_2405_04552.abianCounterexample_no_global_solution`: Abian's infinite-ring
  counterexample $(x - (n + 1)) - y_n^2$ over $\mathbb{R}$.
- `Papers.arxiv_2405_04552.bounded_real_mvPolynomial`,
  `Papers.arxiv_2405_04552.bounded_real_mvPolynomial_coord`,
  `Papers.arxiv_2405_04552.bounded_complex_mvPolynomial`: bounded compactness theorems for real
  and complex multivariate polynomial systems via saturated ultrapowers and standard parts.
- `Papers.arxiv_2405_04552.not_common_roots_separatelyContinuous_witness`,
  `Papers.arxiv_2405_04552.common_roots_of_continuous`,
  `Papers.arxiv_2405_04552.common_roots_of_dependsOnFinset_continuous`: counterexample to the
  separately-continuous statement in `\label{thm:common}` and repaired compactness theorem under
  joint continuity on the finite dependency coordinates.
- `Papers.arxiv_2405_04552.nonvacuity_abian_finiteRing`,
  `Papers.arxiv_2405_04552.nonvacuity_bounded_real_mvPolynomial`,
  `Papers.arxiv_2405_04552.nonvacuity_common_roots_of_continuous`: intended-domain non-vacuity
  witnesses on infinite variable sets.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2405.04552`, Section 1,
  lines 68–116).
- `\label{thm:finitering}` (`main.tex:70–77`):
  `Papers.arxiv_2405_04552.abian_finiteRing_freeRing`,
  `Papers.arxiv_2405_04552.abian_finiteRing`,
  `Papers.arxiv_2405_04552.nonvacuity_abian_finiteRing`.
- Abian's counterexample (`main.tex:84–90`):
  `Papers.arxiv_2405_04552.abianCounterexamplePoly`,
  `Papers.arxiv_2405_04552.abianCounterexample_finite_solvable`,
  `Papers.arxiv_2405_04552.abianCounterexample_no_global_solution`.
- `\label{thm:bounded}` (`main.tex:93–101`) and remarks (`main.tex:106–109`):
  `Papers.arxiv_2405_04552.bounded_real_mvPolynomial`,
  `Papers.arxiv_2405_04552.bounded_real_mvPolynomial_coord`,
  `Papers.arxiv_2405_04552.bounded_complex_mvPolynomial`,
  `Papers.arxiv_2405_04552.nonvacuity_bounded_real_mvPolynomial`.
- `\label{thm:common}` (`main.tex:112–115`):
  `Papers.arxiv_2405_04552.DependsOnFinset`, `Papers.arxiv_2405_04552.SeparatelyContinuous`,
  `Papers.arxiv_2405_04552.not_common_roots_separatelyContinuous_witness`,
  `Papers.arxiv_2405_04552.common_roots_of_continuous`,
  `Papers.arxiv_2405_04552.common_roots_of_dependsOnFinset_continuous`,
  `Papers.arxiv_2405_04552.nonvacuity_common_roots_of_continuous`.

## Formalization Notes

1. In `\label{thm:common}` (`main.tex:112–115`), assuming only that each $f \in \mathfrak{F}$
   depends on finitely many variables and is continuous in each variable separately does not imply
   joint continuity on $\mathscr{K} \subseteq \mathbb{R}^I$, so a family of finitely satisfiable
   zero-sets need not have a common root in compact $\mathscr{K}$
   (`Papers.arxiv_2405_04552.not_common_roots_separatelyContinuous_witness`). Strengthening the
   continuity assumption to continuity of each $f \in \mathfrak{F}$ yields
   `Papers.arxiv_2405_04552.common_roots_of_continuous` (and
   `Papers.arxiv_2405_04552.common_roots_of_dependsOnFinset_continuous`).
-/

@[expose] public section

namespace Papers.arxiv_2405_04552

open scoped Topology

section Predicates

/-- A function $f : (I \to \alpha) \to \beta$ depends only on the variables in a finite set
$s \subseteq I$ if any two assignments agreeing on $s$ give the same output. -/
def DependsOnFinset {I : Type*} {α β : Type*} (f : (I → α) → β) (s : Finset I) : Prop :=
  ∀ x y : I → α, (∀ i ∈ s, x i = y i) → f x = f y

/-- Definitional expansion of `DependsOnFinset`. -/
lemma dependsOnFinset_def {I : Type*} {α β : Type*} (f : (I → α) → β) (s : Finset I) :
    DependsOnFinset f s = ∀ x y : I → α, (∀ i ∈ s, x i = y i) → f x = f y :=
  rfl

/-- Equivalence characterization of `DependsOnFinset`. -/
@[simp, grind =]
lemma dependsOnFinset_iff {I : Type*} {α β : Type*} {f : (I → α) → β} {s : Finset I} :
    DependsOnFinset f s ↔ ∀ x y : I → α, (∀ i ∈ s, x i = y i) → f x = f y :=
  Iff.rfl

/-- A function $f : (I \to X) \to Y$ is separately continuous (continuous in each variable) if for
every base point $x : I \to X$ and coordinate $i \in I$, the slice $t \mapsto f(x[i \mapsto t])$ is
continuous. -/
def SeparatelyContinuous {I : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : (I → X) → Y) : Prop :=
  ∀ (x : I → X) (i : I),
    Continuous fun t : X ↦ f (@Function.update I (fun _ ↦ X) (Classical.decEq I) x i t)

/-- Definitional expansion of `SeparatelyContinuous`. -/
lemma separatelyContinuous_def {I : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : (I → X) → Y) :
    SeparatelyContinuous f =
      ∀ (x : I → X) (i : I),
        Continuous fun t : X ↦ f (@Function.update I (fun _ ↦ X) (Classical.decEq I) x i t) :=
  rfl

/-- Equivalence characterization of `SeparatelyContinuous`. -/
@[simp, grind =]
lemma separatelyContinuous_iff {I : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : (I → X) → Y} :
    SeparatelyContinuous f ↔
      ∀ (x : I → X) (i : I),
        Continuous fun t : X ↦ f (@Function.update I (fun _ ↦ X) (Classical.decEq I) x i t) :=
  Iff.rfl

/-- Every continuous function on a product space $I \to X$ is separately continuous. -/
lemma separatelyContinuous_of_continuous {I : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : (I → X) → Y} (hf : Continuous f) :
    SeparatelyContinuous f := fun x i ↦ by
  let _ : DecidableEq I := Classical.decEq I
  exact hf.comp ((continuous_const (y := x)).update i continuous_id)

/-- Evaluation of a multivariate polynomial $p \in R[X_i : i \in I]$ depends only on the finite
variable support `p.vars`. -/
lemma mvPolynomial_eval_dependsOnFinset {R : Type*} [CommSemiring R] {I : Type*}
    (p : MvPolynomial I R) : DependsOnFinset (fun x : I → R ↦ MvPolynomial.eval x p) p.vars := by
  intro x y hxy
  refine MvPolynomial.eval₂_congr (RingHom.id R) x y fun {i c} hi hc ↦ ?_
  exact hxy i
    ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨c, Finsupp.mem_support_iff.mpr hc, hi⟩)

/-- Every multivariate polynomial $p \in R[X_i : i \in I]$ over a topological commutative ring is
continuous in the product topology on $I \to R$. -/
lemma mvPolynomial_continuous_eval {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {I : Type*} (p : MvPolynomial I R) :
    Continuous fun x : I → R ↦ MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfn : (fun x : I → R ↦ MvPolynomial.eval x (MvPolynomial.C a)) = fun _ ↦ a := by
      ext x
      simp
    rw [hfn]
    exact continuous_const
  | add p q ihp ihq =>
    have hfn : (fun x : I → R ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by
      ext x
      simp
    rw [hfn]
    exact ihp.add ihq
  | mul_X p i ihp =>
    have hfn : (fun x : I → R ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i := by
      ext x
      simp
    rw [hfn]
    exact ihp.mul (continuous_apply i)

end Predicates

section NoncommutativePolynomials

/-- Evaluation of a formal polynomial expression in `FreeRing (R ⊕ I)` inside a (possibly
noncommutative) ring $R$ at an assignment $x : I \to R$. Because $R$ may be noncommutative, formal
polynomials over $R$ in variables $I$ are elements of `FreeRing (R ⊕ I)` evaluated via the ring
homomorphism lifting $R$ by `id` and $I$ by $x$. -/
noncomputable def evalFreeRingPoly {R : Type*} [Ring R] {I : Type*} (p : FreeRing (R ⊕ I))
    (x : I → R) : R :=
  FreeRing.lift (Sum.elim id x) p

/-- Definitional expansion of `evalFreeRingPoly`. -/
lemma evalFreeRingPoly_def {R : Type*} [Ring R] {I : Type*} (p : FreeRing (R ⊕ I))
    (x : I → R) :
    evalFreeRingPoly p x = FreeRing.lift (Sum.elim id x) p :=
  rfl

/-- Evaluation of a ring constant embedded in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_of_inl {R : Type*} [Ring R] {I : Type*} (r : R) (x : I → R) :
    evalFreeRingPoly (FreeRing.of (Sum.inl r)) x = r := by
  simp [evalFreeRingPoly]

/-- Evaluation of a formal variable embedded in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_of_inr {R : Type*} [Ring R] {I : Type*} (i : I) (x : I → R) :
    evalFreeRingPoly (FreeRing.of (Sum.inr i)) x = x i := by
  simp [evalFreeRingPoly]

/-- Evaluation of `0` in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_zero {R : Type*} [Ring R] {I : Type*} (x : I → R) :
    evalFreeRingPoly (0 : FreeRing (R ⊕ I)) x = 0 := by
  simp [evalFreeRingPoly]

/-- Evaluation of `1` in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_one {R : Type*} [Ring R] {I : Type*} (x : I → R) :
    evalFreeRingPoly (1 : FreeRing (R ⊕ I)) x = 1 := by
  simp [evalFreeRingPoly]

/-- Evaluation of `-p` in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_neg {R : Type*} [Ring R] {I : Type*} (p : FreeRing (R ⊕ I)) (x : I → R) :
    evalFreeRingPoly (-p) x = -evalFreeRingPoly p x := by
  simp [evalFreeRingPoly]

/-- Evaluation of `p + q` in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_add {R : Type*} [Ring R] {I : Type*} (p q : FreeRing (R ⊕ I)) (x : I → R) :
    evalFreeRingPoly (p + q) x = evalFreeRingPoly p x + evalFreeRingPoly q x := by
  simp [evalFreeRingPoly]

/-- Evaluation of `p - q` in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_sub {R : Type*} [Ring R] {I : Type*} (p q : FreeRing (R ⊕ I)) (x : I → R) :
    evalFreeRingPoly (p - q) x = evalFreeRingPoly p x - evalFreeRingPoly q x := by
  simp [evalFreeRingPoly]

/-- Evaluation of `p * q` in `FreeRing (R ⊕ I)`. -/
@[simp, grind =]
lemma evalFreeRingPoly_mul {R : Type*} [Ring R] {I : Type*} (p q : FreeRing (R ⊕ I)) (x : I → R) :
    evalFreeRingPoly (p * q) x = evalFreeRingPoly p x * evalFreeRingPoly q x := by
  simp [evalFreeRingPoly]

/-- Evaluation of `evalFreeRingPoly` depends only on the finite set of $I$-variables occurring in
the formal polynomial $p \in \mathrm{FreeRing}(R \oplus I)$. -/
lemma exists_finset_dependsOnFinset_evalFreeRingPoly {R : Type*} [Ring R] {I : Type*}
    (p : FreeRing (R ⊕ I)) :
    ∃ s : Finset I, DependsOnFinset (evalFreeRingPoly p) s := by
  induction p using FreeRing.induction_on with
  | neg_one =>
    exact ⟨∅, fun x y _ ↦ by simp⟩
  | of b =>
    cases b with
    | inl r =>
      exact ⟨∅, fun x y _ ↦ by simp⟩
    | inr i =>
      exact ⟨{i}, fun x y hxy ↦ by
        simpa using hxy i (Finset.mem_singleton_self i)⟩
  | add p q ihp ihq =>
    classical
    obtain ⟨sp, hsp⟩ := ihp
    obtain ⟨sq, hsq⟩ := ihq
    refine ⟨sp ∪ sq, fun x y hxy ↦ ?_⟩
    have hp : evalFreeRingPoly p x = evalFreeRingPoly p y :=
      hsp x y fun i hi ↦ hxy i (Finset.mem_union_left sq hi)
    have hq : evalFreeRingPoly q x = evalFreeRingPoly q y :=
      hsq x y fun i hi ↦ hxy i (Finset.mem_union_right sp hi)
    simp only [evalFreeRingPoly_add, hp, hq]
  | mul p q ihp ihq =>
    classical
    obtain ⟨sp, hsp⟩ := ihp
    obtain ⟨sq, hsq⟩ := ihq
    refine ⟨sp ∪ sq, fun x y hxy ↦ ?_⟩
    have hp : evalFreeRingPoly p x = evalFreeRingPoly p y :=
      hsp x y fun i hi ↦ hxy i (Finset.mem_union_left sq hi)
    have hq : evalFreeRingPoly q x = evalFreeRingPoly q y :=
      hsq x y fun i hi ↦ hxy i (Finset.mem_union_right sp hi)
    simp only [evalFreeRingPoly_mul, hp, hq]

end NoncommutativePolynomials

section FiniteRing

/-- **Abian's Finite-Ring Polynomial Compactness Theorem (noncommutative general rings)**:
if $R$ is a finite ring (not necessarily commutative) and $\mathfrak{F}$ is a set of formal
polynomials over variables $\{x_i\}_{i \in I}$ such that every finite subset of $\mathfrak{F}$ has
a common root in $R^I$, then $\mathfrak{F}$ has a simultaneous common root in $R^I$.

Proved via a saturated ultrapower of $R^I$: since $R$ is finite (hence compact Hausdorff in the
discrete topology), every hyper-element lies in the discrete monad of a unique standard element. -/
theorem abian_finiteRing_freeRing {R : Type*} [Ring R] [Finite R] {I : Type*}
    (F : Set (FreeRing (R ⊕ I)))
    (hfin : ∀ s : Finset (FreeRing (R ⊕ I)), (s : Set (FreeRing (R ⊕ I))) ⊆ F →
      ∃ x : I → R, ∀ p ∈ s, evalFreeRingPoly p x = 0) :
    ∃ x : I → R, ∀ p ∈ F, evalFreeRingPoly p x = 0 := by
  classical
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : CompactSpace R := Finite.compactSpace
  obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower (I → R)
  let A : F → Set (I → R) := fun p ↦ {x : I → R | evalFreeRingPoly p.1 x = 0}
  have hFIP : ∀ s : Finset F, (⋂ p ∈ s, A p).Nonempty := by
    intro s
    let s' : Finset (FreeRing (R ⊕ I)) := s.image Subtype.val
    have hs' : (s' : Set (FreeRing (R ⊕ I))) ⊆ F := by
      rintro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact q.2
    obtain ⟨x, hx⟩ := hfin s' hs'
    refine ⟨x, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    exact hx p.1 (Finset.mem_image_of_mem Subtype.val hp)
  obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
  obtain ⟨X, hXeq, _⟩ := (Ultrafilter.mem_starSet_iff_exists_rep U).mp
    (show gx ∈ U.starSet Set.univ by simp)
  have hX_root : ∀ p ∈ F, ∀ᶠ j in U, evalFreeRingPoly p (X j) = 0 := by
    intro p hp
    have hmem : (X : Filter.Germ (U : Filter J) (I → R)) ∈ U.starSet (A ⟨p, hp⟩) :=
      hXeq ▸ Set.mem_iInter.mp hgx ⟨p, hp⟩
    exact (Ultrafilter.coe_mem_starSet U X).mp hmem
  let y : I → R := fun i ↦ U.st (Filter.Germ.ofFun (fun j : J ↦ X j i))
  have hy_ev : ∀ i : I, ∀ᶠ j in U, X j i = y i := by
    intro i
    have hns : Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j i) ∈ U.nearstandard R := by
      obtain ⟨r, _, hr⟩ := isCompact_univ.forall_mem_starSet_exists_mem_monadSet U
        (Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j i)) (by simp)
      exact Ultrafilter.mem_nearstandard_of_mem_monadSet U hr
    have htend : Filter.Tendsto (fun j : J ↦ X j i) U (nhds (y i)) :=
      (U.coe_mem_monadSet_iff_tendsto_nhds (fun j : J ↦ X j i)).mp (U.st_mem_monadSet hns)
    simpa [nhds_discrete, Filter.tendsto_pure_left] using htend
  refine ⟨y, fun p hp ↦ ?_⟩
  obtain ⟨sp, hsp⟩ := exists_finset_dependsOnFinset_evalFreeRingPoly p
  have hall : ∀ᶠ j in U, ∀ i ∈ sp, X j i = y i :=
    (Filter.eventually_all_finset sp).mpr fun i _ ↦ hy_ev i
  obtain ⟨j, hj_agree, hj_root⟩ := (hall.and (hX_root p hp)).exists
  rw [← hsp (X j) y hj_agree, hj_root]

/-- **Abian's Finite-Ring Polynomial Compactness Theorem (commutative multivariate polynomials)**:
if $R$ is a finite commutative ring and $\mathfrak{F} \subseteq R[X_i : i \in I]$ is a set of
polynomials such that every finite subset of $\mathfrak{F}$ has a common root in $R^I$, then
$\mathfrak{F}$ has a simultaneous common root in $R^I$. -/
theorem abian_finiteRing {R : Type*} [CommRing R] [Finite R] {I : Type*}
    (F : Set (MvPolynomial I R))
    (hfin : ∀ s : Finset (MvPolynomial I R), (s : Set (MvPolynomial I R)) ⊆ F →
      ∃ x : I → R, ∀ p ∈ s, MvPolynomial.eval x p = 0) :
    ∃ x : I → R, ∀ p ∈ F, MvPolynomial.eval x p = 0 := by
  classical
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : CompactSpace R := Finite.compactSpace
  obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower (I → R)
  let A : F → Set (I → R) := fun p ↦ {x : I → R | MvPolynomial.eval x p.1 = 0}
  have hFIP : ∀ s : Finset F, (⋂ p ∈ s, A p).Nonempty := by
    intro s
    let s' : Finset (MvPolynomial I R) := s.image Subtype.val
    have hs' : (s' : Set (MvPolynomial I R)) ⊆ F := by
      rintro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact q.2
    obtain ⟨x, hx⟩ := hfin s' hs'
    refine ⟨x, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    exact hx p.1 (Finset.mem_image_of_mem Subtype.val hp)
  obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
  obtain ⟨X, hXeq, _⟩ := (Ultrafilter.mem_starSet_iff_exists_rep U).mp
    (show gx ∈ U.starSet Set.univ by simp)
  have hX_root : ∀ p ∈ F, ∀ᶠ j in U, MvPolynomial.eval (X j) p = 0 := by
    intro p hp
    have hmem : (X : Filter.Germ (U : Filter J) (I → R)) ∈ U.starSet (A ⟨p, hp⟩) :=
      hXeq ▸ Set.mem_iInter.mp hgx ⟨p, hp⟩
    exact (Ultrafilter.coe_mem_starSet U X).mp hmem
  let y : I → R := fun i ↦ U.st (Filter.Germ.ofFun (fun j : J ↦ X j i))
  have hy_ev : ∀ i : I, ∀ᶠ j in U, X j i = y i := by
    intro i
    have hns : Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j i) ∈ U.nearstandard R := by
      obtain ⟨r, _, hr⟩ := isCompact_univ.forall_mem_starSet_exists_mem_monadSet U
        (Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j i)) (by simp)
      exact Ultrafilter.mem_nearstandard_of_mem_monadSet U hr
    have htend : Filter.Tendsto (fun j : J ↦ X j i) U (nhds (y i)) :=
      (U.coe_mem_monadSet_iff_tendsto_nhds (fun j : J ↦ X j i)).mp (U.st_mem_monadSet hns)
    simpa [nhds_discrete, Filter.tendsto_pure_left] using htend
  refine ⟨y, fun p hp ↦ ?_⟩
  have hall : ∀ᶠ j in U, ∀ i ∈ p.vars, X j i = y i :=
    (Filter.eventually_all_finset p.vars).mpr fun i _ ↦ hy_ev i
  obtain ⟨j, hj_agree, hj_root⟩ := (hall.and (hX_root p hp)).exists
  have heq : MvPolynomial.eval (X j) p = MvPolynomial.eval y p :=
    mvPolynomial_eval_dependsOnFinset p (X j) y hj_agree
  rw [← heq, hj_root]

end FiniteRing

section AbianCounterexample

/-- The $n$-th polynomial $(x - (n + 1)) - y_n^2 \in \mathbb{R}[x, y_0, y_1, \dots]$ in Abian's
infinite-ring counterexample, indexed with `Option ℕ` (`none` for $x$, `some n` for $y_n$). -/
noncomputable def abianCounterexamplePoly (n : ℕ) : MvPolynomial (Option ℕ) ℝ :=
  (MvPolynomial.X none - MvPolynomial.C ((n + 1 : ℕ) : ℝ)) - MvPolynomial.X (some n) ^ 2

/-- Definitional expansion of `abianCounterexamplePoly`. -/
lemma abianCounterexamplePoly_def (n : ℕ) :
    abianCounterexamplePoly n =
      (MvPolynomial.X none - MvPolynomial.C ((n + 1 : ℕ) : ℝ)) - MvPolynomial.X (some n) ^ 2 :=
  rfl

/-- Evaluation of `abianCounterexamplePoly` at a variable assignment
$v : \mathrm{Option}\,\mathbb{N} \to \mathbb{R}$. -/
@[simp, grind =]
lemma eval_abianCounterexamplePoly (n : ℕ) (v : Option ℕ → ℝ) :
    MvPolynomial.eval v (abianCounterexamplePoly n) =
      (v none - ((n + 1 : ℕ) : ℝ)) - v (some n) ^ 2 := by
  simp [abianCounterexamplePoly]

/-- Every finite subset of Abian's family `abianCounterexamplePoly` has a common root in
$\mathbb{R}^{\mathrm{Option}\,\mathbb{N}}$. -/
theorem abianCounterexample_finite_solvable (s : Finset ℕ) :
    ∃ v : Option ℕ → ℝ, ∀ n ∈ s, MvPolynomial.eval v (abianCounterexamplePoly n) = 0 := by
  let M : ℕ := s.sup id + 1
  let v : Option ℕ → ℝ := fun
    | none => (M : ℝ)
    | some n => if n ≤ M then Real.sqrt ((M : ℝ) - ((n + 1 : ℕ) : ℝ)) else 0
  refine ⟨v, fun n hn ↦ ?_⟩
  have hn_le : n + 1 ≤ M := Nat.succ_le_succ (Finset.le_sup (f := id) hn)
  have hnM : n ≤ M := Nat.le_of_succ_le hn_le
  have hnonneg : 0 ≤ (M : ℝ) - ((n + 1 : ℕ) : ℝ) := by
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn_le
    linarith
  rw [eval_abianCounterexamplePoly]
  simp only [v, ite_eq_left hnM, Real.sq_sqrt hnonneg, sub_self]

/-- The full infinite family `abianCounterexamplePoly` has no common root in
$\mathbb{R}^{\mathrm{Option}\,\mathbb{N}}$. -/
theorem abianCounterexample_no_global_solution :
    ¬ ∃ v : Option ℕ → ℝ, ∀ n : ℕ, MvPolynomial.eval v (abianCounterexamplePoly n) = 0 := by
  rintro ⟨v, hv⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (v none)
  have hroot := hv N
  rw [eval_abianCounterexamplePoly] at hroot
  have hsq : 0 ≤ v (some N) ^ 2 := sq_nonneg _
  have hlt : v none < ((N + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
  linarith

end AbianCounterexample

section BoundedPolynomials

/-- **Bounded Real Polynomial Compactness Theorem (per-variable bounds)**: if
$\mathfrak{F} \subseteq \mathbb{R}[X_i : i \in I]$ is a set of real polynomials and every finite
subset of $\mathfrak{F}$ has a common root in $\prod_{i \in I} [-M_i, M_i]$, then $\mathfrak{F}$
has a simultaneous common root in $\prod_{i \in I} [-M_i, M_i]$. -/
theorem bounded_real_mvPolynomial_coord {I : Type*} (M : I → ℝ)
    (F : Set (MvPolynomial I ℝ))
    (hfin : ∀ s : Finset (MvPolynomial I ℝ), (s : Set (MvPolynomial I ℝ)) ⊆ F →
      ∃ x : I → ℝ, (∀ i : I, x i ∈ Set.Icc (-M i) (M i)) ∧
        ∀ p ∈ s, MvPolynomial.eval x p = 0) :
    ∃ x : I → ℝ, (∀ i : I, x i ∈ Set.Icc (-M i) (M i)) ∧
      ∀ p ∈ F, MvPolynomial.eval x p = 0 := by
  classical
  obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower (I → ℝ)
  let A : Option F → Set (I → ℝ) := fun
    | none => {x : I → ℝ | ∀ i : I, x i ∈ Set.Icc (-M i) (M i)}
    | some p => {x : I → ℝ | (∀ i : I, x i ∈ Set.Icc (-M i) (M i)) ∧
        MvPolynomial.eval x p.1 = 0}
  have hFIP : ∀ s : Finset (Option F), (⋂ o ∈ s, A o).Nonempty := by
    intro s
    let s' : Finset (MvPolynomial I ℝ) :=
      (s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)).image Subtype.val
    have hs' : (s' : Set (MvPolynomial I ℝ)) ⊆ F := by
      rintro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact q.2
    obtain ⟨x, hx_mem, hx_root⟩ := hfin s' hs'
    refine ⟨x, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
    cases o with
    | none => exact hx_mem
    | some p =>
      refine ⟨hx_mem, hx_root p.1 (Finset.mem_image_of_mem Subtype.val
        (Finset.mem_preimage.mpr ho))⟩
  obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
  obtain ⟨X, hXeq, hX_mem⟩ := (Ultrafilter.mem_starSet_iff_exists_rep U).mp
    (Set.mem_iInter.mp hgx none)
  have hX_root : ∀ p ∈ F, ∀ᶠ j in U, MvPolynomial.eval (X j) p = 0 := by
    intro p hp
    have hmem : (X : Filter.Germ (U : Filter J) (I → ℝ)) ∈ U.starSet (A (some ⟨p, hp⟩)) :=
      hXeq ▸ Set.mem_iInter.mp hgx (some ⟨p, hp⟩)
    exact ((Ultrafilter.coe_mem_starSet U X).mp hmem).mono fun _ hj ↦ hj.2
  let y : I → ℝ := fun i ↦ U.st (Filter.Germ.ofFun (fun j : J ↦ X j i))
  have hy_tend : ∀ i : I, Filter.Tendsto (fun j : J ↦ X j i) U (nhds (y i)) := by
    intro i
    have hstar : Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j i) ∈
        U.starSet (Set.Icc (-M i) (M i)) :=
      (Ultrafilter.coe_mem_starSet U _).mpr (hX_mem.mono fun _ hj ↦ hj i)
    obtain ⟨r, _, hr⟩ :=
      (isCompact_Icc (a := -M i) (b := M i)).forall_mem_starSet_exists_mem_monadSet U _ hstar
    have hns := Ultrafilter.mem_nearstandard_of_mem_monadSet U hr
    exact (U.coe_mem_monadSet_iff_tendsto_nhds _).mp (U.st_mem_monadSet hns)
  have hy_mem : ∀ i : I, y i ∈ Set.Icc (-M i) (M i) := fun i ↦
    isClosed_Icc.mem_of_tendsto (hy_tend i) (hX_mem.mono fun _ hj ↦ hj i)
  refine ⟨y, hy_mem, fun p hp ↦ ?_⟩
  have hcont : Continuous fun x : I → ℝ ↦ MvPolynomial.eval x p :=
    mvPolynomial_continuous_eval p
  have htend_pi : Filter.Tendsto X U (nhds y) := tendsto_pi_nhds.mpr hy_tend
  have htend_eval : Filter.Tendsto (fun j : J ↦ MvPolynomial.eval (X j) p) U
      (nhds (MvPolynomial.eval y p)) :=
    (hcont.continuousAt.tendsto).comp htend_pi
  exact tendsto_nhds_unique htend_eval
    (tendsto_const_nhds.congr' ((hX_root p hp).mono fun _ h ↦ h.symm))

/-- **Bounded Real Polynomial Compactness Theorem (uniform bound)**: if $\mathfrak{F} \subseteq
\mathbb{R}[X_i : i \in I]$ is a set of real polynomials and every finite subset of $\mathfrak{F}$
has a common root in $[-M, M]^I$, then $\mathfrak{F}$ has a simultaneous common root in
$[-M, M]^I$. -/
theorem bounded_real_mvPolynomial {I : Type*} (M : ℝ)
    (F : Set (MvPolynomial I ℝ))
    (hfin : ∀ s : Finset (MvPolynomial I ℝ), (s : Set (MvPolynomial I ℝ)) ⊆ F →
      ∃ x : I → ℝ, (∀ i : I, x i ∈ Set.Icc (-M) M) ∧
        ∀ p ∈ s, MvPolynomial.eval x p = 0) :
    ∃ x : I → ℝ, (∀ i : I, x i ∈ Set.Icc (-M) M) ∧
      ∀ p ∈ F, MvPolynomial.eval x p = 0 :=
  bounded_real_mvPolynomial_coord (fun _ ↦ M) F hfin

/-- **Bounded Complex Polynomial Compactness Theorem (per-variable bounds)**: if
$\mathfrak{F} \subseteq \mathbb{C}[X_i : i \in I]$ is a set of complex polynomials and every
finite subset of $\mathfrak{F}$ has a common root in $\prod_{i \in I} \overline{B}(0, M_i)$,
then $\mathfrak{F}$ has a simultaneous common root in $\prod_{i \in I} \overline{B}(0, M_i)$. -/
theorem bounded_complex_mvPolynomial {I : Type*} (M : I → ℝ)
    (F : Set (MvPolynomial I ℂ))
    (hfin : ∀ s : Finset (MvPolynomial I ℂ), (s : Set (MvPolynomial I ℂ)) ⊆ F →
      ∃ x : I → ℂ, (∀ i : I, ‖x i‖ ≤ M i) ∧
        ∀ p ∈ s, MvPolynomial.eval x p = 0) :
    ∃ x : I → ℂ, (∀ i : I, ‖x i‖ ≤ M i) ∧
      ∀ p ∈ F, MvPolynomial.eval x p = 0 := by
  classical
  obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower (I → ℂ)
  let A : Option F → Set (I → ℂ) := fun
    | none => {x : I → ℂ | ∀ i : I, ‖x i‖ ≤ M i}
    | some p => {x : I → ℂ | (∀ i : I, ‖x i‖ ≤ M i) ∧ MvPolynomial.eval x p.1 = 0}
  have hFIP : ∀ s : Finset (Option F), (⋂ o ∈ s, A o).Nonempty := by
    intro s
    let s' : Finset (MvPolynomial I ℂ) :=
      (s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)).image Subtype.val
    have hs' : (s' : Set (MvPolynomial I ℂ)) ⊆ F := by
      rintro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact q.2
    obtain ⟨x, hx_mem, hx_root⟩ := hfin s' hs'
    refine ⟨x, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
    cases o with
    | none => exact hx_mem
    | some p =>
      refine ⟨hx_mem, hx_root p.1 (Finset.mem_image_of_mem Subtype.val
        (Finset.mem_preimage.mpr ho))⟩
  obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
  obtain ⟨X, hXeq, hX_mem⟩ := (Ultrafilter.mem_starSet_iff_exists_rep U).mp
    (Set.mem_iInter.mp hgx none)
  have hX_root : ∀ p ∈ F, ∀ᶠ j in U, MvPolynomial.eval (X j) p = 0 := by
    intro p hp
    have hmem : (X : Filter.Germ (U : Filter J) (I → ℂ)) ∈ U.starSet (A (some ⟨p, hp⟩)) :=
      hXeq ▸ Set.mem_iInter.mp hgx (some ⟨p, hp⟩)
    exact ((Ultrafilter.coe_mem_starSet U X).mp hmem).mono fun _ hj ↦ hj.2
  let y : I → ℂ := fun i ↦ U.st (Filter.Germ.ofFun (fun j : J ↦ X j i))
  have hy_tend : ∀ i : I, Filter.Tendsto (fun j : J ↦ X j i) U (nhds (y i)) := by
    intro i
    have hstar : Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j i) ∈
        U.starSet (Metric.closedBall (0 : ℂ) (M i)) :=
      (Ultrafilter.coe_mem_starSet U _).mpr (hX_mem.mono fun _ hj ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hj i)
    obtain ⟨r, _, hr⟩ :=
      (isCompact_closedBall (0 : ℂ) (M i)).forall_mem_starSet_exists_mem_monadSet U _ hstar
    have hns := Ultrafilter.mem_nearstandard_of_mem_monadSet U hr
    exact (U.coe_mem_monadSet_iff_tendsto_nhds _).mp (U.st_mem_monadSet hns)
  have hy_mem : ∀ i : I, ‖y i‖ ≤ M i := fun i ↦ by
    have hclosed : IsClosed (Metric.closedBall (0 : ℂ) (M i)) := Metric.isClosed_closedBall
    have hmem := hclosed.mem_of_tendsto (hy_tend i) (hX_mem.mono fun _ hj ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hj i)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  refine ⟨y, hy_mem, fun p hp ↦ ?_⟩
  have hcont : Continuous fun x : I → ℂ ↦ MvPolynomial.eval x p :=
    mvPolynomial_continuous_eval p
  have htend_pi : Filter.Tendsto X U (nhds y) := tendsto_pi_nhds.mpr hy_tend
  have htend_eval : Filter.Tendsto (fun j : J ↦ MvPolynomial.eval (X j) p) U
      (nhds (MvPolynomial.eval y p)) :=
    (hcont.continuousAt.tendsto).comp htend_pi
  exact tendsto_nhds_unique htend_eval
    (tendsto_const_nhds.congr' ((hX_root p hp).mono fun _ h ↦ h.symm))

end BoundedPolynomials

section GeneralCompactRoots

private noncomputable def sepWitnessAux (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else x * y / (x ^ 2 + y ^ 2)

private lemma continuous_sepWitnessAux_left (y : ℝ) :
    Continuous fun x : ℝ ↦ sepWitnessAux x y := by
  by_cases hy : y = 0
  · subst hy
    have hzero : (fun x : ℝ ↦ sepWitnessAux x 0) = fun _ ↦ 0 := by
      ext x
      simp [sepWitnessAux]
    rw [hzero]
    exact continuous_const
  · have hfn : (fun x : ℝ ↦ sepWitnessAux x y) = fun x : ℝ ↦ x * y / (x ^ 2 + y ^ 2) := by
      ext x
      dsimp only [sepWitnessAux]
      rw [ite_eq_right fun h ↦ hy h.2]
    rw [hfn]
    refine (continuous_id.mul continuous_const).div (by fun_prop) fun x ↦ ?_
    positivity

private lemma continuous_sepWitnessAux_right (x : ℝ) :
    Continuous fun y : ℝ ↦ sepWitnessAux x y := by
  by_cases hx : x = 0
  · subst hx
    have hzero : (fun y : ℝ ↦ sepWitnessAux 0 y) = fun _ ↦ 0 := by
      ext y
      simp [sepWitnessAux]
    rw [hzero]
    exact continuous_const
  · have hfn : (fun y : ℝ ↦ sepWitnessAux x y) = fun y : ℝ ↦ x * y / (x ^ 2 + y ^ 2) := by
      ext y
      dsimp only [sepWitnessAux]
      rw [ite_eq_right fun h ↦ hx h.1]
    rw [hfn]
    refine (continuous_const.mul continuous_id).div (by fun_prop) fun y ↦ ?_
    positivity

/-- Counterexample to the separately-continuous compact common-root statement: there exists a
nonempty compact subset $K \subseteq \mathbb{R}^{\mathbb{N}}$ and an infinite family $\mathfrak{F}$
of functions on $\mathbb{R}^{\mathbb{N}}$ such that every $f \in \mathfrak{F}$ depends on finitely
many coordinates (`DependsOnFinset`) and is separately continuous (`SeparatelyContinuous f`), and
every finite subset of $\mathfrak{F}$ has a common root in $K$, yet $\mathfrak{F}$ has no common
root in $K$.

Explicitly, $K = [-1, 1]^{\mathbb{N}}$ and $\mathfrak{F} = \{f_n : n \in \mathbb{N}\}$ where
$f_n(x) = |2\,\mathrm{sepWitnessAux}(x_0, x_1) - 1| + \max(|x_0| - \frac{1}{n+1}, 0) +
\max(|x_1| - \frac{1}{n+1}, 0)$. Any finite subset of $\mathfrak{F}$ has the common root
$x_0 = x_1 = (N + 1)^{-1}$, $x_k = 0$ ($k \ge 2$) in $K$, whereas any common root of the full
family must satisfy $x_0 = x_1 = 0$, at which $f_0(x) = 1 \ne 0$. -/
theorem not_common_roots_separatelyContinuous_witness :
    ∃ (I : Type) (_ : Infinite I) (K : Set (I → ℝ)) (_ : IsCompact K)
      (F : Set ((I → ℝ) → ℝ)),
      (∀ f ∈ F, (∃ s : Finset I, DependsOnFinset f s) ∧ SeparatelyContinuous f) ∧
      (∀ s : Finset ((I → ℝ) → ℝ), (s : Set ((I → ℝ) → ℝ)) ⊆ F →
        ∃ x ∈ K, ∀ f ∈ s, f x = 0) ∧
      ¬ ∃ x ∈ K, ∀ f ∈ F, f x = 0 := by
  let K : Set (ℕ → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let f : ℕ → (ℕ → ℝ) → ℝ := fun n x ↦
    |2 * sepWitnessAux (x 0) (x 1) - 1| +
      max (|x 0| - 1 / ((n + 1 : ℕ) : ℝ)) 0 +
      max (|x 1| - 1 / ((n + 1 : ℕ) : ℝ)) 0
  let F : Set ((ℕ → ℝ) → ℝ) := Set.range f
  refine ⟨ℕ, inferInstance, K, hK, F, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨⟨{0, 1}, fun x y hxy ↦ ?_⟩, fun x i ↦ ?_⟩
    · have h0 : x 0 = y 0 := hxy 0 (by simp)
      have h1 : x 1 = y 1 := hxy 1 (by simp)
      simp [f, h0, h1]
    · have hupd : ∀ j t, @Function.update ℕ (fun _ ↦ ℝ) (Classical.decEq ℕ) x j t =
          Function.update x j t := fun j t ↦ by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [Function.update]
        · simp [Function.update, hkj]
      simp_rw [hupd]
      rcases eq_or_ne i 0 with rfl | hi0
      · have hfn : (fun t : ℝ ↦ f n (Function.update x 0 t)) =
            fun t : ℝ ↦ |2 * sepWitnessAux t (x 1) - 1| +
              max (|t| - 1 / ((n + 1 : ℕ) : ℝ)) 0 +
              max (|x 1| - 1 / ((n + 1 : ℕ) : ℝ)) 0 := by
          ext t
          simp [f]
        rw [hfn]
        have h1 : Continuous fun t : ℝ ↦ |2 * sepWitnessAux t (x 1) - 1| :=
          ((continuous_const.mul (continuous_sepWitnessAux_left (x 1))).sub continuous_const).abs
        have h2 : Continuous fun t : ℝ ↦ max (|t| - 1 / ((n + 1 : ℕ) : ℝ)) 0 :=
          ((continuous_abs.sub continuous_const).max continuous_const)
        exact (h1.add h2).add continuous_const
      · rcases eq_or_ne i 1 with rfl | hi1
        · have hfn : (fun t : ℝ ↦ f n (Function.update x 1 t)) =
              fun t : ℝ ↦ |2 * sepWitnessAux (x 0) t - 1| +
                max (|x 0| - 1 / ((n + 1 : ℕ) : ℝ)) 0 +
                max (|t| - 1 / ((n + 1 : ℕ) : ℝ)) 0 := by
            ext t
            simp [f]
          rw [hfn]
          have h1 : Continuous fun t : ℝ ↦ |2 * sepWitnessAux (x 0) t - 1| :=
            ((continuous_const.mul (continuous_sepWitnessAux_right (x 0))).sub continuous_const).abs
          have h3 : Continuous fun t : ℝ ↦ max (|t| - 1 / ((n + 1 : ℕ) : ℝ)) 0 :=
            ((continuous_abs.sub continuous_const).max continuous_const)
          exact (h1.add continuous_const).add h3
        · have hfn : (fun t : ℝ ↦ f n (Function.update x i t)) = fun _ : ℝ ↦ f n x := by
            ext t
            simp [f, Function.update_of_ne hi0.symm, Function.update_of_ne hi1.symm]
          rw [hfn]
          exact continuous_const
  · intro s hs
    have hpre : ∀ g ∈ s, ∃ n : ℕ, f n = g := fun g hg ↦ hs hg
    choose idx hidx using fun g : s ↦ hpre g.1 g.2
    let N : ℕ := s.attach.sup idx
    let c : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
    let x : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = 1 then c else 0
    have hc_pos : 0 < c := by positivity
    have hc_le_one : c ≤ 1 := by
      dsimp only [c]
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast Nat.succ_pos N
    have hxK : x ∈ K := by
      intro k _
      dsimp only [x]
      split_ifs
      · exact ⟨by linarith, hc_le_one⟩
      · exact ⟨by norm_num, by norm_num⟩
    refine ⟨x, hxK, fun g hg ↦ ?_⟩
    have hn_le : idx ⟨g, hg⟩ ≤ N := Finset.le_sup (f := idx) (Finset.mem_attach s ⟨g, hg⟩)
    have hge : g = f (idx ⟨g, hg⟩) := (hidx ⟨g, hg⟩).symm
    rw [hge]
    have hx0 : x 0 = c := by simp [x]
    have hx1 : x 1 = c := by simp [x]
    have hsep : sepWitnessAux c c = 1 / 2 := by
      dsimp only [sepWitnessAux]
      rw [ite_eq_right (fun h ↦ hc_pos.ne' h.1)]
      have hsq : c ^ 2 + c ^ 2 = 2 * c ^ 2 := by ring
      rw [← sq, hsq]
      field_simp [hc_pos.ne']
    have hle_c : c ≤ 1 / ((idx ⟨g, hg⟩ + 1 : ℕ) : ℝ) := by
      dsimp only [c]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ hn_le
    have hmax : max (|c| - 1 / ((idx ⟨g, hg⟩ + 1 : ℕ) : ℝ)) 0 = 0 := by
      rw [abs_of_pos hc_pos, max_eq_right_iff]
      linarith
    dsimp only [f]
    rw [hx0, hx1, hsep, hmax]
    norm_num
  · rintro ⟨x, -, hx⟩
    have hle : ∀ n : ℕ, |x 0| ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧ |x 1| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      have hfn := hx (f n) ⟨n, rfl⟩
      have h1 : 0 ≤ |2 * sepWitnessAux (x 0) (x 1) - 1| := abs_nonneg _
      have h2 : 0 ≤ max (|x 0| - 1 / ((n + 1 : ℕ) : ℝ)) 0 := le_max_right _ _
      have h3 : 0 ≤ max (|x 1| - 1 / ((n + 1 : ℕ) : ℝ)) 0 := le_max_right _ _
      dsimp only [f] at hfn
      have hm2 : max (|x 0| - 1 / ((n + 1 : ℕ) : ℝ)) 0 = 0 := by linarith
      have hm3 : max (|x 1| - 1 / ((n + 1 : ℕ) : ℝ)) 0 = 0 := by linarith
      exact ⟨sub_nonpos.mp (hm2 ▸ le_max_left _ _), sub_nonpos.mp (hm3 ▸ le_max_left _ _)⟩
    have hx0 : x 0 = 0 := by
      rw [← abs_eq_zero]
      refine le_antisymm ?_ (abs_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hn' : 1 / ((n + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_succ] using hn
      linarith [(hle n).1]
    have hx1 : x 1 = 0 := by
      rw [← abs_eq_zero]
      refine le_antisymm ?_ (abs_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hn' : 1 / ((n + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_succ] using hn
      linarith [(hle n).2]
    have h0 := hx (f 0) ⟨0, rfl⟩
    dsimp only [f] at h0
    rw [hx0, hx1] at h0
    have hsep0 : sepWitnessAux 0 0 = 0 := by simp [sepWitnessAux]
    rw [hsep0] at h0
    simp only [mul_zero, zero_sub, abs_neg, abs_one, abs_zero] at h0
    have hmax0 : max (-(1 / ((0 + 1 : ℕ) : ℝ))) 0 = 0 := max_eq_right (by norm_num)
    rw [hmax0] at h0
    norm_num at h0

/-- **Compact Common-Root Theorem for Continuous Functions on a Compact Subset of $\mathbb{R}^I$**:
if $K \subseteq (I \to X)$ is a compact subset of a product space (in particular $K \subseteq
\mathbb{R}^I$ compact in the product topology) and $\mathfrak{F}$ is a set of continuous
functions $(I \to X) \to Y$ (where $Y$ is Hausdorff) such that every finite subset of $\mathfrak{F}$
has a common root in $K$, then $\mathfrak{F}$ has a common root in $K$.

Proved via a saturated ultrapower: any hyper-element in ${}^*K$ lies in the monad of some $y \in K$,
and continuity carries $f({}^*x) = {}^*0$ to $f(y) = 0$. -/
theorem common_roots_of_continuous {I : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Zero Y]
    {K : Set (I → X)} (hK : IsCompact K)
    (F : Set ((I → X) → Y))
    (hcont : ∀ f ∈ F, Continuous f)
    (hfin : ∀ s : Finset ((I → X) → Y), (s : Set ((I → X) → Y)) ⊆ F →
      ∃ x ∈ K, ∀ f ∈ s, f x = 0) :
    ∃ x ∈ K, ∀ f ∈ F, f x = 0 := by
  classical
  obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower (I → X)
  let A : Option F → Set (I → X) := fun
    | none => K
    | some f => {x : I → X | x ∈ K ∧ f.1 x = 0}
  have hFIP : ∀ s : Finset (Option F), (⋂ o ∈ s, A o).Nonempty := by
    intro s
    let s' : Finset ((I → X) → Y) :=
      (s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)).image Subtype.val
    have hs' : (s' : Set ((I → X) → Y)) ⊆ F := by
      rintro f hf
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      exact g.2
    obtain ⟨x, hxK, hx_root⟩ := hfin s' hs'
    refine ⟨x, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
    cases o with
    | none => exact hxK
    | some f =>
      exact ⟨hxK, hx_root f.1 (Finset.mem_image_of_mem Subtype.val (Finset.mem_preimage.mpr ho))⟩
  obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
  have hgxK : gx ∈ U.starSet K := Set.mem_iInter.mp hgx none
  obtain ⟨y, hyK, hy_mon⟩ := hK.forall_mem_starSet_exists_mem_monadSet U gx hgxK
  refine ⟨y, hyK, fun f hf ↦ ?_⟩
  have hgf : gx ∈ U.starSet {x : I → X | x ∈ K ∧ f x = 0} :=
    Set.mem_iInter.mp hgx (some ⟨f, hf⟩)
  have hf_mon : Filter.Germ.map f gx ∈ U.monadSet (f y) :=
    (hcont f hf).continuousAt.map_mem_monadSet U hy_mon
  have hf_zero : Filter.Germ.map f gx = ((0 : Y) : Filter.Germ (U : Filter J) Y) := by
    obtain ⟨X, hXeq, hX⟩ := (Ultrafilter.mem_starSet_iff_exists_rep U).mp hgf
    rw [← hXeq, Filter.Germ.map_coe]
    exact Filter.Germ.coe_eq.mpr (hX.mono fun _ h ↦ h.2)
  rw [hf_zero] at hf_mon
  exact (Ultrafilter.eq_of_mem_monadSet U (Ultrafilter.const_mem_monadSet U 0) hf_mon).symm

/-- Canonical extension of a tuple $v : s \to \mathbb{R}$ on a finite subset $s \subseteq I$
to $I \to \mathbb{R}$ by zero outside $s$ (using classical decidability of membership in $s$). -/
noncomputable def extendFinsetZero {I : Type*} (s : Finset I) (v : s → ℝ) (i : I) : ℝ :=
  @dite _ (i ∈ s) (Classical.propDecidable _) (fun hi ↦ v ⟨i, hi⟩) (fun _ ↦ 0)

/-- Definitional expansion of `extendFinsetZero`. -/
lemma extendFinsetZero_def {I : Type*} (s : Finset I) (v : s → ℝ) (i : I) :
    extendFinsetZero s v i =
      @dite _ (i ∈ s) (Classical.propDecidable _) (fun hi ↦ v ⟨i, hi⟩) (fun _ ↦ 0) :=
  rfl

/-- Inside $s$, `extendFinsetZero` returns `v ⟨i, hi⟩`. -/
@[simp, grind =]
lemma extendFinsetZero_of_mem {I : Type*} {s : Finset I} (v : s → ℝ) {i : I} (hi : i ∈ s) :
    extendFinsetZero s v i = v ⟨i, hi⟩ := by
  classical
  dsimp only [extendFinsetZero]
  exact dite_eq_left hi

/-- Outside $s$, `extendFinsetZero` returns `0`. -/
@[simp, grind =]
lemma extendFinsetZero_of_notMem {I : Type*} {s : Finset I} (v : s → ℝ) {i : I} (hi : i ∉ s) :
    extendFinsetZero s v i = 0 := by
  classical
  dsimp only [extendFinsetZero]
  exact dite_eq_right hi

/-- Repaired compact common-root theorem phrased with finite variable dependence and joint
continuity on the finite dependency coordinates: if each $f \in \mathfrak{F}$ depends only on a
finite subset $s_f \subseteq I$ (`DependsOnFinset`) and is continuous as a function of those
finitely many coordinates, and every finite subset of $\mathfrak{F}$ has a common root in compact
$K \subseteq \mathbb{R}^I$, then $\mathfrak{F}$ has a common root in $K$. -/
theorem common_roots_of_dependsOnFinset_continuous {I : Type*}
    {K : Set (I → ℝ)} (hK : IsCompact K)
    (F : Set ((I → ℝ) → ℝ))
    (hdep : ∀ f ∈ F, ∃ s : Finset I,
      DependsOnFinset f s ∧ Continuous (fun v : s → ℝ ↦ f (extendFinsetZero s v)))
    (hfin : ∀ s : Finset ((I → ℝ) → ℝ), (s : Set ((I → ℝ) → ℝ)) ⊆ F →
      ∃ x ∈ K, ∀ f ∈ s, f x = 0) :
    ∃ x ∈ K, ∀ f ∈ F, f x = 0 := by
  refine common_roots_of_continuous hK F (fun f hf ↦ ?_) hfin
  obtain ⟨s, hdep_f, hcont_s⟩ := hdep f hf
  have heq : f = (fun v : s → ℝ ↦ f (extendFinsetZero s v)) ∘ (fun x (j : s) ↦ x j.1) := by
    ext x
    refine hdep_f x (extendFinsetZero s (fun j : s ↦ x j.1)) fun i hi ↦ ?_
    rw [extendFinsetZero_of_mem _ hi]
  rw [heq]
  exact hcont_s.comp (continuous_pi fun j ↦ continuous_apply j.1)

end GeneralCompactRoots

section Nonvacuity

/-- Non-vacuity witness for `abian_finiteRing` on the infinite variable type $I = \mathbb{N}$
over the finite ring $R = \mathrm{ZMod}\,2$, using the infinite polynomial family
$X_n - 1$ ($n \in \mathbb{N}$), with common root $x \equiv 1$. -/
theorem nonvacuity_abian_finiteRing :
    ∃ (I : Type) (_ : Infinite I) (F : Set (MvPolynomial I (ZMod 2))),
      F.Infinite ∧
      (∀ s : Finset (MvPolynomial I (ZMod 2)),
        (s : Set (MvPolynomial I (ZMod 2))) ⊆ F →
        ∃ x : I → ZMod 2, ∀ p ∈ s, MvPolynomial.eval x p = 0) ∧
      (∃ x : I → ZMod 2, ∀ p ∈ F, MvPolynomial.eval x p = 0) := by
  let p : ℕ → MvPolynomial ℕ (ZMod 2) := fun n ↦ MvPolynomial.X n - 1
  let F : Set (MvPolynomial ℕ (ZMod 2)) := Set.range p
  have hp_inj : Function.Injective p := by
    intro m n hmn
    by_contra hne
    have hnm : n ≠ m := fun h ↦ hne h.symm
    have hev := congrArg (MvPolynomial.eval (fun k : ℕ ↦ if k = m then (1 : ZMod 2) else 0)) hmn
    simp only [p, MvPolynomial.eval_sub, MvPolynomial.eval_X, map_one, ↓reduceIte, hnm,
      zero_sub, sub_eq_neg_self] at hev
    exact absurd hev (by decide)
  have hfin : ∀ s : Finset (MvPolynomial ℕ (ZMod 2)),
      (s : Set (MvPolynomial ℕ (ZMod 2))) ⊆ F →
      ∃ x : ℕ → ZMod 2, ∀ q ∈ s, MvPolynomial.eval x q = 0 := by
    intro s hs
    refine ⟨fun _ ↦ 1, fun q hq ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hs hq
    simp [p]
  exact ⟨ℕ, inferInstance, F, Set.infinite_range_of_injective hp_inj, hfin,
    abian_finiteRing F hfin⟩

/-- Non-vacuity witness for `bounded_real_mvPolynomial` on $I = \mathbb{N}$ with $M = 1$ and
infinite polynomial family $p_n = X_n - \frac{1}{2^n} X_0$ ($n \in \mathbb{N}$), having
nontrivial common root $x_n = 2^{-n}$ in $[-1, 1]^{\mathbb{N}}$. -/
theorem nonvacuity_bounded_real_mvPolynomial :
    ∃ (I : Type) (_ : Infinite I) (M : ℝ) (_ : 0 < M) (F : Set (MvPolynomial I ℝ)),
      F.Infinite ∧
      (∀ s : Finset (MvPolynomial I ℝ), (s : Set (MvPolynomial I ℝ)) ⊆ F →
        ∃ x : I → ℝ, (∀ i : I, x i ∈ Set.Icc (-M) M) ∧
          ∀ p ∈ s, MvPolynomial.eval x p = 0) ∧
      (∃ x : I → ℝ, x ≠ 0 ∧ (∀ i : I, x i ∈ Set.Icc (-M) M) ∧
        ∀ p ∈ F, MvPolynomial.eval x p = 0) := by
  let p : ℕ → MvPolynomial ℕ ℝ := fun n ↦
    MvPolynomial.X n - MvPolynomial.C ((1 / 2 : ℝ) ^ n) * MvPolynomial.X 0
  let F : Set (MvPolynomial ℕ ℝ) := Set.range p
  have hp_inj : Function.Injective p := by
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases eq_or_ne n 0 with rfl | hn0
      · rfl
      · exfalso
        have hev := congrArg (MvPolynomial.eval (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0)) hmn
        simp only [p, MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_mul,
          MvPolynomial.eval_C, ↓reduceIte, hn0, zero_sub, pow_zero, mul_one, sub_self] at hev
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        linarith
    · rcases eq_or_ne n 0 with rfl | hn0
      · exfalso
        have hev := congrArg (MvPolynomial.eval (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0)) hmn
        simp only [p, MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_mul,
          MvPolynomial.eval_C, ↓reduceIte, hm0, zero_sub, pow_zero, mul_one, sub_self] at hev
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        linarith
      · by_contra hne
        have hnm : n ≠ m := fun h ↦ hne h.symm
        have hev := congrArg (MvPolynomial.eval (fun k : ℕ ↦ if k = m then (1 : ℝ) else 0)) hmn
        have hm0' : (0 : ℕ) ≠ m := hm0.symm
        simp [p, hm0', hnm] at hev
  let x₀ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hx₀_mem : ∀ n : ℕ, x₀ n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦ by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ x₀ n := by positivity
      linarith
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hx₀_root : ∀ n : ℕ, MvPolynomial.eval x₀ (p n) = 0 := fun n ↦ by
    simp [p, x₀]
  have hfin : ∀ s : Finset (MvPolynomial ℕ ℝ), (s : Set (MvPolynomial ℕ ℝ)) ⊆ F →
      ∃ x : ℕ → ℝ, (∀ i : ℕ, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ q ∈ s, MvPolynomial.eval x q = 0 := by
    intro s hs
    refine ⟨x₀, hx₀_mem, fun q hq ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hs hq
    exact hx₀_root n
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [x₀] at this
  exact ⟨ℕ, inferInstance, 1, by norm_num, F, Set.infinite_range_of_injective hp_inj, hfin,
    ⟨x₀, hx₀_ne, hx₀_mem, fun q hq ↦ by obtain ⟨n, rfl⟩ := hq; exact hx₀_root n⟩⟩

/-- Non-vacuity witness for `common_roots_of_dependsOnFinset_continuous` on $I = \mathbb{N}$ with
compact $K = [-1, 1]^{\mathbb{N}}$ and infinite continuous family $f_n(x) = x_n - 2^{-n}$. -/
theorem nonvacuity_common_roots_of_continuous :
    ∃ (I : Type) (_ : Infinite I) (K : Set (I → ℝ)) (_ : IsCompact K)
      (F : Set ((I → ℝ) → ℝ)),
      F.Infinite ∧
      (∀ f ∈ F, ∃ s : Finset I, DependsOnFinset f s ∧
        Continuous (fun v : s → ℝ ↦ f (extendFinsetZero s v))) ∧
      (∀ s : Finset ((I → ℝ) → ℝ), (s : Set ((I → ℝ) → ℝ)) ⊆ F →
        ∃ x ∈ K, ∀ f ∈ s, f x = 0) ∧
      (∃ x ∈ K, ∀ f ∈ F, f x = 0) := by
  let K : Set (ℕ → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let f : ℕ → (ℕ → ℝ) → ℝ := fun n x ↦ x n - (1 / 2 : ℝ) ^ n
  let F : Set ((ℕ → ℝ) → ℝ) := Set.range f
  have hf_inj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    have hnm : n ≠ m := fun h ↦ hne h.symm
    have hev := congrFun hmn (fun k ↦ if k = m then (1 / 2 : ℝ) ^ m else 0)
    dsimp only [f] at hev
    simp only [↓reduceIte, sub_self, hnm, zero_sub] at hev
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hdep : ∀ g ∈ F, ∃ s : Finset ℕ, DependsOnFinset g s ∧
      Continuous (fun v : s → ℝ ↦ g (extendFinsetZero s v)) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨{n}, fun x y hxy ↦ ?_, ?_⟩
    · simp [f, hxy n (Finset.mem_singleton_self n)]
    · have hfn : (fun v : ({n} : Finset ℕ) → ℝ ↦ f n (extendFinsetZero {n} v)) =
          fun v ↦ v ⟨n, Finset.mem_singleton_self n⟩ - (1 / 2 : ℝ) ^ n := by
        ext v
        dsimp only [f]
        rw [extendFinsetZero_of_mem v (Finset.mem_singleton_self n)]
      rw [hfn]
      exact (continuous_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))).sub
        continuous_const
  let x₀ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hx₀K : x₀ ∈ K := fun n _ ↦ by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ x₀ n := by positivity
      linarith
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hfin : ∀ s : Finset ((ℕ → ℝ) → ℝ), (s : Set ((ℕ → ℝ) → ℝ)) ⊆ F →
      ∃ x ∈ K, ∀ g ∈ s, g x = 0 := by
    intro s hs
    refine ⟨x₀, hx₀K, fun g hg ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hs hg
    simp [f, x₀]
  exact ⟨ℕ, inferInstance, K, hK, F, Set.infinite_range_of_injective hf_inj, hdep, hfin,
    common_roots_of_dependsOnFinset_continuous hK F hdep hfin⟩

end Nonvacuity

end Papers.arxiv_2405_04552

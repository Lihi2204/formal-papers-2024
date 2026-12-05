module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v1),
   https://arxiv.org/abs/2410.10677v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2410_10677.FreeSpaceFunctor
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Operator Ideals of Extensively Bounded Mappings

Formalization of Section 5 of Anil Kumar Karn and Arindam Mandal,
*A generalization of Lipschitz mappings*, `arXiv:2410.10677v1` (`merge.tex`, lines 566–668):
finite-rank extensively bounded mappings $F_E(X, Y)$, extensively bounded operator ideals
($E$-operator ideals), linearization characterization
$T \in F_E(X, Y) \iff \Phi(T) \in F(F_e(X), Y)$, minimality of $F_E$, $E$-compact mappings
$K_E(X, Y)$, the closed absolute convex hull description of the closed unit ball of $F_e(X)$,
the three-way equivalence between $E$-compactness of $T$, compactness of $\Phi(T)$, and
compactness of $T^e|_{Y^*}$, and the Banach operator ideal structure of $(K_E, \|\cdot\|_e)$.
All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_10677.IsFiniteRankExtBounded`, `Papers.arxiv_2410_10677.finiteRankSet`:
  finite-rank extensively bounded mappings $F_E(X, Y)$.
* `Papers.arxiv_2410_10677.ExtBoundedOperatorIdeal`: extensively bounded operator ideals
  $\mathcal{I}_E$.
* `Papers.arxiv_2410_10677.isFiniteRankExtBounded_iff_finiteDimensional_range_linearize`,
  `Papers.arxiv_2410_10677.finiteRankSubmodule`, `Papers.arxiv_2410_10677.finiteRankIdeal`,
  `Papers.arxiv_2410_10677.finiteRankIdeal_le`: characterization of $F_E(X, Y)$ via
  $\Phi(T)$ and minimality of $F_E$.
* `Papers.arxiv_2410_10677.unitRayImage`, `Papers.arxiv_2410_10677.IsCompactExtBounded`,
  `Papers.arxiv_2410_10677.compactSet`: $E$-compact mappings $K_E(X, Y)$.
* `Papers.arxiv_2410_10677.diracUnitRaySet`,
  `Papers.arxiv_2410_10677.closedBall_freeExtSpace_eq_closure_convexHull_balancedHull`:
  representation of $B_{F_e(X)}$ as the closed absolute convex hull of
  $\{\|x\|^{-1} \delta_x^e : x \neq 0\}$.
* `Papers.arxiv_2410_10677.isCompactExtBounded_tfae`: equivalence of $T \in K_E(X, Y)$,
  $\Phi(T) \in K(F_e(X), Y)$, and compactness of $T^e|_{Y^*}$.
* `Papers.arxiv_2410_10677.compactSubmodule`, `Papers.arxiv_2410_10677.isClosed_compactSet`,
  `Papers.arxiv_2410_10677.compactIdeal`: Banach operator ideal structure of
  $(K_E, \|\cdot\|_e)$.

## Source correspondence

* Definition 5.1 (`merge.tex`, lines 568–570): `IsFiniteRankExtBounded`, `finiteRankSet`.
* Definition 5.2 (`merge.tex`, lines 571–579): `ExtBoundedOperatorIdeal`.
* Lemma 5.3 (`\label{fd}`, `merge.tex`, lines 583–590):
  `isFiniteRankExtBounded_iff_finiteDimensional_range_linearize`.
* Proposition 5.4 (`merge.tex`, lines 591–596): `finiteRankSubmodule`, `finiteRankIdeal`,
  `finiteRankIdeal_le`.
* Definition 5.5 (`merge.tex`, lines 597–599): `unitRayImage`, `IsCompactExtBounded`,
  `compactSet`.
* Lemma 5.6 (`\label{lem coh}`, `merge.tex`, lines 600–622): `diracUnitRaySet`,
  `closedBall_freeExtSpace_eq_closure_convexHull_balancedHull`.
* Lemma 5.7 (`\label{lem equiv K_{E}() and K()}`, `merge.tex`, lines 623–643):
  `isCompactExtBounded_tfae`, `isCompactExtBounded_iff_isCompactOperator_linearize`,
  `isCompactExtBounded_iff_isCompactOperator_extAdjoint_comp`.
* Theorem 5.8 (`merge.tex`, lines 644–668): `compactSubmodule`, `isClosed_compactSet`,
  `instCompleteSpaceCompactSubmodule`, `compactIdeal`.

## Formalization Notes

* Lemma 5.6 (`\label{lem coh}`, `merge.tex`, lines 600–622) omits the hypothesis $X \ne \{0\}$; when
  $X = \{0\}$, $\{\|x\|^{-1} \delta_x^e : x \in X \setminus \{0\}\} = \emptyset$ has empty closed
  absolutely convex hull whereas $B_{F_e(\{0\})} = \{0\}$. We include `[Nontrivial X]` in
  `closedBall_freeExtSpace_eq_closure_convexHull_balancedHull`; see
  `README.md#formalization-notes` and `zeroBanachSpace_counterexample_lem_coh`.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped BoundedContinuousFunction NNReal Topology

universe u v w

section FiniteRankAndIdeals

/-- An extensively bounded mapping `T : ExtBoundedMap X 0 Y 0` has *finite rank* when
$\mathrm{span}(T(X))$ is a finite-dimensional subspace of $Y$. -/
def IsFiniteRankExtBounded {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) : Prop :=
  FiniteDimensional ℝ (Submodule.span ℝ (Set.range (T : X → Y)))

/-- Explicit equational unfolding of `IsFiniteRankExtBounded`. -/
lemma isFiniteRankExtBounded_def {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    IsFiniteRankExtBounded T =
      FiniteDimensional ℝ (Submodule.span ℝ (Set.range (T : X → Y))) := rfl

@[simp, grind =]
lemma isFiniteRankExtBounded_iff {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} :
    IsFiniteRankExtBounded T ↔
      FiniteDimensional ℝ (Submodule.span ℝ (Set.range (T : X → Y))) := Iff.rfl

/-- The set $F_E(X, Y)$ of all finite-rank extensively bounded mappings from $X$ to $Y$. -/
def finiteRankSet (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Set (ExtBoundedMap X (0 : X) Y (0 : Y)) :=
  { T | IsFiniteRankExtBounded T }

@[simp, grind =]
lemma mem_finiteRankSet_iff {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} :
    T ∈ finiteRankSet X Y ↔ IsFiniteRankExtBounded T := Iff.rfl

/-- An *extensively bounded operator ideal* ($E$-operator ideal) $\mathcal{I}_E$ assigns to each
pair of real Banach spaces $(X, Y)$ in universe `u` a linear subspace
$\mathcal{I}_E(X, Y) \le E(X, Y)$ containing $F_E(X, Y)$ and closed under pre-composition by
$S \in E(Z, X)$ and post-composition by $U \in L(Y, W)$. -/
structure ExtBoundedOperatorIdeal : Type (u + 1) where
  /-- Component subspace $\mathcal{I}_E(X, Y) \le E(X, Y)$ for Banach spaces `X` and `Y`. -/
  carrier : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    Submodule ℝ (ExtBoundedMap X (0 : X) Y (0 : Y))
  /-- Containment of finite-rank extensively bounded maps:
  $F_E(X, Y) \subseteq \mathcal{I}_E(X, Y)$. -/
  finiteRank_le : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    finiteRankSet X Y ⊆ carrier X Y
  /-- Two-sided ideal property under $S \in E(Z, X)$ on the right and
  $U \in L(Y, W)$ on the left. -/
  comp_mem : ∀ {Z X Y W : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (S : ExtBoundedMap Z (0 : Z) X (0 : X))
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)}, T ∈ carrier X Y →
    ∀ (U : Y →L[ℝ] W),
    ((clmToExtBounded U).comp T).comp S ∈ carrier Z W

private lemma span_range_le_range_linearize {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    Submodule.span ℝ (Set.range (T : X → Y)) ≤ LinearMap.range (linearize T).toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨diracFreeMap X (0 : X) x, linearize_diracFreeMap T x⟩

/-- When $T \in F_E(X, Y)$, the range of $\Phi(T) : F_e(X) \to Y$ coincides with
$\mathrm{span}(T(X))$. -/
theorem range_linearize_eq_span_range_of_isFiniteRank
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} (hT : IsFiniteRankExtBounded T) :
    LinearMap.range (linearize T).toLinearMap = Submodule.span ℝ (Set.range (T : X → Y)) := by
  refine le_antisymm ?_ (span_range_le_range_linearize T)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (T : X → Y))) :=
    isFiniteRankExtBounded_iff.mp hT
  have hclosed : IsClosed ((Submodule.span ℝ (Set.range (T : X → Y)) : Submodule ℝ Y) : Set Y) :=
    Submodule.isClosed_of_finiteDimensional _
  have hspan_le : Submodule.span ℝ (Set.range (diracFreeMap X (0 : X))) ≤
      Submodule.comap (linearize T).toLinearMap (Submodule.span ℝ (Set.range (T : X → Y))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change linearize T (diracFreeMap X (0 : X) x) ∈ Submodule.span ℝ (Set.range (T : X → Y))
    rw [linearize_diracFreeMap]
    exact Submodule.subset_span (Set.mem_range_self x)
  have hcomap_closed :
      IsClosed ((Submodule.comap (linearize T).toLinearMap
        (Submodule.span ℝ (Set.range (T : X → Y))) :
        Submodule ℝ (FreeExtSpace X (0 : X))) : Set (FreeExtSpace X (0 : X))) :=
    hclosed.preimage (linearize T).continuous
  have htop_le : (⊤ : Submodule ℝ (FreeExtSpace X (0 : X))) ≤
      Submodule.comap (linearize T).toLinearMap (Submodule.span ℝ (Set.range (T : X → Y))) := by
    rw [← topologicalClosure_span_range_diracFreeMap_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan_le hcomap_closed
  rintro _ ⟨μ, rfl⟩
  exact htop_le (Submodule.mem_top (x := μ))

/-- Characterization of finite-rank extensively bounded mappings: $T \in F_E(X, Y)$ if and only
if its linearization $\Phi(T) : F_e(X) \to Y$ has finite-dimensional range. -/
theorem isFiniteRankExtBounded_iff_finiteDimensional_range_linearize
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    IsFiniteRankExtBounded T ↔ FiniteDimensional ℝ (LinearMap.range (linearize T).toLinearMap) := by
  refine ⟨fun hT ↦ ?_, fun hlin ↦ ?_⟩
  · rw [range_linearize_eq_span_range_of_isFiniteRank hT]
    exact hT
  · exact FiniteDimensional.of_injective (Submodule.inclusion (span_range_le_range_linearize T))
      (Submodule.inclusion_injective _)

section FiniteRankIdeal

section

variable {X : Type u} [NormedAddCommGroup X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem zero_mem_finiteRankSet :
    (0 : ExtBoundedMap X (0 : X) Y (0 : Y)) ∈ finiteRankSet X Y := by
  have hle :
      Submodule.span ℝ (Set.range ((0 : ExtBoundedMap X (0 : X) Y (0 : Y)) : X → Y)) ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    simp
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

theorem add_mem_finiteRankSet {S T : ExtBoundedMap X (0 : X) Y (0 : Y)}
    (hS : S ∈ finiteRankSet X Y) (hT : T ∈ finiteRankSet X Y) :
    S + T ∈ finiteRankSet X Y := by
  have hle : Submodule.span ℝ (Set.range ((S + T : ExtBoundedMap X (0 : X) Y (0 : Y)) : X → Y)) ≤
      Submodule.span ℝ (Set.range (S : X → Y)) ⊔ Submodule.span ℝ (Set.range (T : X → Y)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨x, rfl⟩)
  have hfg :
      (Submodule.span ℝ (Set.range (S : X → Y)) ⊔ Submodule.span ℝ (Set.range (T : X → Y))).FG :=
    ((Submodule.fg_iff_finiteDimensional _).mpr hS).sup
      ((Submodule.fg_iff_finiteDimensional _).mpr hT)
  have hsup : FiniteDimensional ℝ
      ↥(Submodule.span ℝ (Set.range (S : X → Y)) ⊔ Submodule.span ℝ (Set.range (T : X → Y))) :=
    (Submodule.fg_iff_finiteDimensional _).mp hfg
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

theorem smul_mem_finiteRankSet (c : ℝ) {T : ExtBoundedMap X (0 : X) Y (0 : Y)}
    (hT : T ∈ finiteRankSet X Y) :
    c • T ∈ finiteRankSet X Y := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (T : X → Y))) := hT
  have hle : Submodule.span ℝ (Set.range ((c • T : ExtBoundedMap X (0 : X) Y (0 : Y)) : X → Y)) ≤
      Submodule.span ℝ (Set.range (T : X → Y)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

theorem comp_mem_finiteRankSet
    {Z : Type w} [NormedAddCommGroup Z]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : ExtBoundedMap Z (0 : Z) X (0 : X))
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} (hT : T ∈ finiteRankSet X Y)
    (U : Y →L[ℝ] W) :
    ((clmToExtBounded U).comp T).comp S ∈ finiteRankSet Z W := by
  have hle : Submodule.span ℝ
      (Set.range ((((clmToExtBounded U).comp T).comp S : ExtBoundedMap Z (0 : Z) W (0 : W)) :
        Z → W)) ≤ (Submodule.span ℝ (Set.range (T : X → Y))).map U.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨T (S z), Submodule.subset_span ⟨S z, rfl⟩, rfl⟩
  have hfg : (Submodule.span ℝ (Set.range (T : X → Y))).FG :=
    (Submodule.fg_iff_finiteDimensional _).mpr hT
  have hmap : FiniteDimensional ℝ
      ((Submodule.span ℝ (Set.range (T : X → Y))).map U.toLinearMap) :=
    (Submodule.fg_iff_finiteDimensional _).mp (hfg.map U.toLinearMap)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

end

/-- The linear subspace $F_E(X, Y) \le E(X, Y)$ of finite-rank extensively bounded maps. -/
def finiteRankSubmodule (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (ExtBoundedMap X (0 : X) Y (0 : Y)) where
  carrier := finiteRankSet X Y
  zero_mem' := zero_mem_finiteRankSet
  add_mem' hS hT := add_mem_finiteRankSet hS hT
  smul_mem' c _ hT := smul_mem_finiteRankSet c hT

/-- The finite-rank extensively bounded operator ideal $F_E$. -/
def finiteRankIdeal : ExtBoundedOperatorIdeal.{u} where
  carrier X _ _ _ Y _ _ _ := finiteRankSubmodule X Y
  finiteRank_le _ _ _ _ _ _ _ _ := Subset.rfl
  comp_mem :=
    @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hT U ↦
      comp_mem_finiteRankSet S hT U

/-- $F_E$ is the smallest extensively bounded operator ideal:
$F_E(X, Y) \subseteq \mathcal{I}_E(X, Y)$ for every $E$-operator ideal $\mathcal{I}_E$. -/
theorem finiteRankIdeal_le (I : ExtBoundedOperatorIdeal.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    (finiteRankIdeal.carrier X Y : Set (ExtBoundedMap X (0 : X) Y (0 : Y))) ⊆ I.carrier X Y :=
  I.finiteRank_le X Y

end FiniteRankIdeal

end FiniteRankAndIdeals

section CompactExtBounded

/-- The normalized unit-ray image $\{ \|x\|^{-1} \cdot T(x) : x \in X \setminus \{0\} \}$
of an extensively bounded mapping `T : ExtBoundedMap X 0 Y 0`. -/
def unitRayImage {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) : Set Y :=
  { y : Y | ∃ x : X, x ≠ 0 ∧ y = ‖x‖⁻¹ • T x }

/-- An extensively bounded mapping `T : ExtBoundedMap X 0 Y 0` is *$E$-compact* if
$\{\|x\|^{-1} T(x) : x \neq 0\}$ has compact closure in $Y$. -/
def IsCompactExtBounded {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) : Prop :=
  IsCompact (closure (unitRayImage T))

/-- Explicit equational unfolding of `IsCompactExtBounded`. -/
lemma isCompactExtBounded_def {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    IsCompactExtBounded T = IsCompact (closure (unitRayImage T)) := rfl

@[simp, grind =]
lemma isCompactExtBounded_iff {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} :
    IsCompactExtBounded T ↔ IsCompact (closure (unitRayImage T)) := Iff.rfl

/-- The set $K_E(X, Y)$ of all $E$-compact mappings from $X$ to $Y$. -/
def compactSet (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Set (ExtBoundedMap X (0 : X) Y (0 : Y)) :=
  { T | IsCompactExtBounded T }

@[simp, grind =]
lemma mem_compactSet_iff {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} :
    T ∈ compactSet X Y ↔ IsCompactExtBounded T := Iff.rfl

/-- The normalized Dirac generators $\{ \|x\|^{-1} \cdot \delta_x^e : x \in X \setminus \{0\} \}$
inside $F_e(X)$. -/
noncomputable def diracUnitRaySet (X : Type u) [NormedAddCommGroup X] :
    Set (FreeExtSpace X (0 : X)) :=
  { γ | ∃ x : X, x ≠ 0 ∧ γ = ‖x‖⁻¹ • diracFreeMap X (0 : X) x }

/-- Explicit equational unfolding of `diracUnitRaySet`. -/
lemma diracUnitRaySet_def (X : Type u) [NormedAddCommGroup X] :
    diracUnitRaySet X = { γ | ∃ x : X, x ≠ 0 ∧ γ = ‖x‖⁻¹ • diracFreeMap X (0 : X) x } := rfl

@[simp, grind =]
lemma mem_diracUnitRaySet_iff {X : Type u} [NormedAddCommGroup X]
    {γ : FreeExtSpace X (0 : X)} :
    γ ∈ diracUnitRaySet X ↔ ∃ x : X, x ≠ 0 ∧ γ = ‖x‖⁻¹ • diracFreeMap X (0 : X) x := Iff.rfl

private lemma diracUnitRaySet_subset_closedBall
    (X : Type u) [NormedAddCommGroup X] :
    diracUnitRaySet X ⊆ Metric.closedBall (0 : FreeExtSpace X (0 : X)) 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), norm_diracFreeMap_apply, dist_zero_right,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma balanced_closedBall_zero_one
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Balanced ℝ (Metric.closedBall (0 : E) 1) := by
  rintro a ha _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
  rw [norm_smul]
  calc ‖a‖ * ‖y‖
    _ ≤ 1 * 1 := mul_le_mul ha hy (norm_nonneg y) zero_le_one
    _ = 1 := one_mul 1

/-- On any nontrivial real normed group $X$, the closed unit ball of $F_e(X)$ equals the closed
absolutely convex hull of $\{\|x\|^{-1} \delta_x^e : x \in X \setminus \{0\}\}$. -/
theorem closedBall_freeExtSpace_eq_closure_convexHull_balancedHull
    (X : Type u) [NormedAddCommGroup X] [Nontrivial X] :
    Metric.closedBall (0 : FreeExtSpace X (0 : X)) 1 =
      closure (convexHull ℝ (balancedHull ℝ (diracUnitRaySet X))) := by
  let K : Set (FreeExtSpace X (0 : X)) :=
    closure (convexHull ℝ (balancedHull ℝ (diracUnitRaySet X)))
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hγ₀ : ‖x₀‖⁻¹ • diracFreeMap X (0 : X) x₀ ∈ diracUnitRaySet X := ⟨x₀, hx₀, rfl⟩
    have h0_bal : (0 : FreeExtSpace X (0 : X)) ∈ balancedHull ℝ (diracUnitRaySet X) :=
      (balancedHull.balanced _).zero_mem ⟨_, subset_balancedHull ℝ hγ₀⟩
    have h0_K : (0 : FreeExtSpace X (0 : X)) ∈ K :=
      subset_closure (subset_convexHull ℝ _ h0_bal)
    intro γ hγ
    by_contra hγK
    obtain ⟨f, u, hfK, hfu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (balancedHull ℝ (diracUnitRaySet X))).closure isClosed_closure hγK
    have hu_pos : 0 < u := by
      have h0 := hfK 0 h0_K
      rwa [map_zero] at h0
    let T : ExtBoundedMap X (0 : X) ℝ (0 : ℝ) := (dualFreeSpaceIso X (0 : X)).symm f
    have hT_le : ‖T‖ ≤ u := by
      refine (ExtBoundedMap.norm_le_iff_mul_norm hu_pos.le).mpr fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx
        simp
      · let γ_x : FreeExtSpace X (0 : X) := ‖x‖⁻¹ • diracFreeMap X (0 : X) x
        have hγx_mem : γ_x ∈ diracUnitRaySet X := ⟨x, hx, rfl⟩
        have hγx_K : γ_x ∈ K :=
          subset_closure (subset_convexHull ℝ _ (subset_balancedHull ℝ hγx_mem))
        have hneg_K : -γ_x ∈ K := by
          have hbal : (-1 : ℝ) • γ_x ∈ balancedHull ℝ (diracUnitRaySet X) :=
            balancedHull.balanced _ (-1) (by simp)
              (Set.smul_mem_smul_set (subset_balancedHull ℝ hγx_mem))
          rw [neg_one_smul] at hbal
          exact subset_closure (subset_convexHull ℝ _ hbal)
        have hpos_lt : f γ_x < u := hfK γ_x hγx_K
        have hneg_lt : -f γ_x < u := by
          simpa only [map_neg] using hfK (-γ_x) hneg_K
        have habs : |f γ_x| ≤ u := abs_le.mpr ⟨by linarith, hpos_lt.le⟩
        have hfx : f γ_x = ‖x‖⁻¹ * T x := by
          simp only [γ_x, map_smul, smul_eq_mul, T, dualFreeSpaceIso_symm_apply]
        rw [hfx, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at habs
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [Real.norm_eq_abs]
        calc |T x|
          _ = ‖x‖ * (‖x‖⁻¹ * |T x|) := by
            rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
          _ ≤ ‖x‖ * u := mul_le_mul_of_nonneg_left habs hx_pos.le
          _ = u * ‖x‖ := mul_comm _ _
    have hf_norm : ‖f‖ ≤ u := by
      have hiso : dualFreeSpaceIso X (0 : X) T = f := LinearIsometryEquiv.apply_symm_apply _ f
      rw [← hiso, LinearIsometryEquiv.norm_map]
      exact hT_le
    have hγ_le : f γ ≤ u := by
      rw [Metric.mem_closedBall, dist_zero_right] at hγ
      calc f γ
        _ ≤ |f γ| := le_abs_self _
        _ = ‖f γ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖γ‖ := f.le_opNorm γ
        _ ≤ u * 1 := mul_le_mul hf_norm hγ (norm_nonneg γ) hu_pos.le
        _ = u := mul_one u
    linarith
  · refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 1)) Metric.isClosed_closedBall
    exact (balanced_closedBall_zero_one _).balancedHull_subset_of_subset
      (diracUnitRaySet_subset_closedBall X)

private theorem isCompactOperator_precomp_of_isCompactOperator
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (hA : IsCompactOperator A) :
    IsCompactOperator (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  let A_dual : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := A.precomp ℝ
  change IsCompactOperator A_dual
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (𝕜₁ := ℝ) (𝕜₂ := ℝ) A_dual.toLinearMap zero_lt_one).mpr
  suffices TotallyBounded (A_dual '' Metric.closedBall 0 1) from
    TotallyBounded.isCompact_of_isClosed this.closure isClosed_closure
  let K : Set F := closure (A '' Metric.closedBall 0 1)
  have hK : IsCompact K := hA.isCompact_closure_image_closedBall (𝕜₁ := ℝ) (𝕜₂ := ℝ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C₀, hC₀⟩ := hK.isBounded.subset_closedBall 0
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hK_bound : ∀ y : K, ‖(y : F)‖ ≤ C := fun y ↦ by
    have hy : ‖(y : F)‖ ≤ C₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hC₀ y.2
    exact hy.trans (le_max_left _ _)
  let restrictK : StrongDual ℝ F → (K →ᵇ ℝ) := fun yStar ↦
    BoundedContinuousFunction.mkOfCompact
      (ContinuousMap.mk (fun y : K ↦ yStar y.1)
        (yStar.continuous.comp continuous_subtype_val))
  let S_dual : Set (K →ᵇ ℝ) := restrictK '' Metric.closedBall (0 : StrongDual ℝ F) 1
  have hS_tb : TotallyBounded S_dual := by
    have hcomp : IsCompact (closure S_dual) := by
      refine BoundedContinuousFunction.arzela_ascoli
        (Metric.closedBall (0 : ℝ) C) (isCompact_closedBall 0 C) S_dual ?_ ?_
      · rintro _ y ⟨yStar, hyStar, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hyStar ⊢
        calc ‖restrictK yStar y‖
          _ = ‖yStar y.1‖ := rfl
          _ ≤ ‖yStar‖ * ‖(y : F)‖ := yStar.le_opNorm y.1
          _ ≤ 1 * C := mul_le_mul hyStar (hK_bound y) (norm_nonneg _) zero_le_one
          _ = C := one_mul C
      · intro y₀
        rw [Metric.equicontinuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun y₁ hy₁ f_mem ↦ ?_⟩
        rcases f_mem with ⟨_, yStar, hyStar, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hyStar
        change dist (yStar y₀.1) (yStar y₁.1) < ε
        rw [dist_eq_norm, ← map_sub]
        calc ‖yStar (y₀.1 - y₁.1)‖
          _ ≤ ‖yStar‖ * ‖y₀.1 - y₁.1‖ := yStar.le_opNorm _
          _ ≤ 1 * dist y₀ y₁ :=
            mul_le_mul hyStar (dist_eq_norm y₀.1 y₁.1).ge (norm_nonneg _) zero_le_one
          _ < ε := by simpa only [one_mul, dist_comm] using hy₁
    exact hcomp.totallyBounded.subset subset_closure
  have hdist_le : ∀ y₁ y₂ : StrongDual ℝ F,
      dist (A_dual y₁) (A_dual y₂) ≤ dist (restrictK y₁) (restrictK y₂) := by
    intro y₁ y₂
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp
    · let u : E := ‖x‖⁻¹ • x
      have hu_mem : A u ∈ K := by
        refine subset_closure ⟨u, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_le_one
      let y_u : K := ⟨A u, hu_mem⟩
      have hu_bound :
          ‖(A_dual y₁ - A_dual y₂) u‖ ≤ dist (restrictK y₁) (restrictK y₂) := by
        change ‖restrictK y₁ y_u - restrictK y₂ y_u‖ ≤ dist (restrictK y₁) (restrictK y₂)
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist y_u
      have hx_eq : ‖x‖ • u = x := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      calc ‖(A_dual y₁ - A_dual y₂) x‖
        _ = ‖(A_dual y₁ - A_dual y₂) (‖x‖ • u)‖ := by rw [hx_eq]
        _ = ‖x‖ * ‖(A_dual y₁ - A_dual y₂) u‖ := by
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
        _ ≤ ‖x‖ * dist (restrictK y₁) (restrictK y₂) :=
          mul_le_mul_of_nonneg_left hu_bound (norm_nonneg x)
        _ = dist (restrictK y₁) (restrictK y₂) * ‖x‖ := mul_comm _ _
  rw [Metric.totallyBounded_iff] at hS_tb ⊢
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := hS_tb (ε / 2) (half_pos hε)
  classical
  let pick : (K →ᵇ ℝ) → StrongDual ℝ F := fun g ↦
    if h : ∃ yStar ∈ Metric.closedBall (0 : StrongDual ℝ F) 1,
        restrictK yStar ∈ Metric.ball g (ε / 2)
    then Classical.choose h else 0
  refine ⟨(A_dual ∘ pick) '' t, ht_fin.image _, ?_⟩
  rintro _ ⟨yStar, hyStar, rfl⟩
  have hmem : restrictK yStar ∈ S_dual := ⟨yStar, hyStar, rfl⟩
  have hcov := ht_cov hmem
  simp only [mem_iUnion, exists_prop] at hcov
  obtain ⟨g, hgt, hg_ball⟩ := hcov
  have hex : ∃ y ∈ Metric.closedBall (0 : StrongDual ℝ F) 1,
      restrictK y ∈ Metric.ball g (ε / 2) :=
    ⟨yStar, hyStar, hg_ball⟩
  have hspec := Classical.choose_spec hex
  have hpick : pick g = Classical.choose hex := by
    dsimp only [pick]
    split_ifs
    rfl
  simp only [mem_iUnion, exists_prop]
  refine ⟨A_dual (pick g), ⟨g, hgt, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hg_ball ⊢
  calc dist (A_dual yStar) (A_dual (pick g))
    _ ≤ dist (restrictK yStar) (restrictK (pick g)) := hdist_le yStar (pick g)
    _ ≤ dist (restrictK yStar) g + dist g (restrictK (pick g)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [hpick, dist_comm g]
      exact add_lt_add hg_ball (Metric.mem_ball.mp hspec.2)
    _ = ε := add_halves ε

/-- Schauder's theorem: for a continuous linear operator $A : E \to F$ into a Banach space $F$,
$A$ is compact if and only if its dual $A^* : F^* \to E^*$ is compact. -/
theorem isCompactOperator_iff_dualMap
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) :
    IsCompactOperator A ↔
      IsCompactOperator (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  let A_dual : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := A.precomp ℝ
  let A_ddual : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
    A_dual.precomp ℝ
  refine ⟨isCompactOperator_precomp_of_isCompactOperator A, fun hA_dual ↦ ?_⟩
  have hA_ddual : IsCompactOperator A_ddual := by
    exact isCompactOperator_precomp_of_isCompactOperator A_dual hA_dual
  have hcomp_dd : IsCompact (closure (A_ddual ''
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1)) :=
    hA_ddual.isCompact_closure_image_closedBall (𝕜₁ := ℝ) (𝕜₂ := ℝ) 1
  have htb_dd : TotallyBounded
      (A_ddual '' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1) :=
    hcomp_dd.totallyBounded.subset subset_closure
  let ιF := NormedSpace.inclusionInDoubleDualLi (E := F) ℝ
  let ιE := NormedSpace.inclusionInDoubleDualLi (E := E) ℝ
  have himg_sub : ιF '' (A '' Metric.closedBall 0 1) ⊆
      A_ddual '' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨ιE x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rwa [ιE.norm_map]
    · ext yStar
      rfl
  have htb : TotallyBounded (A '' Metric.closedBall 0 1) := by
    rw [Metric.totallyBounded_iff] at htb_dd ⊢
    intro ε hε
    obtain ⟨t, ht_fin, ht_cov⟩ := htb_dd (ε / 2) (half_pos hε)
    classical
    let pull : StrongDual ℝ (StrongDual ℝ F) → F := fun ψ ↦
      if h : ∃ y ∈ A '' Metric.closedBall 0 1, ιF y ∈ Metric.ball ψ (ε / 2)
      then Classical.choose h else 0
    refine ⟨pull '' t, ht_fin.image _, ?_⟩
    intro y hy
    have hcov := ht_cov (himg_sub ⟨y, hy, rfl⟩)
    simp only [mem_iUnion, exists_prop] at hcov ⊢
    obtain ⟨ψ, hψt, hψ_ball⟩ := hcov
    have hex : ∃ y' ∈ A '' Metric.closedBall 0 1, ιF y' ∈ Metric.ball ψ (ε / 2) :=
      ⟨y, hy, hψ_ball⟩
    have hspec := Classical.choose_spec hex
    have hpull : pull ψ = Classical.choose hex := by
      dsimp only [pull]
      split_ifs
      rfl
    refine ⟨pull ψ, ⟨ψ, hψt, rfl⟩, ?_⟩
    rw [Metric.mem_ball] at hψ_ball ⊢
    calc dist y (pull ψ)
      _ = dist (ιF y) (ιF (pull ψ)) := (ιF.isometry.dist_eq y (pull ψ)).symm
      _ ≤ dist (ιF y) ψ + dist ψ (ιF (pull ψ)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [hpull, dist_comm ψ]
        exact add_lt_add hψ_ball (Metric.mem_ball.mp hspec.2)
      _ = ε := add_halves ε
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (𝕜₁ := ℝ) (𝕜₂ := ℝ) A.toLinearMap zero_lt_one).mpr
  exact htb.closure.isCompact_of_isClosed isClosed_closure

private lemma unitRayImage_eq_image_diracUnitRaySet
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    unitRayImage T = (linearize T) '' diracUnitRaySet X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨‖x‖⁻¹ • diracFreeMap X (0 : X) x, ⟨x, hx, rfl⟩, ?_⟩
    rw [map_smul, linearize_diracFreeMap]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [map_smul, linearize_diracFreeMap]

private lemma image_balancedHull_subset
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {F : Type v} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (S : Set E) :
    L '' balancedHull ℝ S ⊆ balancedHull ℝ (L '' S) := by
  rintro _ ⟨_, hy, rfl⟩
  rw [mem_balancedHull_iff] at hy ⊢
  rcases hy with ⟨r, hr, x, hx, rfl⟩
  exact ⟨r, hr, L x, mem_image_of_mem L hx, (map_smul L r x).symm⟩

/-- Three-way characterization of $E$-compact operators (Lemma 5.7): for $T \in E(X, Y)$,
$T \in K_E(X, Y) \iff \Phi(T) \in K(F_e(X), Y) \iff T^e|_{Y^*} \in K(Y^*, X^e)$. -/
theorem isCompactExtBounded_tfae
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    [ IsCompactExtBounded T,
      IsCompactOperator (linearize T),
      IsCompactOperator
        ((extAdjoint T).comp (clmToExtBounded (X := Y) (Y := ℝ)).toContinuousLinearMap) ].TFAE := by
  tfae_have 1 → 2 := by
    intro h1
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall
      (linearize T).toLinearMap zero_lt_one).mpr
    rcases subsingleton_or_nontrivial X with hsub | hnt
    · have h0 : linearize T = 0 := by
        refine (linearize_unique fun x ↦ ?_).symm
        rw [Subsingleton.elim x 0, T.map_basepoint, zero_apply]
      rw [h0]
      exact (isCompact_singleton (x := (0 : Y))).of_isClosed_subset isClosed_closure
        (closure_minimal (by rintro _ ⟨_, _, rfl⟩; simp) isClosed_singleton)
    · have hclosedBall := closedBall_freeExtSpace_eq_closure_convexHull_balancedHull X
      have himg : (linearize T) '' Metric.closedBall 0 1 ⊆
          closure (convexHull ℝ (balancedHull ℝ (unitRayImage T))) := by
        rw [hclosedBall]
        refine (image_closure_subset_closure_image (linearize T).continuous).trans
          (closure_mono ?_)
        calc (linearize T) '' convexHull ℝ (balancedHull ℝ (diracUnitRaySet X))
          _ = convexHull ℝ ((linearize T) '' balancedHull ℝ (diracUnitRaySet X)) :=
            LinearMap.image_convexHull (linearize T).toLinearMap _
          _ ⊆ convexHull ℝ (balancedHull ℝ ((linearize T) '' diracUnitRaySet X)) :=
            convexHull_mono (image_balancedHull_subset (linearize T).toLinearMap _)
          _ = convexHull ℝ (balancedHull ℝ (unitRayImage T)) := by
            rw [unitRayImage_eq_image_diracUnitRaySet T]
      have hbal_tb : TotallyBounded (balancedHull ℝ (unitRayImage T)) := by
        have hsub : balancedHull ℝ (unitRayImage T) ⊆
            (fun p : ℝ × Y ↦ p.1 • p.2) ''
              (Metric.closedBall (0 : ℝ) 1 ×ˢ closure (unitRayImage T)) := by
          rintro _ hz
          rw [mem_balancedHull_iff] at hz
          rcases hz with ⟨r, hr, y, hy, rfl⟩
          exact ⟨(r, y), ⟨by simpa [Metric.mem_closedBall] using hr, subset_closure hy⟩, rfl⟩
        exact (((isCompact_closedBall (0 : ℝ) 1).prod h1).image
          (continuous_fst.smul continuous_snd)).totallyBounded.subset hsub
      have hconv_comp : IsCompact (closure (convexHull ℝ (balancedHull ℝ (unitRayImage T)))) :=
        hbal_tb.convexHull.closure.isCompact_of_isClosed isClosed_closure
      exact hconv_comp.of_isClosed_subset isClosed_closure (closure_minimal himg isClosed_closure)
  tfae_have 2 → 1 := by
    intro h2
    have hsub : unitRayImage T ⊆ (linearize T) '' Metric.closedBall 0 1 := by
      rw [unitRayImage_eq_image_diracUnitRaySet T]
      exact image_mono (diracUnitRaySet_subset_closedBall X)
    have hcomp2 : IsCompact (closure ((linearize T) '' Metric.closedBall 0 1)) :=
      h2.isCompact_closure_image_closedBall (f := (linearize T).toLinearMap) 1
    exact hcomp2.of_isClosed_subset isClosed_closure
      (closure_minimal (hsub.trans subset_closure) isClosed_closure)
  tfae_have 2 ↔ 3 := by
    rw [isCompactOperator_iff_dualMap (linearize T), extAdjoint_comp_clmToExtBounded T]
    refine ⟨fun h ↦ h.clm_comp
      (dualFreeSpaceIso X (0 : X)).symm.toLinearIsometry.toContinuousLinearMap, fun h ↦ ?_⟩
    have hcomp : (dualFreeSpaceIso X (0 : X)).toLinearIsometry.toContinuousLinearMap.comp
        ((dualFreeSpaceIso X (0 : X)).symm.toLinearIsometry.toContinuousLinearMap.comp
          ((linearize T).precomp ℝ)) = (linearize T).precomp ℝ := by
      ext φ x
      simp
    rw [← hcomp]
    exact h.clm_comp (dualFreeSpaceIso X (0 : X)).toLinearIsometry.toContinuousLinearMap
  tfae_finish

/-- Equivalence (1) $\iff$ (2) of Lemma 5.7: $T \in K_E(X, Y)$ if and only if
$\Phi(T) \in K(F_e(X), Y)$. -/
theorem isCompactExtBounded_iff_isCompactOperator_linearize
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    IsCompactExtBounded T ↔ IsCompactOperator (linearize T) :=
  (isCompactExtBounded_tfae T).out 1 2

/-- Equivalence (1) $\iff$ (3) of Lemma 5.7: $T \in K_E(X, Y)$ if and only if
$T^e|_{Y^*} : Y^* \to X^e$ is a compact linear operator. -/
theorem isCompactExtBounded_iff_isCompactOperator_extAdjoint_comp
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap X (0 : X) Y (0 : Y)) :
    IsCompactExtBounded T ↔
      IsCompactOperator
        ((extAdjoint T).comp (clmToExtBounded (X := Y) (Y := ℝ)).toContinuousLinearMap) :=
  (isCompactExtBounded_tfae T).out 1 3

section CompactBanachIdeal

/-- The linear subspace $K_E(X, Y) \le E(X, Y)$ of $E$-compact mappings. -/
noncomputable def compactSubmodule (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    Submodule ℝ (ExtBoundedMap X (0 : X) Y (0 : Y)) where
  carrier := compactSet X Y
  zero_mem' := by
    rw [mem_compactSet_iff, isCompactExtBounded_iff_isCompactOperator_linearize,
      LinearIsometry.map_zero]
    exact isCompactOperator_zero
  add_mem' {S T} hS hT := by
    rw [mem_compactSet_iff, isCompactExtBounded_iff_isCompactOperator_linearize] at hS hT ⊢
    rw [LinearIsometry.map_add]
    exact hS.add hT
  smul_mem' c {T} hT := by
    rw [mem_compactSet_iff, isCompactExtBounded_iff_isCompactOperator_linearize] at hT ⊢
    rw [LinearIsometry.map_smul]
    exact hT.smul c

/-- $K_E(X, Y)$ is closed in the Banach space $(E(X, Y), \|\cdot\|_e)$. -/
theorem isClosed_compactSet (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    IsClosed (compactSet X Y) := by
  have heq : compactSet X Y =
      linearize ⁻¹' { f : FreeExtSpace X (0 : X) →L[ℝ] Y | IsCompactOperator f } := by
    ext T
    exact isCompactExtBounded_iff_isCompactOperator_linearize T
  rw [heq]
  exact isClosed_setOfPred_isCompactOperator.preimage linearize.continuous

/-- $(K_E(X, Y), \|\cdot\|_e)$ is a Banach space whenever $Y$ is a Banach space. -/
noncomputable instance instCompleteSpaceCompactSubmodule
    (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (compactSubmodule X Y) :=
  (isClosed_compactSet X Y).completeSpace_coe

/-- Every finite-rank extensively bounded mapping into a Banach space $Y$ is $E$-compact. -/
theorem finiteRankSet_subset_compactSet
    (X : Type u) [NormedAddCommGroup X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    finiteRankSet X Y ⊆ compactSet X Y := by
  intro T hT
  rw [mem_compactSet_iff, isCompactExtBounded_iff_isCompactOperator_linearize]
  have hfd : FiniteDimensional ℝ (LinearMap.range (linearize T).toLinearMap) :=
    (isFiniteRankExtBounded_iff_finiteDimensional_range_linearize T).mp hT
  let R := LinearMap.range (linearize T).toLinearMap
  have hsub : IsCompactOperator R.subtypeL := isCompactOperator_of_locallyCompactSpace_rng _
  exact hsub.comp_clm ((linearize T).codRestrict R fun μ ↦ LinearMap.mem_range_self _ μ)

/-- Ideal composition closure of $K_E$: if $S \in E(Z, X)$, $T \in K_E(X, Y)$, and
$U \in L(Y, W)$, then $U \circ T \circ S \in K_E(Z, W)$. -/
theorem comp_mem_compactSet
    {Z : Type w} [NormedAddCommGroup Z]
    {X : Type u} [NormedAddCommGroup X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (S : ExtBoundedMap Z (0 : Z) X (0 : X))
    {T : ExtBoundedMap X (0 : X) Y (0 : Y)} (hT : T ∈ compactSet X Y)
    (U : Y →L[ℝ] W) :
    ((clmToExtBounded U).comp T).comp S ∈ compactSet Z W := by
  rw [mem_compactSet_iff, isCompactExtBounded_iff_isCompactOperator_linearize] at hT ⊢
  rw [linearize_clm_comp_comp U T S]
  exact (hT.clm_comp U).comp_clm (liftFree S)

/-- Theorem 5.8: $(K_E, \|\cdot\|_e)$ is a Banach operator ideal of extensively bounded
mappings. -/
noncomputable def compactIdeal : ExtBoundedOperatorIdeal.{u} where
  carrier X _ _ _ Y _ _ _ := compactSubmodule X Y
  finiteRank_le X _ _ _ Y _ _ _ := finiteRankSet_subset_compactSet X Y
  comp_mem :=
    @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hT U ↦ comp_mem_compactSet S hT U

end CompactBanachIdeal

end CompactExtBounded

end Papers.arxiv_2410_10677

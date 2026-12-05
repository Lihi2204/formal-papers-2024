module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Murad Özkoç and Büşra Köstel,
"On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces", arXiv:2402.08572 (v1),
https://arxiv.org/abs/2402.08572v1. Original paper copyright (c) 2024 Murad Özkoç, Büşra Köstel,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.GeneralizedOpen.DeltaTopology
public import PaperLib.Topology.Proximity.PrimalDiamond

import PaperLib.Topology.GeneralizedOpen.DeltaPreopen

/-!
# The Regular Primal Diamond Operator and Its Fundamental Properties

This module formalizes Section 2 (Preliminaries) and Section 3 (the regular primal diamond operator
$(\cdot)^{\diamond}_R$ and its fundamental properties) of Murad Özkoç and Büşra Köstel,
*"On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces"*, `arXiv:2402.08572v1`:

1. **Veličko $\delta$-interior and $\delta$-closure set equalities**: complements the elementwise
   characterizations in `PaperLib.Topology.GeneralizedOpen.DeltaOpen` with the literal chained
   set-equality formulations for $\delta\text{-}\mathrm{int}(A)$ and $\delta\text{-}\mathrm{cl}(A)$.
2. **Definition of $A^{\diamond}_R$ and semiregularization bridges**: defines
   `Papers.arxiv_2402_08572.primalRegularDiamond` ($A^{\diamond}_R$) on any topological space
   $(X, \tau)$ equipped with a primal $\mathcal{P}$ (`Primal X`), and establishes the exact
   identities `primalRegularDiamond P A = @Primal.localFun X deltaTopology P A` and
   `primalRegularDiamond P A = @localFunction X deltaTopology P.toIdeal A` identifying
   $A^{\diamond}_R(X, \tau, \mathcal{P})$ with the primal diamond operator and dual-ideal local
   function on the semiregularization $(X, \tau_\delta)$.
3. **Coincidence with $A^{\diamond}$ on semiregular, regular, and compact Hausdorff spaces**:
   proves $A^{\diamond}_R = A^{\diamond}$ under `[IsSemiregularSpace X]`, `[RegularSpace X]`, and
   `[CompactSpace X] [T2Space X]`, together with genuine counterexamples on $\mathbb{R}$ and on the
   compact Hausdorff interval $[0, 2] \subseteq \mathbb{R}$ refuting the inline premise that every
   open subset of a regular space is regular open.
4. **Algebraic, order-theoretic, and $\delta$-topological calculus of $(\cdot)^{\diamond}_R$**:
   proves $A^{\diamond} \subseteq A^{\diamond}_R$, $A^{\diamond}_R \subseteq
   \delta\text{-}\mathrm{cl}(A)$, $A^{\diamond}_R \subseteq A$ for $\delta$-closed $A$,
   $\emptyset^{\diamond}_R = \emptyset$, $\delta$-closedness and closedness of $A^{\diamond}_R$,
   iteration inclusion $(A^{\diamond}_R)^{\diamond}_R \subseteq A^{\diamond}_R$, monotonicity in
   $A$ and $\mathcal{P}$, finite-union additivity, intersection upper bound, the $\delta$-open
   mixed-intersection law $A \cap B^{\diamond}_R \subseteq (A \cap B)^{\diamond}_R$, the three-way
   characterization of $X^{\diamond}_R = X$, nonemptiness and primal-complement vanishing criteria,
   the set-difference identity $A^{\diamond}_R \setminus B^{\diamond}_R =
   (A \setminus B)^{\diamond}_R \setminus B^{\diamond}_R$, invariance under union and difference
   with sets whose complements lie outside $\mathcal{P}$, and extremal evaluations at $\bot$ and
   $\top$.

## Main declarations

- `Papers.arxiv_2402_08572.deltaInterior_eq_setOf_isRegularOpen_eq_setOf_isOpen`,
  `Papers.arxiv_2402_08572.deltaClosure_eq_setOf_isRegularOpen_eq_setOf_isOpen`: literal chained
  set-equality characterizations of `deltaInterior` and `deltaClosure`.
- `Papers.arxiv_2402_08572.primalRegularDiamond`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_def`,
  `Papers.arxiv_2402_08572.mem_primalRegularDiamond_iff`,
  `Papers.arxiv_2402_08572.notMem_primalRegularDiamond_iff`: the operator $A^{\diamond}_R$ and its
  membership characterizations.
- `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFun_deltaTopology`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFunction_deltaTopology`: bridges
  identifying `primalRegularDiamond` with `Primal.localFun` and `localFunction` on `deltaTopology`.
- `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFun_of_isSemiregularSpace`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFun_of_regularSpace`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFun_of_compactSpace_t2Space`: coincidence
  $A^{\diamond}_R = A^{\diamond}$ on semiregular, regular, and compact Hausdorff spaces.
- `Papers.arxiv_2402_08572.exists_isOpen_not_isRegularOpen_real`,
  `Papers.arxiv_2402_08572.exists_isOpen_not_isRegularOpen_Icc_zero_two`: open non-regular-open
  witnesses in $\mathbb{R}$ and in $[0, 2] \subseteq \mathbb{R}$.
- `Papers.arxiv_2402_08572.localFun_subset_primalRegularDiamond`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_subset_deltaClosure`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_subset_of_isDeltaClosed`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_empty`,
  `Papers.arxiv_2402_08572.isDeltaClosed_primalRegularDiamond`,
  `Papers.arxiv_2402_08572.deltaClosure_primalRegularDiamond_eq`,
  `Papers.arxiv_2402_08572.isClosed_primalRegularDiamond`,
  `Papers.arxiv_2402_08572.closure_primalRegularDiamond_eq`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_idem_subset`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_mono`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_mono_primal`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_union`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_inter_subset`: fundamental properties of
  $A^{\diamond}_R$.
- `Papers.arxiv_2402_08572.inter_primalRegularDiamond_subset_of_isDeltaOpen`: $\delta$-open
  mixed-intersection inclusion $A \cap B^{\diamond}_R \subseteq (A \cap B)^{\diamond}_R$.
- `Papers.arxiv_2402_08572.primalRegularDiamond_univ_eq_univ_iff_regularClosed_diff_subset`,
  `Papers.arxiv_2402_08572.regularClosed_diff_subset_iff_forall_isRegularOpen_subset`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_univ_eq_univ_iff_forall_isRegularOpen_subset`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_univ_eq_univ_tfae`: equivalent characterizations
  of $X^{\diamond}_R = X$.
- `Papers.arxiv_2402_08572.compl_mem_of_primalRegularDiamond_nonempty`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_eq_empty_of_compl_notMem`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_sdiff_eq`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_union_of_compl_notMem`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_sdiff_of_compl_notMem`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_union_eq_and_eq_sdiff_of_compl_notMem`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_bot`,
  `Papers.arxiv_2402_08572.primalRegularDiamond_top`: primal-complement vanishing, set-difference
  laws, and lattice-extremal evaluations.

## Source correspondence

- **Section 2 (Preliminaries)** (`arXiv:2402.08572v1`):
  - Regular open, regular closed, $\delta$-interior, $\delta$-closure, $\delta$-open, and
    $\delta$-closed sets: `IsRegularOpen`, `TopologicalSpace.IsRegularClosed`,
    `TopologicalSpace.isRegularOpen_compl_iff_isRegularClosed`,
    `TopologicalSpace.isRegularClosed_compl_iff_isRegularOpen`, `TopologicalSpace.deltaInterior`,
    `TopologicalSpace.deltaClosure`, `TopologicalSpace.IsDeltaOpen`,
    `TopologicalSpace.IsDeltaClosed` in `PaperLib.Topology.GeneralizedOpen.DeltaOpen`.
  - Theorem 2.1(a)–(d) (unlabelled Veličko theorem): elementwise characterizations and De Morgan
    identities `TopologicalSpace.mem_deltaInterior_iff_exists_isRegularOpen`,
    `TopologicalSpace.mem_deltaInterior_iff_exists_isOpen`,
    `TopologicalSpace.mem_deltaClosure_iff_forall_isRegularOpen`,
    `TopologicalSpace.mem_deltaClosure_iff_forall_isOpen`, `TopologicalSpace.deltaClosure_compl`,
    `TopologicalSpace.deltaInterior_compl` in `PaperLib.Topology.GeneralizedOpen.DeltaOpen`, plus
    literal set-equality forms `deltaInterior_eq_setOf_isRegularOpen_eq_setOf_isOpen` and
    `deltaClosure_eq_setOf_isRegularOpen_eq_setOf_isOpen` below.
  - Definition 2.1, Corollary 2.1.1, Definition 2.2, and Definition 2.3 (primal, complement
    criterion, primal topological space, and $(\cdot)^{\diamond}$): `Primal`, `Primal.iff_notMem`,
    `Primal.univ_notMem`, `Primal.notMem_of_subset`, `Primal.inter_notMem`, `Primal.localFun`, and
    `Primal.mem_localFun_iff_compl_union` in `PaperLib.Topology.Proximity.Primal`.
- **Section 3 (The $(\cdot)^{\diamond}_R$ operator and its fundamental properties)**
  (`arXiv:2402.08572v1`; finite counterexamples for Remarks 3.1–3.2 and Examples 3.1–3.3 are in
  `Papers/arxiv_2402_08572/DiamondCounterexamples.lean`):
  - Definition 3.1 (unlabelled): `primalRegularDiamond`, `primalRegularDiamond_def`,
    `mem_primalRegularDiamond_iff`.
  - Corollary 3.0.1: `primalRegularDiamond_eq_localFun_of_isSemiregularSpace`,
    `primalRegularDiamond_eq_localFun_of_regularSpace` (and inline justification counterexamples
    `exists_isOpen_not_isRegularOpen_real`, `exists_isOpen_not_isRegularOpen_Icc_zero_two`).
  - Corollary 3.0.2: `primalRegularDiamond_eq_localFun_of_compactSpace_t2Space`.
  - Theorem 3.1(a)–(h):
    - (a) `localFun_subset_primalRegularDiamond`
    - (b) `primalRegularDiamond_subset_of_isDeltaClosed`
    - (c) `primalRegularDiamond_empty`
    - (d) `isDeltaClosed_primalRegularDiamond`, `deltaClosure_primalRegularDiamond_eq`,
      `isClosed_primalRegularDiamond`
    - (e) `primalRegularDiamond_idem_subset`
    - (f) `primalRegularDiamond_mono`
    - (g) `primalRegularDiamond_union`
    - (h) `primalRegularDiamond_inter_subset`
  - Theorem 3.2: `inter_primalRegularDiamond_subset_of_isDeltaOpen`.
  - Theorem 3.3 (unlabelled):
    `primalRegularDiamond_univ_eq_univ_iff_regularClosed_diff_subset`,
    `regularClosed_diff_subset_iff_forall_isRegularOpen_subset`,
    `primalRegularDiamond_univ_eq_univ_iff_forall_isRegularOpen_subset`,
    `primalRegularDiamond_univ_eq_univ_tfae`.
  - Theorem 3.4: `compl_mem_of_primalRegularDiamond_nonempty`.
  - Corollary 3.4.1: `primalRegularDiamond_eq_empty_of_compl_notMem`.
  - Theorem 3.5: `primalRegularDiamond_sdiff_eq`.
  - Theorem 3.6 (unlabelled): `primalRegularDiamond_union_of_compl_notMem`,
    `primalRegularDiamond_sdiff_of_compl_notMem`,
    `primalRegularDiamond_union_eq_and_eq_sdiff_of_compl_notMem`.

## Formalization Notes

- **Inline justification discrepancy in Corollary 3.0.1**: The source text states,
  *"Since the family of all open sets and the family of all regular open sets are the same in
  regular topological spaces, the sets $A_R^{\diamond}$ and $A^{\diamond}$ coincide in that
  spaces."* The conclusion $A^{\diamond}_R = A^{\diamond}$ holds in every regular space (and more
  generally in every semiregular space; see
  `primalRegularDiamond_eq_localFun_of_isSemiregularSpace` and
  `primalRegularDiamond_eq_localFun_of_regularSpace`) because the regular open sets form a
  topological basis for $\tau$, so $\tau_\delta = \tau$ and every open neighborhood of $x$ contains
  a regular open neighborhood of $x$. However, the inline premise that $\tau = RO(X)$ in every
  regular space does not hold: `exists_isOpen_not_isRegularOpen_real` exhibits
  $\{0\}^c \subseteq \mathbb{R}$ and `exists_isOpen_not_isRegularOpen_Icc_zero_two` exhibits
  $[0, 2] \setminus \{1\} \subseteq [0, 2]$ (on a nonempty compact Hausdorff, hence regular, space)
  as open sets that are dense and proper, hence not regular open.
-/

@[expose] public section

open Set TopologicalSpace PaperLib.TopologicalSpace

namespace Papers.arxiv_2402_08572

/-! ### Chained set-equality characterizations of $\delta$-interior and $\delta$-closure -/

section Preliminaries

variable {X : Type*} [TopologicalSpace X]

/-- Chained set-equality characterization of the $\delta$-interior $\delta\text{-}\mathrm{int}(A)$
via regular open neighborhoods and via interiors of closures of open neighborhoods. -/
theorem deltaInterior_eq_setOf_isRegularOpen_eq_setOf_isOpen (A : Set X) :
    deltaInterior A = {x : X | ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ A} ∧
      {x : X | ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ A} =
        {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ interior (closure U) ⊆ A} := by
  have h₁ : deltaInterior A = {x : X | ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ A} :=
    Set.ext fun _ ↦ mem_deltaInterior_iff_exists_isRegularOpen
  have h₂ : deltaInterior A =
      {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ interior (closure U) ⊆ A} :=
    Set.ext fun _ ↦ mem_deltaInterior_iff_exists_isOpen
  exact ⟨h₁, h₁.symm.trans h₂⟩

/-- Chained set-equality characterization of the $\delta$-closure $\delta\text{-}\mathrm{cl}(A)$
via regular open neighborhoods and via interiors of closures of open neighborhoods. -/
theorem deltaClosure_eq_setOf_isRegularOpen_eq_setOf_isOpen (A : Set X) :
    deltaClosure A = {x : X | ∀ U : Set X, IsRegularOpen U → x ∈ U → (U ∩ A).Nonempty} ∧
      {x : X | ∀ U : Set X, IsRegularOpen U → x ∈ U → (U ∩ A).Nonempty} =
        {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (interior (closure U) ∩ A).Nonempty} := by
  have h₁ : deltaClosure A =
      {x : X | ∀ U : Set X, IsRegularOpen U → x ∈ U → (U ∩ A).Nonempty} :=
    Set.ext fun _ ↦ mem_deltaClosure_iff_forall_isRegularOpen
  have h₂ : deltaClosure A =
      {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (interior (closure U) ∩ A).Nonempty} := by
    ext x
    simp only [mem_deltaClosure_iff_forall_isOpen, Set.mem_ofPred_eq, inter_comm]
  exact ⟨h₁, h₁.symm.trans h₂⟩

end Preliminaries

/-! ### Definition of `primalRegularDiamond` and semiregularization bridges -/

section DefAndBridge

variable {X : Type*} [TopologicalSpace X]

/-- The **regular primal diamond operator** $A^{\diamond}_R$ of a subset $A \subseteq X$ with
respect to a primal $\mathcal{P}$ (`Primal X`) on a topological space $X$: the set of points
$x \in X$ such that $A^c \cup U^c \in \mathcal{P}$ for every regular open neighborhood $U$ of
$x$. -/
def primalRegularDiamond (P : Primal X) (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsRegularOpen U → x ∈ U → Aᶜ ∪ Uᶜ ∈ P}

/-- Definitional equality unfolding `primalRegularDiamond`. -/
lemma primalRegularDiamond_def (P : Primal X) (A : Set X) :
    primalRegularDiamond P A = {x : X | ∀ U : Set X, IsRegularOpen U → x ∈ U → Aᶜ ∪ Uᶜ ∈ P} :=
  rfl

/-- Membership characterization of `primalRegularDiamond`. -/
@[simp, grind =]
theorem mem_primalRegularDiamond_iff {P : Primal X} {A : Set X} {x : X} :
    x ∈ primalRegularDiamond P A ↔ ∀ U : Set X, IsRegularOpen U → x ∈ U → Aᶜ ∪ Uᶜ ∈ P :=
  Iff.rfl

/-- Negated membership characterization of `primalRegularDiamond`: $x \notin A^{\diamond}_R$ if and
only if $x$ admits a regular open neighborhood $U$ with $A^c \cup U^c \notin \mathcal{P}$. -/
theorem notMem_primalRegularDiamond_iff {P : Primal X} {A : Set X} {x : X} :
    x ∉ primalRegularDiamond P A ↔
      ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ Aᶜ ∪ Uᶜ ∉ P := by
  simp only [mem_primalRegularDiamond_iff, not_forall, exists_prop]

/-- Semiregularization bridge: the regular primal diamond operator $A^{\diamond}_R$ on $(X, \tau)$
coincides with the primal local function `Primal.localFun` ($A^{\diamond}$) evaluated in the
semiregularization topology `deltaTopology` ($\tau_\delta$). -/
theorem primalRegularDiamond_eq_localFun_deltaTopology (P : Primal X) (A : Set X) :
    primalRegularDiamond P A = @Primal.localFun X deltaTopology P A := by
  ext x
  rw [mem_primalRegularDiamond_iff, @Primal.mem_localFun_iff_compl_union X deltaTopology]
  constructor
  · intro hx U hU hxU
    rw [isOpen_deltaTopology_iff, isDeltaOpen_iff] at hU
    rcases hU x hxU with ⟨V, hV, hxV, hVU⟩
    exact P.mem_of_subset (hx V hV hxV)
      (Set.union_subset_union_right Aᶜ (Set.compl_subset_compl.mpr hVU))
  · intro hx U hU hxU
    exact hx U (isOpen_deltaTopology_iff.mpr hU.isDeltaOpen) hxU

/-- Semiregularization local-function bridge: $A^{\diamond}_R$ coincides with the local function of
the dual ideal `P.toIdeal` evaluated in `deltaTopology`. -/
theorem primalRegularDiamond_eq_localFunction_deltaTopology (P : Primal X) (A : Set X) :
    primalRegularDiamond P A = @localFunction X deltaTopology P.toIdeal A :=
  (primalRegularDiamond_eq_localFun_deltaTopology P A).trans
    (@Primal.localFun_eq_localFunction X deltaTopology P A)

end DefAndBridge

/-! ### Coincidence with `Primal.localFun` and regular-openness counterexamples -/

section SemiregularAndRegular

variable {X : Type*} [TopologicalSpace X]

/-- In a semiregular topological space, $A^{\diamond}_R$ coincides with $A^{\diamond}$ for every
primal $\mathcal{P}$ and subset $A \subseteq X$. -/
theorem primalRegularDiamond_eq_localFun_of_isSemiregularSpace [IsSemiregularSpace X]
    (P : Primal X) (A : Set X) :
    primalRegularDiamond P A = P.localFun A := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology, deltaTopology_eq_self]

/-- In a regular topological space, $A^{\diamond}_R$ coincides with $A^{\diamond}$ for every primal
$\mathcal{P}$ and subset $A \subseteq X$. -/
theorem primalRegularDiamond_eq_localFun_of_regularSpace [RegularSpace X]
    (P : Primal X) (A : Set X) :
    primalRegularDiamond P A = P.localFun A :=
  primalRegularDiamond_eq_localFun_of_isSemiregularSpace P A

/-- In a compact Hausdorff topological space, $A^{\diamond}_R$ coincides with $A^{\diamond}$ for
every primal $\mathcal{P}$ and subset $A \subseteq X$. -/
theorem primalRegularDiamond_eq_localFun_of_compactSpace_t2Space [CompactSpace X] [T2Space X]
    (P : Primal X) (A : Set X) :
    primalRegularDiamond P A = P.localFun A :=
  primalRegularDiamond_eq_localFun_of_regularSpace P A

end SemiregularAndRegular

section RegularOpenCounterexamples

/-- On Euclidean $\mathbb{R}$ (a regular Hausdorff space), there exists an open subset — namely
$\{0\}^c$ — that is not regular open. -/
theorem exists_isOpen_not_isRegularOpen_real :
    ∃ U : Set ℝ, IsOpen U ∧ ¬ IsRegularOpen U := by
  refine ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl, ?_⟩
  rw [isRegularOpen_compl_iff_isRegularClosed]
  exact isClosed_singleton_not_isRegularClosed.2

/-- On the compact Hausdorff (hence regular) interval $[0, 2] \subseteq \mathbb{R}$, there exists an
open subset — namely $[0, 2] \setminus \{1\}$ — that is not regular open. -/
theorem exists_isOpen_not_isRegularOpen_Icc_zero_two :
    ∃ U : Set (Set.Icc (0 : ℝ) 2), IsOpen U ∧ ¬ IsRegularOpen U := by
  let x₁ : Set.Icc (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩
  refine ⟨({x₁} : Set (Set.Icc (0 : ℝ) 2))ᶜ, isClosed_singleton.isOpen_compl, ?_⟩
  rw [isRegularOpen_compl_iff_isRegularClosed, isRegularClosed_iff]
  intro hrc
  have hint_empty : interior ({x₁} : Set (Set.Icc (0 : ℝ) 2)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hzx₁ : z = x₁ := interior_subset hz
    rw [hzx₁, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    rcases hz with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let y : Set.Icc (0 : ℝ) 2 := ⟨1 + δ, by linarith, by linarith⟩
    have hy_ball : y ∈ Metric.ball x₁ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    have hy_eq : (y : ℝ) = (x₁ : ℝ) := congrArg Subtype.val (hball hy_ball)
    change (1 : ℝ) + δ = 1 at hy_eq
    linarith
  rw [hint_empty, closure_empty] at hrc
  exact Set.singleton_ne_empty x₁ hrc.symm

end RegularOpenCounterexamples

/-! ### Fundamental properties of `primalRegularDiamond` -/

section FundamentalProperties

variable {X : Type*} [TopologicalSpace X]

/-- For every primal $\mathcal{P}$ and subset $A \subseteq X$, $A^{\diamond} \subseteq
A^{\diamond}_R$. -/
theorem localFun_subset_primalRegularDiamond (P : Primal X) (A : Set X) :
    P.localFun A ⊆ primalRegularDiamond P A :=
  fun _ hx U hU hxU ↦ Primal.mem_localFun_iff_compl_union.mp hx U hU.isOpen hxU

/-- For every primal $\mathcal{P}$ and subset $A \subseteq X$, $A^{\diamond}_R$ is contained in the
$\delta$-closure $\delta\text{-}\mathrm{cl}(A)$. -/
theorem primalRegularDiamond_subset_deltaClosure (P : Primal X) (A : Set X) :
    primalRegularDiamond P A ⊆ deltaClosure A := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology, ← closure_deltaTopology_eq]
  exact @Primal.localFun_subset_closure X deltaTopology P A

/-- If $A \subseteq X$ is $\delta$-closed, then $A^{\diamond}_R \subseteq A$ for every primal
$\mathcal{P}$ on $X$. -/
theorem primalRegularDiamond_subset_of_isDeltaClosed (P : Primal X) {A : Set X}
    (hA : IsDeltaClosed A) :
    primalRegularDiamond P A ⊆ A :=
  (primalRegularDiamond_subset_deltaClosure P A).trans_eq hA.deltaClosure_eq

/-- Groundedness of the regular primal diamond operator: $\emptyset^{\diamond}_R = \emptyset$. -/
@[simp]
theorem primalRegularDiamond_empty (P : Primal X) :
    primalRegularDiamond P (∅ : Set X) = ∅ := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology]
  exact @Primal.localFun_empty X deltaTopology P

/-- For every primal $\mathcal{P}$ and subset $A \subseteq X$, $A^{\diamond}_R$ is
$\delta$-closed. -/
theorem isDeltaClosed_primalRegularDiamond (P : Primal X) (A : Set X) :
    IsDeltaClosed (primalRegularDiamond P A) := by
  rw [← isClosed_deltaTopology_iff, primalRegularDiamond_eq_localFun_deltaTopology]
  exact @Primal.isClosed_localFun X deltaTopology P A

/-- The $\delta$-closure of $A^{\diamond}_R$ equals $A^{\diamond}_R$. -/
@[simp]
theorem deltaClosure_primalRegularDiamond_eq (P : Primal X) (A : Set X) :
    deltaClosure (primalRegularDiamond P A) = primalRegularDiamond P A :=
  (isDeltaClosed_primalRegularDiamond P A).deltaClosure_eq

/-- For every primal $\mathcal{P}$ and subset $A \subseteq X$, $A^{\diamond}_R$ is closed in $X$. -/
theorem isClosed_primalRegularDiamond (P : Primal X) (A : Set X) :
    IsClosed (primalRegularDiamond P A) :=
  (isDeltaClosed_primalRegularDiamond P A).isClosed

/-- The topological closure of $A^{\diamond}_R$ equals $A^{\diamond}_R$. -/
@[simp]
theorem closure_primalRegularDiamond_eq (P : Primal X) (A : Set X) :
    closure (primalRegularDiamond P A) = primalRegularDiamond P A :=
  (isClosed_primalRegularDiamond P A).closure_eq

/-- Iteration inclusion $(A^{\diamond}_R)^{\diamond}_R \subseteq A^{\diamond}_R$. -/
theorem primalRegularDiamond_idem_subset (P : Primal X) (A : Set X) :
    primalRegularDiamond P (primalRegularDiamond P A) ⊆ primalRegularDiamond P A :=
  primalRegularDiamond_subset_of_isDeltaClosed P (isDeltaClosed_primalRegularDiamond P A)

/-- Monotonicity of `primalRegularDiamond` in the subset argument. -/
theorem primalRegularDiamond_mono (P : Primal X) {A B : Set X} (hAB : A ⊆ B) :
    primalRegularDiamond P A ⊆ primalRegularDiamond P B := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology,
    primalRegularDiamond_eq_localFun_deltaTopology]
  exact @Primal.localFun_mono X deltaTopology P A B hAB

/-- Monotonicity of `primalRegularDiamond` in the primal argument: if $\mathcal{P} \le \mathcal{Q}$,
then $A^{\diamond}_R(\mathcal{P}) \subseteq A^{\diamond}_R(\mathcal{Q})$. -/
theorem primalRegularDiamond_mono_primal {P Q : Primal X} (hPQ : P ≤ Q) (A : Set X) :
    primalRegularDiamond P A ⊆ primalRegularDiamond Q A :=
  fun _ hx U hU hxU ↦ hPQ (hx U hU hxU)

/-- Finite-union additivity of the regular primal diamond operator:
$(A \cup B)^{\diamond}_R = A^{\diamond}_R \cup B^{\diamond}_R$. -/
@[simp]
theorem primalRegularDiamond_union (P : Primal X) (A B : Set X) :
    primalRegularDiamond P (A ∪ B) =
      primalRegularDiamond P A ∪ primalRegularDiamond P B := by
  simp only [primalRegularDiamond_eq_localFun_deltaTopology,
    @Primal.localFun_union X deltaTopology]

/-- Intersection upper bound $(A \cap B)^{\diamond}_R \subseteq
A^{\diamond}_R \cap B^{\diamond}_R$. -/
theorem primalRegularDiamond_inter_subset (P : Primal X) (A B : Set X) :
    primalRegularDiamond P (A ∩ B) ⊆
      primalRegularDiamond P A ∩ primalRegularDiamond P B :=
  Set.subset_inter (primalRegularDiamond_mono P Set.inter_subset_left)
    (primalRegularDiamond_mono P Set.inter_subset_right)

/-- Mixed-intersection inclusion for $\delta$-open sets: if $A \subseteq X$ is $\delta$-open, then
$A \cap B^{\diamond}_R \subseteq (A \cap B)^{\diamond}_R$ for every $B \subseteq X$. -/
theorem inter_primalRegularDiamond_subset_of_isDeltaOpen (P : Primal X) {A : Set X}
    (hA : IsDeltaOpen A) (B : Set X) :
    A ∩ primalRegularDiamond P B ⊆ primalRegularDiamond P (A ∩ B) := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology,
    primalRegularDiamond_eq_localFun_deltaTopology]
  exact @Primal.inter_localFun_subset_of_isOpen X deltaTopology P A
    (isOpen_deltaTopology_iff.mpr hA) B

/-- Equivalence between $X^{\diamond}_R = X$ and containment in $\mathcal{P}$ of every proper
regular closed subset of $X$. -/
theorem primalRegularDiamond_univ_eq_univ_iff_regularClosed_diff_subset {P : Primal X} :
    primalRegularDiamond P Set.univ = Set.univ ↔
      {F : Set X | IsRegularClosed F} \ {Set.univ} ⊆ (P : Set (Set X)) := by
  constructor
  · intro h F ⟨hF, hF_ne⟩
    have hne : Fᶜ.Nonempty := Set.nonempty_compl.mpr (mt Set.mem_singleton_iff.mpr hF_ne)
    rcases hne with ⟨x, hxF⟩
    have hx : x ∈ primalRegularDiamond P Set.univ := h.symm ▸ Set.mem_univ x
    have hmem := mem_primalRegularDiamond_iff.mp hx Fᶜ
      (isRegularOpen_compl_iff_isRegularClosed.mpr hF) hxF
    simpa using hmem
  · intro h
    refine Set.eq_univ_iff_forall.mpr fun x ↦ mem_primalRegularDiamond_iff.mpr fun U hU hxU ↦ ?_
    have hUc_ne : Uᶜ ≠ Set.univ := fun heq ↦ by
      have hxUc : x ∈ Uᶜ := heq ▸ Set.mem_univ x
      exact hxUc hxU
    have hmem : Uᶜ ∈ (P : Set (Set X)) :=
      h ⟨isRegularClosed_compl_iff_isRegularOpen.mpr hU, Set.mem_singleton_iff.not.mpr hUc_ne⟩
    simpa using hmem

/-- Every proper regular closed subset of $X$ belongs to $\mathcal{P}$ if and only if
$A \subseteq A^{\diamond}_R$ for every regular open subset $A \subseteq X$. -/
theorem regularClosed_diff_subset_iff_forall_isRegularOpen_subset {P : Primal X} :
    {F : Set X | IsRegularClosed F} \ {Set.univ} ⊆ (P : Set (Set X)) ↔
      ∀ A : Set X, IsRegularOpen A → A ⊆ primalRegularDiamond P A := by
  constructor
  · intro h A hA
    have huniv : primalRegularDiamond P Set.univ = Set.univ :=
      primalRegularDiamond_univ_eq_univ_iff_regularClosed_diff_subset.mpr h
    have hinter := inter_primalRegularDiamond_subset_of_isDeltaOpen P hA.isDeltaOpen Set.univ
    rwa [huniv, Set.inter_univ] at hinter
  · intro h F ⟨hF, hF_ne⟩
    have hne : Fᶜ.Nonempty := Set.nonempty_compl.mpr (mt Set.mem_singleton_iff.mpr hF_ne)
    rcases hne with ⟨x, hxF⟩
    have hx : x ∈ primalRegularDiamond P Fᶜ :=
      h Fᶜ (isRegularOpen_compl_iff_isRegularClosed.mpr hF) hxF
    have hmem := mem_primalRegularDiamond_iff.mp hx Set.univ isRegularOpen_univ (Set.mem_univ x)
    simpa using hmem

/-- Equivalence between $X^{\diamond}_R = X$ and the inclusion $A \subseteq A^{\diamond}_R$ for all
regular open subsets $A \subseteq X$. -/
theorem primalRegularDiamond_univ_eq_univ_iff_forall_isRegularOpen_subset {P : Primal X} :
    primalRegularDiamond P Set.univ = Set.univ ↔
      ∀ A : Set X, IsRegularOpen A → A ⊆ primalRegularDiamond P A :=
  primalRegularDiamond_univ_eq_univ_iff_regularClosed_diff_subset.trans
    regularClosed_diff_subset_iff_forall_isRegularOpen_subset

/-- Three-way `List.TFAE` equivalence characterizing $X^{\diamond}_R = X$ via proper regular closed
subsets in $\mathcal{P}$ and extensivity $A \subseteq A^{\diamond}_R$ on regular open subsets. -/
theorem primalRegularDiamond_univ_eq_univ_tfae (P : Primal X) :
    List.TFAE
      [primalRegularDiamond P Set.univ = Set.univ,
        {F : Set X | IsRegularClosed F} \ {Set.univ} ⊆ (P : Set (Set X)),
        ∀ A : Set X, IsRegularOpen A → A ⊆ primalRegularDiamond P A] := by
  refine List.tfae_of_forall (b := primalRegularDiamond P Set.univ = Set.univ) ?_
  rintro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Iff.rfl
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact primalRegularDiamond_univ_eq_univ_iff_regularClosed_diff_subset.symm
    · rcases List.mem_singleton.mp hq with rfl
      exact primalRegularDiamond_univ_eq_univ_iff_forall_isRegularOpen_subset.symm

/-- If $A^{\diamond}_R$ is nonempty, then $A^c \in \mathcal{P}$. -/
theorem compl_mem_of_primalRegularDiamond_nonempty {P : Primal X} {A : Set X}
    (h : (primalRegularDiamond P A).Nonempty) : Aᶜ ∈ P := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology] at h
  exact @Primal.compl_mem_of_localFun_nonempty X deltaTopology P A h

/-- If $A^c \notin \mathcal{P}$, then $A^{\diamond}_R = \emptyset$. -/
theorem primalRegularDiamond_eq_empty_of_compl_notMem {P : Primal X} {A : Set X}
    (h : Aᶜ ∉ P) : primalRegularDiamond P A = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hne ↦ h (compl_mem_of_primalRegularDiamond_nonempty hne)

/-- Set-difference identity $A^{\diamond}_R \setminus B^{\diamond}_R =
(A \setminus B)^{\diamond}_R \setminus B^{\diamond}_R$. -/
theorem primalRegularDiamond_sdiff_eq (P : Primal X) (A B : Set X) :
    primalRegularDiamond P A \ primalRegularDiamond P B =
      primalRegularDiamond P (A \ B) \ primalRegularDiamond P B := by
  simp only [primalRegularDiamond_eq_localFun_deltaTopology]
  exact @Primal.localFun_sdiff_eq X deltaTopology P A B

/-- Primal-complement union invariance: if $B^c \notin \mathcal{P}$, then
$(A \cup B)^{\diamond}_R = A^{\diamond}_R$. -/
theorem primalRegularDiamond_union_of_compl_notMem (P : Primal X) (A : Set X) {B : Set X}
    (hB : Bᶜ ∉ P) : primalRegularDiamond P (A ∪ B) = primalRegularDiamond P A := by
  rw [primalRegularDiamond_union, primalRegularDiamond_eq_empty_of_compl_notMem hB,
    Set.union_empty]

/-- Primal-complement difference invariance: if $B^c \notin \mathcal{P}$, then
$(A \setminus B)^{\diamond}_R = A^{\diamond}_R$. -/
theorem primalRegularDiamond_sdiff_of_compl_notMem (P : Primal X) (A : Set X) {B : Set X}
    (hB : Bᶜ ∉ P) : primalRegularDiamond P (A \ B) = primalRegularDiamond P A := by
  have h := primalRegularDiamond_sdiff_eq P A B
  rwa [primalRegularDiamond_eq_empty_of_compl_notMem hB, Set.sdiff_empty, Set.sdiff_empty,
    eq_comm] at h

/-- Combined primal-complement invariance: if $B^c \notin \mathcal{P}$, then
$(A \cup B)^{\diamond}_R = A^{\diamond}_R = (A \setminus B)^{\diamond}_R$. -/
theorem primalRegularDiamond_union_eq_and_eq_sdiff_of_compl_notMem (P : Primal X)
    (A : Set X) {B : Set X} (hB : Bᶜ ∉ P) :
    primalRegularDiamond P (A ∪ B) = primalRegularDiamond P A ∧
      primalRegularDiamond P A = primalRegularDiamond P (A \ B) :=
  ⟨primalRegularDiamond_union_of_compl_notMem P A hB,
    (primalRegularDiamond_sdiff_of_compl_notMem P A hB).symm⟩

/-- For the bottom primal $\bot = \emptyset$, $A^{\diamond}_R(\bot) = \emptyset$. -/
@[simp]
theorem primalRegularDiamond_bot (A : Set X) :
    primalRegularDiamond (⊥ : Primal X) A = ∅ :=
  primalRegularDiamond_eq_empty_of_compl_notMem (Primal.notMem_bot Aᶜ)

/-- For the top primal $\top = \mathcal{P}(X) \setminus \{X\}$, $A^{\diamond}_R(\top)$ equals the
$\delta$-closure $\delta\text{-}\mathrm{cl}(A)$. -/
@[simp]
theorem primalRegularDiamond_top (A : Set X) :
    primalRegularDiamond (⊤ : Primal X) A = deltaClosure A := by
  rw [primalRegularDiamond_eq_localFun_deltaTopology,
    @Primal.localFun_top X deltaTopology A, closure_deltaTopology_eq]

end FundamentalProperties

end Papers.arxiv_2402_08572

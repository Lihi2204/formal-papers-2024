module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2411_04572.CompleteDigraphHomology
public import Papers.arxiv_2411_04572.DigraphHomotopy

/-!
# Digraph Contractibility, Deformation Retractions, Pseudo-Trees, and Benchmark Examples

Section 5.3 of Chaplin, Harrington, and Tillmann (`arXiv:2411.04572v1`, lines 1910–2347), comparing
`sysAllowed`-homotopy and `sysDFl`-homotopy across induced subgraphs, deformation retractions,
pseudo-trees, star-like digraphs, coned reciprocal edges, complete digraphs, and the compass
digraph under standard Lean axioms.

## Main declarations

- `pointWkDgr`, `pointTcDgr`, `IsAllowedContractible`, `IsDFlContractible`, `IsDigraphRetraction`,
  `IsAllowedDeformationRetraction`, `IsDFlDeformationRetraction`,
  `isAllowedDeformationRetraction_of_adjOrEq`, `isDFlDeformationRetraction_of_adj`.
- `ConesReciprocalEdge`, `retractVertexTo`, `isAllowedDeformationRetraction_retractVertexTo`,
  `isDFlDeformationRetraction_retractVertexTo`.
- `IsPseudoTree`, `natRayDigraph`, `not_isAllowedContractible_natRayDigraph`,
  `IsPseudoTree.euler_finrank`, `IsPseudoTree.isAllowedContractible`,
  `IsPseudoTree.isDFlContractible_iff_isOriented`.
- `IsStarCentre`, `IsStarLike`, `IsInverseStarCentre`, `IsInverseStarLike`,
  `isDFlContractible_of_isStarCentre`, `isDFlContractible_conedReciprocalDigraph`,
  `isAllowedContractible_completeDigraph`, `isDFlContractible_completeDigraph_iff`,
  `isAllowedContractible_compassDigraph`, `not_isDFlContractible_compassDigraph`.

## Source correspondence

- `ms.tex`, Section 5.3 (`sec:examples`, lines 1910–2347).
- Formalization note: Proposition 5.24 (`ms.tex` lines 2043–2067) omits finiteness of `V`,
  whereas Section 2.2 (`ms.tex` line 309) permits infinite digraphs; `natRayDigraph` is an infinite
  oriented pseudo-tree that is neither `sysAllowed`- nor `sysDFl`-contractible. Adding
  `[Finite V]` recovers the sharp valid theorem.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Limits

universe u v

/-! ### Induced subgraphs, point digraphs, contractibility, and deformation retractions -/

theorem isStrongDigraphMap_induce_val {V : Type u} (G : Digraph V) (A : Set V) :
    IsStrongDigraphMap (G.induce A) G Subtype.val := fun _ _ h ↦ Digraph.induce_adj.mp h
theorem isTriangleCollapsingDigraphMap_induce_val {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    (A : Set V) : IsTriangleCollapsingDigraphMap (G.induce A) G Subtype.val :=
  (isStrongDigraphMap_induce_val G A).isTriangleCollapsingDigraphMap hG
theorem isWeakDigraphMap_induce_val {V : Type u} (G : Digraph V) (A : Set V) :
    IsWeakDigraphMap (G.induce A) G Subtype.val :=
  (isStrongDigraphMap_induce_val G A).isWeakDigraphMap

/-- Bundled `WkDgr` object associated to an induced subgraph `G.induce A` of a loopless digraph. -/
@[expose] def induceWkDgr {V : Type u} {G : Digraph V} (hG : G.IsLoopless) (A : Set V) :
    WkDgr.{u} :=
  ⟨A, G.induce A, hG.induce A⟩
/-- Canonical `WkDgr` inclusion morphism from `induceWkDgr hG A` into `WkDgr.mk V G hG`. -/
@[expose] def induceWkIncl {V : Type u} {G : Digraph V} (hG : G.IsLoopless) (A : Set V) :
    induceWkDgr hG A ⟶ WkDgr.mk V G hG := ⟨Subtype.val, isWeakDigraphMap_induce_val G A⟩
/-- Bundled `TcDgr` object associated to an induced subgraph `G.induce A` of a loopless digraph. -/
@[expose] def induceTcDgr {V : Type u} {G : Digraph V} (hG : G.IsLoopless) (A : Set V) :
    TcDgr.{u} :=
  ⟨A, G.induce A, hG.induce A⟩
/-- Canonical `TcDgr` inclusion morphism from `induceTcDgr hG A` into `TcDgr.mk V G hG`. -/
@[expose] def induceTcIncl {V : Type u} {G : Digraph V} (hG : G.IsLoopless) (A : Set V) :
    induceTcDgr hG A ⟶ TcDgr.mk V G hG :=
  ⟨Subtype.val, isTriangleCollapsingDigraphMap_induce_val hG A⟩
/-- The one-vertex loopless digraph `{*}` in `WkDgr.{u}`. -/
@[expose] def pointWkDgr : WkDgr.{u} := ⟨ULift.{u} Unit, ⊥, fun _ h ↦ h⟩
/-- The one-vertex loopless digraph `{*}` in `TcDgr.{u}`. -/
@[expose] def pointTcDgr : TcDgr.{u} := ⟨ULift.{u} Unit, ⊥, fun _ h ↦ h⟩
@[simp] theorem tcDgrToWkDgr_obj_pointTcDgr :
    tcDgrToWkDgr.obj pointTcDgr.{u} = pointWkDgr.{u} := rfl

/-- A simple digraph `X : WkDgr` is `𝒜`-contractible if `X ≃_{sysAllowed} pointWkDgr`. -/
def IsAllowedContractible (X : WkDgr.{u}) : Prop := sysAllowed.ObjHomotopyEquiv X pointWkDgr.{u}
@[simp, grind =] theorem isAllowedContractible_iff {X : WkDgr.{u}} :
    IsAllowedContractible X ↔ sysAllowed.ObjHomotopyEquiv X pointWkDgr.{u} := .rfl
/-- A simple digraph `X : TcDgr` is `dFl`-contractible if `X ≃_{sysDFl} pointTcDgr`. -/
def IsDFlContractible (X : TcDgr.{u}) : Prop := sysDFl.ObjHomotopyEquiv X pointTcDgr.{u}
@[simp, grind =] theorem isDFlContractible_iff {X : TcDgr.{u}} :
    IsDFlContractible X ↔ sysDFl.ObjHomotopyEquiv X pointTcDgr.{u} := .rfl
theorem isAllowedContractible_pointWkDgr : IsAllowedContractible pointWkDgr.{u} := .refl _
theorem isDFlContractible_pointTcDgr : IsDFlContractible pointTcDgr.{u} := .refl _
theorem IsAllowedContractible.of_objHomotopyEquiv {X Y : WkDgr.{u}}
    (hXY : sysAllowed.ObjHomotopyEquiv X Y) (hY : IsAllowedContractible Y) :
    IsAllowedContractible X := isTransitive_sysAllowed.objHomotopyEquiv_trans hXY hY
theorem IsDFlContractible.of_objHomotopyEquiv {X Y : TcDgr.{u}}
    (hXY : sysDFl.ObjHomotopyEquiv X Y) (hY : IsDFlContractible Y) :
    IsDFlContractible X := isTransitive_sysDFl.objHomotopyEquiv_trans hXY hY
/-- Every `dFl`-contractible digraph is `𝒜`-contractible. -/
theorem IsDFlContractible.isAllowedContractible {X : TcDgr.{u}} (h : IsDFlContractible X) :
    IsAllowedContractible (tcDgrToWkDgr.obj X) := sysDFl_objHomotopyEquiv_imp_sysAllowed h

/-- Every nonempty subsingleton loopless digraph is `dFl`-contractible. -/
theorem isDFlContractible_of_subsingleton (X : TcDgr.{u}) [Nonempty X.V] [Subsingleton X.V] :
    IsDFlContractible X :=
  let v₀ : X.V := Classical.arbitrary X.V
  OneStepSystem.ObjHomotopyEquiv.of_iso
    { hom := ⟨fun _ ↦ ⟨()⟩, isTriangleCollapsingDigraphMap_const _ _ _⟩
      inv := ⟨fun _ ↦ v₀, isTriangleCollapsingDigraphMap_const _ _ _⟩
      hom_inv_id := TcDgr.Hom.ext (funext fun x ↦ Subsingleton.elim v₀ x)
      inv_hom_id := TcDgr.Hom.ext (funext fun ⟨()⟩ ↦ rfl) }
/-- Every nonempty subsingleton loopless digraph is `𝒜`-contractible. -/
theorem isAllowedContractible_of_subsingleton (X : WkDgr.{u}) [Nonempty X.V] [Subsingleton X.V] :
    IsAllowedContractible X :=
  (isDFlContractible_of_subsingleton ⟨X.V, X.digraph, X.isLoopless⟩).isAllowedContractible
theorem IsAllowedContractible.nonempty {X : WkDgr.{u}} (h : IsAllowedContractible X) :
    Nonempty X.V := let ⟨_, g, _, _⟩ := h; ⟨g.toFun ⟨()⟩⟩
theorem IsDFlContractible.nonempty {X : TcDgr.{u}} (h : IsDFlContractible X) : Nonempty X.V :=
  h.isAllowedContractible.nonempty

private lemma allowedPathComplex_bot_eq_dFl {V : Type u} :
    allowedPathComplex (⊥ : Digraph V) = (dFl (⊥ : Digraph V)).toPathComplex :=
  PathComplex.ext fun k p ↦ match k with
  | 0 => p.eq_singleton ▸
      ⟨fun _ ↦ singleton_mem_dFl _ _, fun _ ↦ singleton_mem_allowedPathComplex _ _⟩
  | _ + 1 => ⟨fun hp ↦ False.elim (hp 0), fun hp ↦ False.elim (hp.2 Fin.zero_lt_one)⟩

/-- Degree-`0` directed flag homology of a `dFl`-contractible digraph has dimension `1`. -/
theorem IsDFlContractible.finrank_homology_zero (𝔽 : Type v) [Field 𝔽] {X : TcDgr.{u}}
    (h : IsDFlContractible X) :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl X.digraph).toPathComplex).homology 0) = 1 := by
  obtain ⟨iso⟩ := sysDFl_homology_iso 𝔽 h 0; refine iso.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank 𝔽
    ((omegaChainComplex 𝔽 (dFl (⊥ : Digraph (ULift.{u} Unit))).toPathComplex).homology 0) = 1
  rw [finrank_dFl_homology_zero_bot 𝔽 (ULift.{u} Unit)]; simp
/-- Positive-degree directed flag homology of a `dFl`-contractible digraph vanishes. -/
theorem IsDFlContractible.isZero_homology_succ (𝔽 : Type v) [Field 𝔽] {X : TcDgr.{u}}
    (h : IsDFlContractible X) (k : ℕ) :
    IsZero ((omegaChainComplex 𝔽 (dFl X.digraph).toPathComplex).homology (k + 1)) :=
  let ⟨iso⟩ := sysDFl_homology_iso 𝔽 h (k + 1)
  (isZero_osc_homology_of_card_le 𝔽 (dFl (⊥ : Digraph (ULift.{u} Unit))) (by simp)).of_iso iso
/-- Degree-`0` allowed path homology of an `𝒜`-contractible digraph has dimension `1`. -/
theorem IsAllowedContractible.finrank_homology_zero (𝔽 : Type v) [Field 𝔽] {X : WkDgr.{u}}
    (h : IsAllowedContractible X) :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (allowedPathComplex X.digraph)).homology 0) = 1 := by
  obtain ⟨iso⟩ := sysAllowed_homology_iso 𝔽 h 0; refine iso.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank 𝔽
    ((omegaChainComplex 𝔽 (allowedPathComplex (⊥ : Digraph (ULift.{u} Unit)))).homology 0) = 1
  rw [allowedPathComplex_bot_eq_dFl, finrank_dFl_homology_zero_bot 𝔽 (ULift.{u} Unit)]; simp
/-- Positive-degree allowed path homology of an `𝒜`-contractible digraph vanishes. -/
theorem IsAllowedContractible.isZero_homology_succ (𝔽 : Type v) [Field 𝔽] {X : WkDgr.{u}}
    (h : IsAllowedContractible X) (k : ℕ) :
    IsZero ((omegaChainComplex 𝔽 (allowedPathComplex X.digraph)).homology (k + 1)) := by
  obtain ⟨iso⟩ := sysAllowed_homology_iso 𝔽 h (k + 1); refine IsZero.of_iso ?_ iso
  change IsZero
    ((omegaChainComplex 𝔽 (allowedPathComplex (⊥ : Digraph (ULift.{u} Unit)))).homology (k + 1))
  rw [allowedPathComplex_bot_eq_dFl]
  exact isZero_osc_homology_of_card_le 𝔽 (dFl (⊥ : Digraph (ULift.{u} Unit))) (by simp)

/-- A weak digraph map `r : V → A` onto `G.induce A` fixing every vertex of `A`. -/
@[expose] def IsDigraphRetraction {V : Type u} (G : Digraph V) (A : Set V) (r : V → A) : Prop :=
  IsWeakDigraphMap G (G.induce A) r ∧ ∀ a : A, r a.1 = a
@[grind =] theorem isDigraphRetraction_iff {V : Type u} {G : Digraph V} {A : Set V}
    {r : V → A} :
    IsDigraphRetraction G A r ↔ IsWeakDigraphMap G (G.induce A) r ∧ ∀ a : A, r a.1 = a := .rfl
/-- A retraction `r : V → A` whose composition with `A ↪ V` is `sysAllowed`-homotopic to `𝟙 G`. -/
def IsAllowedDeformationRetraction {V : Type u} {G : Digraph V} (hG : G.IsLoopless) (A : Set V)
    (r : V → A) : Prop :=
  ∃ hr : IsDigraphRetraction G A r,
    sysAllowed.Homotopic ((⟨r, hr.1⟩ : WkDgr.mk V G hG ⟶ induceWkDgr hG A) ≫ induceWkIncl hG A)
      (𝟙 (WkDgr.mk V G hG))
@[grind =] theorem isAllowedDeformationRetraction_iff {V : Type u} {G : Digraph V}
    {hG : G.IsLoopless} {A : Set V} {r : V → A} :
    IsAllowedDeformationRetraction hG A r ↔ ∃ hr : IsDigraphRetraction G A r,
      sysAllowed.Homotopic ((⟨r, hr.1⟩ : WkDgr.mk V G hG ⟶ induceWkDgr hG A) ≫ induceWkIncl hG A)
        (𝟙 (WkDgr.mk V G hG)) := .rfl
/-- A triangle-collapsing retraction `r : V → A` whose composition with `A ↪ V` is
`sysDFl`-homotopic to `𝟙 G`. -/
def IsDFlDeformationRetraction {V : Type u} {G : Digraph V} (hG : G.IsLoopless) (A : Set V)
    (r : V → A) : Prop :=
  ∃ hr : IsTriangleCollapsingDigraphMap G (G.induce A) r, (∀ a : A, r a.1 = a) ∧
    sysDFl.Homotopic ((⟨r, hr⟩ : TcDgr.mk V G hG ⟶ induceTcDgr hG A) ≫ induceTcIncl hG A)
      (𝟙 (TcDgr.mk V G hG))
@[grind =] theorem isDFlDeformationRetraction_iff {V : Type u} {G : Digraph V}
    {hG : G.IsLoopless} {A : Set V} {r : V → A} :
    IsDFlDeformationRetraction hG A r ↔ ∃ hr : IsTriangleCollapsingDigraphMap G (G.induce A) r,
      (∀ a : A, r a.1 = a) ∧ sysDFl.Homotopic
        ((⟨r, hr⟩ : TcDgr.mk V G hG ⟶ induceTcDgr hG A) ≫ induceTcIncl hG A)
        (𝟙 (TcDgr.mk V G hG)) := .rfl
/-- Every `dFl`-deformation retraction is also an `𝒜`-deformation retraction. -/
theorem IsDFlDeformationRetraction.isAllowedDeformationRetraction {V : Type u} {G : Digraph V}
    {hG : G.IsLoopless} {A : Set V} {r : V → A} (h : IsDFlDeformationRetraction hG A r) :
    IsAllowedDeformationRetraction hG A r :=
  let ⟨hr, hid, hhom⟩ := h; ⟨⟨hr.isWeakDigraphMap, hid⟩, sysDFl_homotopic_imp_sysAllowed hhom⟩
theorem IsAllowedDeformationRetraction.objHomotopyEquiv {V : Type u} {G : Digraph V}
    {hG : G.IsLoopless} {A : Set V} {r : V → A} (h : IsAllowedDeformationRetraction hG A r) :
    sysAllowed.ObjHomotopyEquiv (WkDgr.mk V G hG) (induceWkDgr hG A) := by
  obtain ⟨hr, hhom⟩ := h; refine ⟨⟨r, hr.1⟩, induceWkIncl hG A, hhom, ?_⟩
  rw [show induceWkIncl hG A ≫ (⟨r, hr.1⟩ : _ ⟶ induceWkDgr hG A) = 𝟙 _
    from WkDgr.Hom.ext (funext hr.2)]
theorem IsDFlDeformationRetraction.objHomotopyEquiv {V : Type u} {G : Digraph V}
    {hG : G.IsLoopless} {A : Set V} {r : V → A} (h : IsDFlDeformationRetraction hG A r) :
    sysDFl.ObjHomotopyEquiv (TcDgr.mk V G hG) (induceTcDgr hG A) := by
  obtain ⟨hr, hid, hhom⟩ := h; refine ⟨⟨r, hr⟩, induceTcIncl hG A, hhom, ?_⟩
  rw [show induceTcIncl hG A ≫ (⟨r, hr⟩ : _ ⟶ induceTcDgr hG A) = 𝟙 _
    from TcDgr.Hom.ext (funext hid)]
/-- Pointwise reflexive-adjacency criterion for `𝒜`-deformation retractions. -/
theorem isAllowedDeformationRetraction_of_adjOrEq {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    {A : Set V} {r : V → A} (hr : IsDigraphRetraction G A r)
    (hstep : (∀ x : V, adjOrEq G x (r x).1) ∨ (∀ x : V, adjOrEq G (r x).1 x)) :
    IsAllowedDeformationRetraction hG A r :=
  ⟨hr, hstep.elim (fun h ↦ (sysAllowed_oneStep_iff_forall_adjOrEq.mpr h).homotopic.symm)
    fun h ↦ (sysAllowed_oneStep_iff_forall_adjOrEq.mpr h).homotopic⟩
/-- Edge-preserving reflexive-adjacency criterion for `dFl`-deformation retractions. -/
theorem isDFlDeformationRetraction_of_adj {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    {A : Set V} {r : V → A} (hr : IsTriangleCollapsingDigraphMap G (G.induce A) r)
    (hid : ∀ a : A, r a.1 = a)
    (hstep :
      ((∀ x : V, adjOrEq G x (r x).1) ∧ (∀ x y : V, G.Adj x y → G.Adj x (r y).1)) ∨
        ((∀ x : V, adjOrEq G (r x).1 x) ∧ (∀ x y : V, G.Adj x y → G.Adj (r x).1 y))) :
    IsDFlDeformationRetraction hG A r := by
  refine ⟨hr, hid, ?_⟩; rcases hstep with ⟨hpt, hadj⟩ | ⟨hpt, hadj⟩
  · refine (sysDFl_oneStep_iff.mpr ⟨fun x y hxy ↦ hxy.elim (· ▸ hpt x) (.inr ∘ hadj x y),
      fun x y hxy heq ↦ ?_⟩).homotopic.symm
    change x = (r y).1 at heq; exact False.elim (hG x (heq ▸ hadj x y hxy))
  · refine (sysDFl_oneStep_iff.mpr ⟨fun x y hxy ↦ hxy.elim (· ▸ hpt x) (.inr ∘ hadj x y),
      fun x y hxy heq ↦ ?_⟩).homotopic
    change (r x).1 = y at heq; exact False.elim (hG y (heq ▸ hadj x y hxy))

/-! ### Coned reciprocal edges and single-vertex deformation retractions -/

/-- A vertex `w` cones `(v₀, v₁)` in `G` if `(w → v₀ ∧ w → v₁)` or `(v₀ → w ∧ v₁ → w)`. -/
def ConesReciprocalEdge {V : Type u} (G : Digraph V) (w v₀ v₁ : V) : Prop :=
  (G.Adj w v₀ ∧ G.Adj w v₁) ∨ (G.Adj v₀ w ∧ G.Adj v₁ w)
@[simp, grind =] theorem conesReciprocalEdge_iff {V : Type u} {G : Digraph V} {w v₀ v₁ : V} :
    ConesReciprocalEdge G w v₀ v₁ ↔ (G.Adj w v₀ ∧ G.Adj w v₁) ∨ (G.Adj v₀ w ∧ G.Adj v₁ w) := .rfl

/-- Single-vertex retraction `V → {a}ᶜ` sending `a ↦ b₀` and fixing every vertex `x ≠ a`. -/
@[expose] noncomputable def retractVertexTo {V : Type u} (a b₀ : V) (hb₀ : b₀ ≠ a) (x : V) :
    ({a}ᶜ : Set V) := by classical exact if hx : x = a then ⟨b₀, hb₀⟩ else ⟨x, hx⟩
lemma retractVertexTo_def {V : Type u} (a b₀ : V) (hb₀ : b₀ ≠ a) (x : V) :
    retractVertexTo a b₀ hb₀ x =
      by classical exact if hx : x = a then ⟨b₀, hb₀⟩ else ⟨x, hx⟩ := rfl
@[simp] theorem retractVertexTo_self {V : Type u} (a b₀ : V) (hb₀ : b₀ ≠ a) :
    retractVertexTo a b₀ hb₀ a = ⟨b₀, hb₀⟩ := by
  rw [retractVertexTo_def]; split_ifs with h; exacts [rfl, absurd rfl h]
@[simp] theorem retractVertexTo_of_ne {V : Type u} (a b₀ : V) (hb₀ : b₀ ≠ a) {x : V}
    (hx : x ≠ a) : retractVertexTo a b₀ hb₀ x = ⟨x, hx⟩ := by
  rw [retractVertexTo_def]; split_ifs with h; exacts [absurd h hx, rfl]
@[simp] theorem retractVertexTo_coe {V : Type u} (a b₀ : V) (hb₀ : b₀ ≠ a)
    (y : ({a}ᶜ : Set V)) : retractVertexTo a b₀ hb₀ y.1 = y := retractVertexTo_of_ne a b₀ hb₀ y.2

private lemma retractVertexTo_eq_cases {V : Type u} {a b₀ : V} (hb₀ : b₀ ≠ a) {v₀ v₂ : V}
    (hv02 : v₀ ≠ v₂) (heq : retractVertexTo a b₀ hb₀ v₀ = retractVertexTo a b₀ hb₀ v₂) :
    (v₀ = a ∧ v₂ = b₀) ∨ (v₀ = b₀ ∧ v₂ = a) := by
  have hval := congrArg Subtype.val heq; by_cases h0 : v₀ = a <;> by_cases h2 : v₂ = a
  · exact False.elim (hv02 (h0.trans h2.symm))
  · rw [h0, retractVertexTo_self, retractVertexTo_of_ne a b₀ hb₀ h2] at hval
    exact .inl ⟨h0, hval.symm⟩
  · rw [h2, retractVertexTo_of_ne a b₀ hb₀ h0, retractVertexTo_self] at hval
    exact .inr ⟨hval, h2⟩
  · rw [retractVertexTo_of_ne a b₀ hb₀ h0, retractVertexTo_of_ne a b₀ hb₀ h2] at hval
    exact False.elim (hv02 hval)

/-- When `b₀` dominates all other neighbours of `a`, `retractVertexTo a b₀` is a retraction. -/
theorem isDigraphRetraction_retractVertexTo {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    {a b₀ : V} (hb₀ : b₀ ≠ a) (hout : ∀ b : V, b ≠ a → b ≠ b₀ → G.Adj a b → G.Adj b₀ b)
    (hin : ∀ b : V, b ≠ a → b ≠ b₀ → G.Adj b a → G.Adj b b₀) :
    IsDigraphRetraction G {a}ᶜ (retractVertexTo a b₀ hb₀) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, retractVertexTo_coe a b₀ hb₀⟩; by_cases hx : x = a
  · subst hx; have hya : y ≠ x := (hG.ne_of_adj hxy).symm
    rw [retractVertexTo_self, retractVertexTo_of_ne x b₀ hb₀ hya]
    exact if hyb : y = b₀ then .inl (Subtype.ext hyb.symm)
      else .inr (Digraph.induce_adj.mpr (hout y hya hyb hxy))
  · by_cases hy : y = a
    · subst hy; rw [retractVertexTo_of_ne y b₀ hb₀ hx, retractVertexTo_self]
      exact if hxb : x = b₀ then .inl (Subtype.ext hxb)
        else .inr (Digraph.induce_adj.mpr (hin x hx hxb hxy))
    · rw [retractVertexTo_of_ne a b₀ hb₀ hx, retractVertexTo_of_ne a b₀ hb₀ hy]
      exact .inr (Digraph.induce_adj.mpr hxy)

/-- Retracting `a` onto an adjacent dominating neighbour `b₀` is an `𝒜`-deformation retraction. -/
theorem isAllowedDeformationRetraction_retractVertexTo {V : Type u} {G : Digraph V}
    (hG : G.IsLoopless) {a b₀ : V} (hadj : G.Adj a b₀ ∨ G.Adj b₀ a)
    (hout : ∀ b : V, b ≠ a → b ≠ b₀ → G.Adj a b → G.Adj b₀ b)
    (hin : ∀ b : V, b ≠ a → b ≠ b₀ → G.Adj b a → G.Adj b b₀) :
    IsAllowedDeformationRetraction hG {a}ᶜ
      (retractVertexTo a b₀ (hadj.elim (fun h ↦ (hG.ne_of_adj h).symm) hG.ne_of_adj)) := by
  classical
  let hb₀ : b₀ ≠ a := hadj.elim (fun h ↦ (hG.ne_of_adj h).symm) hG.ne_of_adj
  refine isAllowedDeformationRetraction_of_adjOrEq hG
    (isDigraphRetraction_retractVertexTo hG hb₀ hout hin) ?_
  rcases hadj with hab₀ | hb₀a
  · exact .inl fun x ↦ if hx : x = a then by subst hx; rw [retractVertexTo_self]; exact .inr hab₀
      else by rw [retractVertexTo_of_ne a b₀ hb₀ hx]; exact .inl rfl
  · exact .inr fun x ↦ if hx : x = a then by subst hx; rw [retractVertexTo_self]; exact .inr hb₀a
      else by rw [retractVertexTo_of_ne a b₀ hb₀ hx]; exact .inl rfl

/-- If `a` and `b₀` form no reciprocal edge and `a` cones no reciprocal edge `b₀ ↔ b`, then
`retractVertexTo a b₀` is a `dFl`-deformation retraction onto `G.induce {a}ᶜ`. -/
theorem isDFlDeformationRetraction_retractVertexTo {V : Type u} {G : Digraph V}
    (hG : G.IsLoopless) {a b₀ : V} (hadj : G.Adj a b₀ ∨ G.Adj b₀ a)
    (hout : ∀ b : V, b ≠ a → b ≠ b₀ → G.Adj a b → G.Adj b₀ b)
    (hin : ∀ b : V, b ≠ a → b ≠ b₀ → G.Adj b a → G.Adj b b₀) (hnorec : ¬ HasReciprocalEdge G a b₀)
    (hnocone :
      ¬ ∃ b : V, b ≠ a ∧ b ≠ b₀ ∧ HasReciprocalEdge G b₀ b ∧ ConesReciprocalEdge G a b₀ b) :
    IsDFlDeformationRetraction hG {a}ᶜ
      (retractVertexTo a b₀ (hadj.elim (fun h ↦ (hG.ne_of_adj h).symm) hG.ne_of_adj)) := by
  classical
  let hb₀ : b₀ ≠ a := hadj.elim (fun h ↦ (hG.ne_of_adj h).symm) hG.ne_of_adj
  have hret := isDigraphRetraction_retractVertexTo hG hb₀ hout hin
  have htc : IsTriangleCollapsingDigraphMap G (G.induce {a}ᶜ) (retractVertexTo a b₀ hb₀) := by
    refine ⟨hret.1, fun v₀ v₁ v₂ hp hr02 ↦ False.elim ?_⟩
    obtain ⟨hv01, hv02, hv12, hadj01, hadj02, hadj12⟩ := triple_mem_dFl_iff.mp hp
    rcases retractVertexTo_eq_cases hb₀ hv02 hr02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj.elim
        (fun hab₀ ↦ hnocone ⟨v₁, hv01.symm, hv12,
          ⟨hout v₁ hv01.symm hv12 hadj01, hadj12⟩, .inl ⟨hab₀, hadj01⟩⟩)
        fun hb₀a ↦ hnorec ⟨hadj02, hb₀a⟩
    · exact hadj.elim (fun hab₀ ↦ hnorec ⟨hab₀, hadj02⟩)
        fun hb₀a ↦ hnocone ⟨v₁, hv12, hv01.symm,
          ⟨hadj01, hin v₁ hv12 hv01.symm hadj12⟩, .inr ⟨hb₀a, hadj12⟩⟩
  refine isDFlDeformationRetraction_of_adj hG htc hret.2 ?_; rcases hadj with hab₀ | hb₀a
  · refine .inl ⟨fun x ↦ if hx : x = a then by subst hx; rw [retractVertexTo_self]; exact .inr hab₀
      else by rw [retractVertexTo_of_ne a b₀ hb₀ hx]; exact .inl rfl, fun x y hxy ↦ ?_⟩
    by_cases hy : y = a
    · subst hy; rw [retractVertexTo_self]
      exact hin x (hG.ne_of_adj hxy) (fun h ↦ hnorec ⟨hab₀, h ▸ hxy⟩) hxy
    · rw [retractVertexTo_of_ne a b₀ hb₀ hy]; exact hxy
  · refine .inr ⟨fun x ↦ if hx : x = a then by subst hx; rw [retractVertexTo_self]; exact .inr hb₀a
      else by rw [retractVertexTo_of_ne a b₀ hb₀ hx]; exact .inl rfl, fun x y hxy ↦ ?_⟩
    by_cases hx : x = a
    · subst hx; rw [retractVertexTo_self]
      exact hout y (hG.ne_of_adj hxy).symm (fun h ↦ hnorec ⟨h ▸ hxy, hb₀a⟩) hxy
    · rw [retractVertexTo_of_ne a b₀ hb₀ hx]; exact hxy

/-! ### Pseudo-trees, infinite-ray counterexample, and finite contractibility -/

/-- A simple digraph `G` is a pseudo-tree if it is loopless and its inclusive underlying undirected
simple graph is a tree. -/
@[expose] def IsPseudoTree {V : Type u} (G : Digraph V) : Prop :=
  G.IsLoopless ∧ G.toSimpleGraphInclusive.IsTree
@[simp, grind =] theorem isPseudoTree_iff {V : Type u} {G : Digraph V} :
    IsPseudoTree G ↔ G.IsLoopless ∧ G.toSimpleGraphInclusive.IsTree := .rfl

theorem IsPseudoTree.nonempty {V : Type u} {G : Digraph V} (hG : IsPseudoTree G) : Nonempty V :=
  hG.2.connected.nonempty
/-- Every pseudo-tree has a unique weakly connected component. -/
@[instance_reducible]
noncomputable def IsPseudoTree.uniqueWCC {V : Type u} {G : Digraph V} (hG : IsPseudoTree G) :
    Unique G.WCC :=
  let v₀ := Classical.choice hG.nonempty
  { default := G.toWCC v₀
    uniq := fun W ↦ let ⟨v, hv⟩ := G.toWCC_surjective W
      hv ▸ Digraph.toWCC_eq_iff_reachable.mpr (hG.2.connected v v₀) }

/-- A pseudo-tree contains no directed `3`-cliques (`2`-simplices in `dFl G`). -/
theorem IsPseudoTree.dFl_simplices_two_eq_empty {V : Type u} {G : Digraph V}
    (hG : IsPseudoTree G) : (dFl G).simplices 2 = ∅ := by
  ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro hp
  obtain ⟨huv, huw, hvw, hadj_uv, hadj_uw, hadj_vw⟩ := triple_mem_dFl_iff.mp (p.eq_triple ▸ hp)
  have huvT := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inl hadj_uv⟩
  have huwT := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huw, Or.inl hadj_uw⟩
  have hvwT := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hvw, Or.inl hadj_vw⟩
  have hp1 : (SimpleGraph.Walk.cons huwT .nil).IsPath := by simp [huw]
  have hp2 : (SimpleGraph.Walk.cons huvT (SimpleGraph.Walk.cons hvwT .nil)).IsPath := by
    simp [huv, huw, hvw]
  have heq := congrArg (fun q : G.toSimpleGraphInclusive.Path (p 0) (p 2) ↦ q.1.length)
    ((hG.2.isAcyclic.subsingleton_path (p 0) (p 2)).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  nomatch heq
/-- A pseudo-tree contains no `(k + 2)`-simplices in `dFl G` for any `k : ℕ`. -/
theorem IsPseudoTree.dFl_simplices_add_two_eq_empty {V : Type u} {G : Digraph V}
    (hG : IsPseudoTree G) (k : ℕ) : (dFl G).simplices (k + 2) = ∅ := by
  induction k with
  | zero => exact hG.dFl_simplices_two_eq_empty
  | succ _ ih =>
    ext p; simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hp ↦ Set.eq_empty_iff_forall_notMem.mp ih _ ((dFl G).deleteVertex_mem 0 hp)
/-- Every weak digraph map out of a pseudo-tree is automatically triangle-collapsing. -/
theorem IsPseudoTree.isTriangleCollapsingDigraphMap_iff_isWeakDigraphMap {V : Type u} {W : Type v}
    {G : Digraph V} (hG : IsPseudoTree G) (H : Digraph W) (f : V → W) :
    IsTriangleCollapsingDigraphMap G H f ↔ IsWeakDigraphMap G H f := by
  rw [isTriangleCollapsingDigraphMap_iff, hG.dFl_simplices_two_eq_empty]; simp

/-- Infinite oriented ray digraph `0 → 1 → 2 → ⋯` on `ULift.{u} ℕ`. -/
@[expose] def natRayDigraph : Digraph (ULift.{u} ℕ) where Adj x y := y.down = x.down + 1
lemma natRayDigraph_def :
    natRayDigraph.{u} = ⟨fun x y : ULift.{u} ℕ ↦ y.down = x.down + 1⟩ := rfl
@[simp, grind =] theorem natRayDigraph_adj {x y : ULift.{u} ℕ} :
    natRayDigraph.{u}.Adj x y ↔ y.down = x.down + 1 := .rfl
theorem isLoopless_natRayDigraph : natRayDigraph.{u}.IsLoopless :=
  fun _ hx ↦ by rw [natRayDigraph_adj] at hx; omega
theorem isOriented_natRayDigraph : natRayDigraph.{u}.IsOriented :=
  fun _ _ hxy hyx ↦ by rw [natRayDigraph_adj] at hxy hyx; omega

private lemma not_reachable_natRay_deleteEdge (m : ℕ) :
    ¬ (natRayDigraph.{u}.toSimpleGraphInclusive.deleteEdges
        {s(⟨m⟩, ⟨m + 1⟩)}).Reachable ⟨m⟩ ⟨m + 1⟩ := by
  let G' := natRayDigraph.{u}.toSimpleGraphInclusive.deleteEdges {s(⟨m⟩, ⟨m + 1⟩)}
  have hwalk : ∀ {a b : ULift.{u} ℕ}, G'.Walk a b → a.down ≤ m → b.down ≤ m := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a _ _ hac _ ih =>
      intro ha; refine ih ?_
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hac
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hac.1 with ⟨-, hstep | hstep⟩
      · rw [natRayDigraph_adj] at hstep
        have : a.down ≠ m := fun ham ↦
          hac.2 (.inl ⟨ULift.ext ham, ULift.ext (hstep.trans (congrArg (· + 1) ham))⟩)
        omega
      · rw [natRayDigraph_adj] at hstep; omega
  rintro ⟨p⟩; have := hwalk p le_rfl; dsimp at this; omega

/-- The infinite ray `natRayDigraph` is a pseudo-tree. -/
theorem isPseudoTree_natRayDigraph : IsPseudoTree natRayDigraph.{u} := by
  have hreach0 : ∀ n : ℕ, natRayDigraph.{u}.toSimpleGraphInclusive.Reachable ⟨0⟩ ⟨n⟩ := fun n ↦ by
    induction n with
    | zero => exact .refl _
    | succ m ih =>
      exact ih.trans (((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h ↦ Nat.succ_ne_self m (congrArg ULift.down h).symm, Or.inl rfl⟩).reachable)
  refine ⟨isLoopless_natRayDigraph,
    @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hreach0 x.down).symm.trans (hreach0 y.down)) ⟨⟨0⟩⟩,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun v w hvw ↦
      SimpleGraph.isBridge_iff.mpr ?_⟩
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp hvw).2 with h1 | h2
  · rw [natRayDigraph_adj] at h1; obtain rfl : w = ⟨v.down + 1⟩ := ULift.ext h1
    exact not_reachable_natRay_deleteEdge v.down
  · rw [natRayDigraph_adj] at h2; obtain rfl : v = ⟨w.down + 1⟩ := ULift.ext h2
    rw [Sym2.eq_swap]; exact fun hr ↦ not_reachable_natRay_deleteEdge w.down hr.symm

/-- The infinite pseudo-tree `natRayDigraph` is not `𝒜`-contractible. -/
theorem not_isAllowedContractible_natRayDigraph :
    ¬ IsAllowedContractible ⟨ULift.{u} ℕ, natRayDigraph.{u}, isLoopless_natRayDigraph⟩ := by
  let X : WkDgr.{u} := ⟨ULift.{u} ℕ, natRayDigraph.{u}, isLoopless_natRayDigraph⟩
  have hbound : ∀ {f g : X ⟶ X}, sysAllowed.Homotopic f g → ∃ B : ℕ, ∀ n : ℕ,
      (f.toFun ⟨n⟩).down ≤ (g.toFun ⟨n⟩).down + B ∧
        (g.toFun ⟨n⟩).down ≤ (f.toFun ⟨n⟩).down + B := by
    intro f g hfg; induction hfg with
    | rel _ _ hs =>
      refine ⟨1, fun n ↦ ?_⟩
      rcases sysAllowed_oneStep_iff_forall_adjOrEq.mp hs ⟨n⟩ with heq | hadj
      · rw [heq]; omega
      · rw [natRayDigraph_adj] at hadj; omega
    | refl => exact ⟨0, fun _ ↦ by omega⟩
    | symm _ _ _ ih => obtain ⟨B, hB⟩ := ih; exact ⟨B, fun n ↦ (hB n).symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨B₁, hB₁⟩ := ih₁; obtain ⟨B₂, hB₂⟩ := ih₂
      exact ⟨B₁ + B₂, fun n ↦ ⟨by have := (hB₁ n).1; have := (hB₂ n).1; omega,
        by have := (hB₁ n).2; have := (hB₂ n).2; omega⟩⟩
  rintro ⟨f, g, hfg, -⟩; obtain ⟨B, hB⟩ := hbound hfg; let c := (g.toFun ⟨()⟩).down
  have hc : ((f ≫ g).toFun ⟨c + B + 1⟩).down = c := by
    change (g.toFun (f.toFun ⟨c + B + 1⟩)).down = c
    rw [show f.toFun ⟨c + B + 1⟩ = ⟨()⟩ from rfl]
  have hle := (hB (c + B + 1)).2; rw [hc] at hle; change c + B + 1 ≤ c + B at hle; omega
/-- The infinite oriented pseudo-tree `natRayDigraph` is not `dFl`-contractible. -/
theorem not_isDFlContractible_natRayDigraph :
    ¬ IsDFlContractible ⟨ULift.{u} ℕ, natRayDigraph.{u}, isLoopless_natRayDigraph⟩ :=
  fun h ↦ not_isAllowedContractible_natRayDigraph h.isAllowedContractible

/-- Euler-characteristic identity `dim H_1(dFl G) - dim H_0(dFl G) = #E(G) - #V(G)` for a finite
pseudo-tree `G`. -/
theorem IsPseudoTree.euler_finrank (𝔽 : Type v) [Field 𝔽] {V : Type u} [Fintype V]
    {G : Digraph V} (hG : IsPseudoTree G) :
    (Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 1) : ℤ) -
        Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 0) =
      (G.arcCount : ℤ) - Fintype.card V := by
  classical
  have heuler := two_term_osc_euler_finrank 𝔽 (dFl G) hG.dFl_simplices_two_eq_empty
  have hc0 : Module.finrank 𝔽 (omegaSubmodule 𝔽 (dFl G).toPathComplex 0) = Fintype.card V := by
    rw [(oscOmegaEquiv 𝔽 (dFl G) 0).finrank_eq, Module.finrank_finsupp_self]
    exact Fintype.card_congr
      ⟨fun p ↦ p.1 0, fun v ↦ ⟨ElementaryPath.singleton v, singleton_mem_dFl G v⟩,
        fun p ↦ Subtype.ext p.1.eq_singleton.symm, fun _ ↦ rfl⟩
  have hc1 : Module.finrank 𝔽 (omegaSubmodule 𝔽 (dFl G).toPathComplex 1) = G.arcCount := by
    rw [(oscOmegaEquiv 𝔽 (dFl G) 1).finrank_eq, Module.finrank_finsupp_self, G.arcCount_eq_ncard,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      ⟨fun p ↦ ⟨(p.1 0, p.1 1), (pair_mem_dFl_iff_of_isLoopless hG.1).mp (p.1.eq_pair ▸ p.2)⟩,
        fun e ↦ ⟨ElementaryPath.pair e.1.1 e.1.2, (pair_mem_dFl_iff_of_isLoopless hG.1).mpr e.2⟩,
        fun p ↦ Subtype.ext p.1.eq_pair.symm, fun _ ↦ rfl⟩
  omega

/-- A finite non-oriented pseudo-tree satisfies `#V(G) ≤ #E(G)`. -/
theorem IsPseudoTree.card_le_arcCount_of_not_isOriented {V : Type u} [Fintype V] {G : Digraph V}
    (hG : IsPseudoTree G) (hnor : ¬ G.IsOriented) : Fintype.card V ≤ G.arcCount := by
  classical
  let T := G.toSimpleGraphInclusive
  have htree : T.edgeSet.ncard + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.2.ncard_edgeSet_add_one
  let φ : G.arcSet → T.edgeSet := fun a ↦
    ⟨s(a.1.1, a.1.2), (T.mem_edgeSet).mpr ⟨hG.1.ne_of_adj a.2, .inl a.2⟩⟩
  have hsurj : Function.Surjective φ := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    exact ((T.mem_edgeSet).mp he).2.elim (fun h ↦ ⟨⟨(u, v), h⟩, rfl⟩)
      fun h ↦ ⟨⟨(v, u), h⟩, Subtype.ext Sym2.eq_swap⟩
  have hnot_inj : ¬ Function.Injective φ := by
    rw [isOriented_iff_not_hasReciprocalEdge] at hnor; push Not at hnor
    obtain ⟨u, v, huv, hvu⟩ := hnor
    exact fun hinj ↦ hG.1.ne_of_adj huv (congrArg (fun x : G.arcSet ↦ x.1.1)
      (hinj (Subtype.ext Sym2.eq_swap : φ ⟨(u, v), huv⟩ = φ ⟨(v, u), hvu⟩)))
  have hle := Fintype.card_le_of_surjective φ hsurj
  have hne : Fintype.card G.arcSet ≠ Fintype.card T.edgeSet := fun heq ↦
    hnot_inj ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, heq⟩).1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at htree
  rw [G.arcCount_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; omega

private lemma toSimpleGraphInclusive_induce {V : Type u} (G : Digraph V) (A : Set V) :
    (G.induce A).toSimpleGraphInclusive = G.toSimpleGraphInclusive.induce A := by
  ext u v; simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.ext_iff]

private lemma pseudoTree_leaf_retraction {V : Type u} [Finite V] [Nontrivial V] {G : Digraph V}
    (hG : IsPseudoTree G) :
    ∃ (v : V) (r : V → ({v}ᶜ : Set V)), IsPseudoTree (G.induce ({v}ᶜ : Set V)) ∧
      IsAllowedDeformationRetraction hG.1 {v}ᶜ r ∧
      (G.IsOriented → IsDFlDeformationRetraction hG.1 {v}ᶜ r) := by
  cases nonempty_fintype V; classical
  let T := G.toSimpleGraphInclusive
  obtain ⟨v, hdeg⟩ := hG.2.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hw_fin⟩ := Finset.card_eq_one.mp (T.card_neighborFinset_eq_degree v ▸ hdeg)
  have hneigh : ∀ x : V, T.Adj v x ↔ x = w := fun x ↦ by
    simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp hw_fin x
  have hvw : G.Adj v w ∨ G.Adj w v := ((SimpleGraph.fromRel_adj _ _ _).mp ((hneigh w).mpr rfl)).2
  have hout : ∀ b : V, b ≠ v → b ≠ w → G.Adj v b → G.Adj w b := fun b _ hbw hvb ↦
    False.elim (hbw ((hneigh b).mp
      ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hG.1.ne_of_adj hvb, .inl hvb⟩)))
  have hin : ∀ b : V, b ≠ v → b ≠ w → G.Adj b v → G.Adj b w := fun b _ hbw hbv ↦
    False.elim (hbw ((hneigh b).mp
      ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨(hG.1.ne_of_adj hbv).symm, .inr hbv⟩)))
  exact ⟨v, _, ⟨hG.1.induce {v}ᶜ, toSimpleGraphInclusive_induce G {v}ᶜ ▸
      ⟨hG.2.connected.induce_compl_singleton_of_degree_eq_one hdeg, hG.2.isAcyclic.induce {v}ᶜ⟩⟩,
    isAllowedDeformationRetraction_retractVertexTo hG.1 hvw hout hin,
    fun hOr ↦ isDFlDeformationRetraction_retractVertexTo hG.1 hvw hout hin
      (isOriented_iff_not_hasReciprocalEdge.mp hOr v w)
      fun ⟨b, _, _, hrec, _⟩ ↦ isOriented_iff_not_hasReciprocalEdge.mp hOr w b hrec⟩

private lemma pseudoTree_contractible_aux {V : Type u} [Finite V] {G : Digraph V}
    (hG : IsPseudoTree G) :
    IsAllowedContractible ⟨V, G, hG.1⟩ ∧ (G.IsOriented → IsDFlContractible ⟨V, G, hG.1⟩) := by
  cases nonempty_fintype V
  suffices ∀ (n : ℕ) (W : Type u) [Fintype W] (H : Digraph W) (hH : IsPseudoTree H),
      Fintype.card W = n →
        IsAllowedContractible ⟨W, H, hH.1⟩ ∧ (H.IsOriented → IsDFlContractible ⟨W, H, hH.1⟩) from
    this (Fintype.card V) V G hG rfl
  intro n; induction n with
  | zero => intro W _ _ hH hc; have := hH.nonempty; exact absurd hc Fintype.card_ne_zero
  | succ m ih =>
    intro W _ H hH hc; by_cases hm : m = 0
    · subst hm; have := hH.nonempty
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)
      exact ⟨isAllowedContractible_of_subsingleton _, fun _ ↦ isDFlContractible_of_subsingleton _⟩
    · classical
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, _, hH', hdefA, hdefD⟩ := pseudoTree_leaf_retraction hH
      obtain ⟨ihA, ihD⟩ := ih ({v}ᶜ : Set W) (H.induce {v}ᶜ) hH'
        (by rw [Fintype.card_compl_set, hc]; simp)
      exact ⟨.of_objHomotopyEquiv hdefA.objHomotopyEquiv ihA,
        fun hOr ↦ .of_objHomotopyEquiv (hdefD hOr).objHomotopyEquiv (ihD (hOr.induce {v}ᶜ))⟩

/-- Every finite pseudo-tree is `𝒜`-contractible. -/
theorem IsPseudoTree.isAllowedContractible {V : Type u} [Finite V] {G : Digraph V}
    (hG : IsPseudoTree G) : IsAllowedContractible ⟨V, G, hG.1⟩ :=
  (pseudoTree_contractible_aux hG).1
/-- Every `dFl`-contractible pseudo-tree (finite or infinite) is oriented. -/
theorem IsPseudoTree.isOriented_of_isDFlContractible {V : Type u} {G : Digraph V}
    (hG : IsPseudoTree G) (h : IsDFlContractible ⟨V, G, hG.1⟩) : G.IsOriented := by
  by_contra hnor; rw [isOriented_iff_not_hasReciprocalEdge] at hnor; push Not at hnor
  obtain ⟨u, v, huv, hvu⟩ := hnor
  exact not_isZero_dFl_homology_one_of_reciprocal_of_simplices_two_eq_empty ℚ
    (hG.1.ne_of_adj huv) huv hvu hG.dFl_simplices_two_eq_empty (h.isZero_homology_succ ℚ 0)
/-- A finite pseudo-tree is `dFl`-contractible if and only if it is oriented. -/
theorem IsPseudoTree.isDFlContractible_iff_isOriented {V : Type u} [Finite V] {G : Digraph V}
    (hG : IsPseudoTree G) : IsDFlContractible ⟨V, G, hG.1⟩ ↔ G.IsOriented :=
  ⟨hG.isOriented_of_isDFlContractible, (pseudoTree_contractible_aux hG).2⟩

/-! ### Star-like digraphs, complete digraphs, and the compass digraph -/

/-- A vertex `v₀` is a star centre of `G` if `G.Adj v₀ v` holds for every `v ≠ v₀`. -/
def IsStarCentre {V : Type u} (G : Digraph V) (v₀ : V) : Prop := ∀ v : V, v ≠ v₀ → G.Adj v₀ v
@[grind =] theorem isStarCentre_iff {V : Type u} {G : Digraph V} {v₀ : V} :
    IsStarCentre G v₀ ↔ ∀ v : V, v ≠ v₀ → G.Adj v₀ v := .rfl
/-- A digraph `G` is star-like if it admits at least one star centre. -/
def IsStarLike {V : Type u} (G : Digraph V) : Prop := ∃ v₀ : V, IsStarCentre G v₀
@[grind =] theorem isStarLike_iff {V : Type u} {G : Digraph V} :
    IsStarLike G ↔ ∃ v₀ : V, IsStarCentre G v₀ := .rfl
/-- A vertex `v₀` is an inverted star centre of `G` if `G.Adj v v₀` holds for every `v ≠ v₀`. -/
def IsInverseStarCentre {V : Type u} (G : Digraph V) (v₀ : V) : Prop := ∀ v : V, v ≠ v₀ → G.Adj v v₀
@[grind =] theorem isInverseStarCentre_iff {V : Type u} {G : Digraph V} {v₀ : V} :
    IsInverseStarCentre G v₀ ↔ ∀ v : V, v ≠ v₀ → G.Adj v v₀ := .rfl
/-- A digraph `G` is inverse star-like if it admits at least one inverted star centre. -/
def IsInverseStarLike {V : Type u} (G : Digraph V) : Prop := ∃ v₀ : V, IsInverseStarCentre G v₀
@[grind =] theorem isInverseStarLike_iff {V : Type u} {G : Digraph V} :
    IsInverseStarLike G ↔ ∃ v₀ : V, IsInverseStarCentre G v₀ := .rfl
private lemma isDFlContractible_induce_singleton {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    (v₀ : V) : IsDFlContractible (induceTcDgr hG {v₀}) :=
  have : Unique (induceTcDgr hG {v₀}).V := Set.uniqueSingleton v₀
  isDFlContractible_of_subsingleton _

/-- Every star-like loopless digraph is `𝒜`-contractible. -/
theorem IsStarLike.isAllowedContractible {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    (h : IsStarLike G) : IsAllowedContractible ⟨V, G, hG⟩ :=
  let ⟨v₀, hv₀⟩ := h
  (isAllowedDeformationRetraction_of_adjOrEq hG (A := {v₀}) (r := fun _ ↦ ⟨v₀, rfl⟩)
    ⟨isWeakDigraphMap_const _ _ _, fun a ↦ Subtype.ext a.2.symm⟩
    (.inr fun x ↦ by classical exact if hx : x = v₀ then .inl hx.symm else .inr (hv₀ x hx))
  ).objHomotopyEquiv |> (IsAllowedContractible.of_objHomotopyEquiv ·
    (isDFlContractible_induce_singleton hG v₀).isAllowedContractible)
/-- Every inverse star-like loopless digraph is `𝒜`-contractible. -/
theorem IsInverseStarLike.isAllowedContractible {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    (h : IsInverseStarLike G) : IsAllowedContractible ⟨V, G, hG⟩ :=
  let ⟨v₀, hv₀⟩ := h
  (isAllowedDeformationRetraction_of_adjOrEq hG (A := {v₀}) (r := fun _ ↦ ⟨v₀, rfl⟩)
    ⟨isWeakDigraphMap_const _ _ _, fun a ↦ Subtype.ext a.2.symm⟩
    (.inl fun x ↦ by classical exact if hx : x = v₀ then .inl hx else .inr (hv₀ x hx))
  ).objHomotopyEquiv |> (IsAllowedContractible.of_objHomotopyEquiv ·
    (isDFlContractible_induce_singleton hG v₀).isAllowedContractible)
/-- A loopless digraph with a star centre involved in no reciprocal edges is `dFl`-contractible. -/
theorem isDFlContractible_of_isStarCentre {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    {v₀ : V} (hv₀ : IsStarCentre G v₀) (hnorec : ∀ v : V, ¬ HasReciprocalEdge G v₀ v) :
    IsDFlContractible ⟨V, G, hG⟩ :=
  (isDFlDeformationRetraction_of_adj hG (A := {v₀}) (r := fun _ ↦ ⟨v₀, rfl⟩)
    (isTriangleCollapsingDigraphMap_const _ _ _) (fun a ↦ Subtype.ext a.2.symm)
    (.inr ⟨fun x ↦ by classical exact if hx : x = v₀ then .inl hx.symm else .inr (hv₀ x hx),
      fun x y hxy ↦ hv₀ y fun hy0 ↦ by subst hy0; exact hnorec x ⟨hv₀ x (hG.ne_of_adj hxy), hxy⟩⟩)
  ).objHomotopyEquiv |> (IsDFlContractible.of_objHomotopyEquiv ·
    (isDFlContractible_induce_singleton hG v₀))
/-- A loopless digraph with an inverted star centre involved in no reciprocal edges is
`dFl`-contractible. -/
theorem isDFlContractible_of_isInverseStarCentre {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    {v₀ : V} (hv₀ : IsInverseStarCentre G v₀) (hnorec : ∀ v : V, ¬ HasReciprocalEdge G v₀ v) :
    IsDFlContractible ⟨V, G, hG⟩ :=
  (isDFlDeformationRetraction_of_adj hG (A := {v₀}) (r := fun _ ↦ ⟨v₀, rfl⟩)
    (isTriangleCollapsingDigraphMap_const _ _ _) (fun a ↦ Subtype.ext a.2.symm)
    (.inl ⟨fun x ↦ by classical exact if hx : x = v₀ then .inl hx else .inr (hv₀ x hx),
      fun x y hxy ↦ hv₀ x fun hx0 ↦ by
        subst hx0; exact hnorec y ⟨hxy, hv₀ y (hG.ne_of_adj hxy).symm⟩⟩)
  ).objHomotopyEquiv |> (IsDFlContractible.of_objHomotopyEquiv ·
    (isDFlContractible_induce_singleton hG v₀))
/-- `conedReciprocalDigraph` is `dFl`-contractible with star centre `0`. -/
theorem isDFlContractible_conedReciprocalDigraph :
    IsDFlContractible ⟨Fin 3, conedReciprocalDigraph, isLoopless_conedReciprocalDigraph⟩ := by
  refine isDFlContractible_of_isStarCentre isLoopless_conedReciprocalDigraph (v₀ := 0) ?_ ?_
  · intro v hv; fin_cases v <;> first | exact absurd rfl hv | decide
  · intro v; rw [hasReciprocalEdge_iff]; fin_cases v <;> decide
theorem isStarLike_completeDigraph (V : Type u) [Nonempty V] :
    IsStarLike (completeDigraph V) := ⟨Classical.arbitrary V, fun _ hv ↦ hv.symm⟩
/-- Every nonempty complete digraph is `𝒜`-contractible. -/
theorem isAllowedContractible_completeDigraph (V : Type u) [Nonempty V] :
    IsAllowedContractible ⟨V, completeDigraph V, isLoopless_completeDigraph V⟩ :=
  (isStarLike_completeDigraph V).isAllowedContractible (isLoopless_completeDigraph V)
/-- A finite nonempty complete digraph is `dFl`-contractible if and only if it has `1` vertex. -/
theorem isDFlContractible_completeDigraph_iff (V : Type u) [Fintype V] [Nonempty V] :
    IsDFlContractible ⟨V, completeDigraph V, isLoopless_completeDigraph V⟩ ↔
      Fintype.card V = 1 := by
  refine ⟨fun hcontr ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hne1; have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hn2 : 2 ≤ Fintype.card V := by omega
    set n := Fintype.card V; let e : V ≃ Fin n := Fintype.equivFin V
    have hf := (isStrongSimplicialMorphism_iff_isStrongPathMorphism.mp
      (IsStrongDigraphMap.isStrongSimplicialMorphism_dFl (isLoopless_completeDigraph (Fin n))
        (G := completeDigraph V) (f := e) fun _ _ h ↦ e.injective.ne h)).isWeakPathMorphism
    have hg := (isStrongSimplicialMorphism_iff_isStrongPathMorphism.mp
      (IsStrongDigraphMap.isStrongSimplicialMorphism_dFl (isLoopless_completeDigraph V)
        (G := completeDigraph (Fin n)) (f := e.symm)
        fun _ _ h ↦ e.symm.injective.ne h)).isWeakPathMorphism
    have hzV := hcontr.isZero_homology_succ ℚ (n - 2)
    refine not_isZero_dFl_completeDigraph_top_homology ℚ hn2 ?_
    rw [show n - 1 = (n - 2) + 1 by omega]; rw [isZero_omegaHomology_succ_iff] at hzV ⊢; intro z hz
    have hc₀ := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap ℚ hg (n - 2)) z
    obtain ⟨y, hy⟩ := hzV (LinearMap.mem_ker.mpr (by dsimp at hc₀; rw [hc₀, hz, map_zero]))
    refine ⟨omegaComponentMap ℚ hf (n - 2 + 2) y, ?_⟩
    have hc₁ := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap ℚ hf (n - 2 + 1)) y
    dsimp at hc₁; rw [hc₁, hy]; apply Subtype.ext
    have hcomp := LinearMap.congr_fun (regPushforward_comp ℚ e e.symm (n - 2 + 1)) z.1
    dsimp at hcomp; rw [coe_omegaComponentMap_apply, coe_omegaComponentMap_apply, hcomp,
      show (e : V → Fin n) ∘ e.symm = id from funext e.apply_symm_apply]
    exact regPushforward_id_apply_of_mem ℚ (allowedSubmodule_le_regPathSubmodule ℚ
      (dFl (completeDigraph (Fin n))).isRegular_toPathComplex _
      (omegaSubmodule_le_allowedSubmodule ℚ _ _ z.2))
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact isDFlContractible_of_subsingleton _

/-- The compass digraph is `𝒜`-contractible by retracting `N ↦ E` and `S ↦ E` onto `{E, W}`. -/
theorem isAllowedContractible_compassDigraph :
    IsAllowedContractible ⟨CompassVertex, compassDigraph, isLoopless_compassDigraph⟩ := by
  have hretN := isAllowedDeformationRetraction_retractVertexTo isLoopless_compassDigraph
    (a := CompassVertex.N) (b₀ := CompassVertex.E) (.inl (by decide))
    (fun b _ hbe hNb ↦ by cases b <;> simp_all) (fun b _ _ hbN ↦ by cases b <;> simp_all)
  let A₁ : Set CompassVertex := {CompassVertex.N}ᶜ; let hG₁ := isLoopless_compassDigraph.induce A₁
  let s₁ : A₁ := ⟨.S, by decide⟩; let e₁ : A₁ := ⟨.E, by decide⟩
  have hretS := isAllowedDeformationRetraction_retractVertexTo hG₁
    (a := s₁) (b₀ := e₁) (.inl (Digraph.induce_adj.mpr (by decide)))
    (fun ⟨b, hb⟩ _ hbe hSb ↦ by
      rw [Digraph.induce_adj] at hSb ⊢; cases b <;> simp_all [A₁, s₁, e₁, Subtype.ext_iff])
    (fun ⟨b, hb⟩ _ _ hbS ↦ by
      rw [Digraph.induce_adj] at hbS; cases b <;> simp_all [A₁, s₁, e₁, Subtype.ext_iff])
  have hEW : (compassDigraph.induce A₁).induce ({s₁}ᶜ : Set A₁) = completeDigraph _ := by
    ext ⟨⟨x, hxN⟩, hxS⟩ ⟨⟨y, hyN⟩, hyS⟩
    simp only [A₁, s₁, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff] at hxN hxS hyN hyS
    simp only [Digraph.induce_adj, completeDigraph_adj, ne_eq, Subtype.ext_iff]
    cases x <;> cases y <;> simp_all
  have : Nonempty ({s₁}ᶜ : Set A₁) := ⟨⟨e₁, by decide⟩⟩
  have hX₂ : induceWkDgr hG₁ {s₁}ᶜ =
      ⟨_, completeDigraph ({s₁}ᶜ : Set A₁), isLoopless_completeDigraph _⟩ := by
    simp [induceWkDgr, hEW]
  exact .of_objHomotopyEquiv hretN.objHomotopyEquiv
    (.of_objHomotopyEquiv hretS.objHomotopyEquiv (hX₂ ▸ isAllowedContractible_completeDigraph _))
/-- The compass digraph is not `dFl`-contractible since `dim H_2(dFl compassDigraph) = 1`. -/
theorem not_isDFlContractible_compassDigraph :
    ¬ IsDFlContractible ⟨CompassVertex, compassDigraph, isLoopless_compassDigraph⟩ := by
  intro hcontr; have hz := finrank_eq_zero_of_isZero ℚ (hcontr.isZero_homology_succ ℚ 1)
  rw [finrank_dFl_compassDigraph_homology ℚ 2] at hz; simp at hz

end Papers.arxiv_2411_04572

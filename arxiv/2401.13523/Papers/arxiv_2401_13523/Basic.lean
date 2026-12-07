module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristen Mazur, Angelica M. Osorno,
   Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro, "Uniquely
   compatible transfer systems for cyclic groups of order $p^rq^s$", arXiv:2401.13523,
   https://arxiv.org/abs/2401.13523v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Equivariant.TransferSystem

/-!
# Connected Components, Saturated Hulls, Compatible Pairs, and First Main Theorem

Foundational group-level definitions and theorems for `arXiv:2401.13523v2` (*Uniquely compatible
transfer systems for cyclic groups of order $p^r q^s$*), covering Section 2, the general
group-level results of Section 3,
and the first main theorem of the Introduction, proved under standard Lean axioms on the
canonical `AlgebraicTopology.TransferSystem` carrier.

## Main declarations

- `Papers.arxiv_2401_13523.UndirectedEdge`, `Papers.arxiv_2401_13523.SameComponent`,
  `Papers.arxiv_2401_13523.Component`, `Papers.arxiv_2401_13523.componentSet`,
  `Papers.arxiv_2401_13523.IsConnected`: connected components and connectivity of a
  $G$-transfer system.
- `Papers.arxiv_2401_13523.zigzag_span`, `Papers.arxiv_2401_13523.zigzag`: undirected paths
  of length at most two (and spans $A \leftarrow L \to B$) in a $G$-transfer system.
- `Papers.arxiv_2401_13523.sameComponent_iff_saturatedHull`,
  `Papers.arxiv_2401_13523.saturatedHull_rel_of_le_of_sameComponent`,
  `Papers.arxiv_2401_13523.saturatedHull_eq_top_iff_isConnected`: component preservation and
  componentwise completeness of the saturated hull, and characterization of
  $\mathrm{Hull}(T) = T_c$.
- `Papers.arxiv_2401_13523.isCompatiblePair_of_isSaturated`,
  `Papers.arxiv_2401_13523.isCompatiblePair_saturatedHull`,
  `Papers.arxiv_2401_13523.isCompatiblePair_top`,
  `Papers.arxiv_2401_13523.saturatedHull_le_of_isCompatiblePair`: compatibility of saturated
  extensions and minimality of $\mathrm{Hull}(T)$.
- `Papers.arxiv_2401_13523.IsLesserSimplyPaired`,
  `Papers.arxiv_2401_13523.isLesserSimplyPaired_of_isConnected`,
  `Papers.arxiv_2401_13523.saturatedHull_eq_top_iff_and_unique_compatible`: lesser simply
  paired transfer systems, connected sufficiency, and the first main theorem.

## Source correspondence

- Introduction, first `Theorem*` (`main.tex`, lines 340–342):
  `saturatedHull_eq_top_iff_and_unique_compatible`.
- Section 2,  (lines 388–397),  (lines 408–410),
  saturation (lines 557–588),  (lines 620–622): canonical upstream carriers
  `AlgebraicTopology.TransferSystem`, `(⊤ : TransferSystem G)`,
  `AlgebraicTopology.TransferSystem.IsSaturated`,
  `AlgebraicTopology.TransferSystem.isSaturated_top`,
  `AlgebraicTopology.TransferSystem.saturatedHull`.
- Section 2, Connected component definition (lines 481–483): `UndirectedEdge`, `SameComponent`,
  `componentSetoid`, `Component`, `componentMk`, `componentSet`, `IsConnected`.
- Section 2, Lemma  (lines 660–689): `zigzag_span`, `zigzag`.
- Section 2, Proposition  (lines 692–702):
  `sameComponent_iff_saturatedHull`, `saturatedHull_rel_of_le_of_sameComponent`.
- Section 2, Corollary  (lines 706–708):
  `saturatedHull_eq_top_iff_isConnected`.
- Section 3, Definition  (lines 850–856): canonical upstream predicate
  `AlgebraicTopology.TransferSystem.IsCompatiblePair`.
- Section 3, Proposition  (lines 957–963):
  `isCompatiblePair_of_isSaturated`.
- Section 3, Corollary  (lines 995–1001): `isCompatiblePair_saturatedHull`,
  `isCompatiblePair_top`.
- Section 3, Proposition  (lines 1014–1021):
  `saturatedHull_le_of_isCompatiblePair`.
- Section 3, Lesser Simply Paired definition (lines 1251–1253) and Theorem
   (lines 1333–1338): `IsLesserSimplyPaired`,
  `isLesserSimplyPaired_of_isConnected`, `isLesserSimplyPaired_of_natCard_component_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13523

open AlgebraicTopology

/-! ### 1. Connected Components, Zigzag Spans, and Saturated Hulls on `TransferSystem G` -/

section GroupTransferSystems

variable {G : Type*} [Group G]

/-- Two subgroups $A, B \le G$ are joined by an undirected edge in a $G$-transfer system $T$ if
either $A \to B$ or $B \to A$ lies in $T$. -/
def UndirectedEdge (T : TransferSystem G) (A B : Subgroup G) : Prop :=
  T.rel A B ∨ T.rel B A

theorem undirectedEdge_def (T : TransferSystem G) :
    UndirectedEdge T = fun A B ↦ T.rel A B ∨ T.rel B A := by rfl

@[simp]
theorem undirectedEdge_iff (T : TransferSystem G) {A B : Subgroup G} :
    UndirectedEdge T A B ↔ T.rel A B ∨ T.rel B A := by rfl

theorem UndirectedEdge.symm {T : TransferSystem G} {A B : Subgroup G}
    (h : UndirectedEdge T A B) : UndirectedEdge T B A :=
  Or.symm h

theorem undirectedEdge_refl (T : TransferSystem G) (A : Subgroup G) :
    UndirectedEdge T A A :=
  Or.inl (T.refl A)

/-- Two subgroups $A, B \le G$ lie in the same connected component of a $G$-transfer system $T$
if they are connected by a finite undirected path of edges in $T$. -/
def SameComponent (T : TransferSystem G) : Subgroup G → Subgroup G → Prop :=
  Relation.EqvGen (UndirectedEdge T)

theorem sameComponent_def (T : TransferSystem G) :
    SameComponent T = Relation.EqvGen (UndirectedEdge T) := by rfl

theorem SameComponent.refl (T : TransferSystem G) (A : Subgroup G) :
    SameComponent T A A :=
  Relation.EqvGen.refl A

theorem SameComponent.symm {T : TransferSystem G} {A B : Subgroup G}
    (h : SameComponent T A B) : SameComponent T B A :=
  Relation.EqvGen.symm A B h

theorem SameComponent.trans {T : TransferSystem G} {A B C : Subgroup G}
    (h₁ : SameComponent T A B) (h₂ : SameComponent T B C) : SameComponent T A C :=
  Relation.EqvGen.trans A B C h₁ h₂

theorem SameComponent.of_undirectedEdge {T : TransferSystem G} {A B : Subgroup G}
    (h : UndirectedEdge T A B) : SameComponent T A B :=
  Relation.EqvGen.rel A B h

theorem SameComponent.of_rel {T : TransferSystem G} {A B : Subgroup G}
    (h : T.rel A B) : SameComponent T A B :=
  Relation.EqvGen.rel A B (Or.inl h)

theorem SameComponent.of_rel_symm {T : TransferSystem G} {A B : Subgroup G}
    (h : T.rel B A) : SameComponent T A B :=
  Relation.EqvGen.rel A B (Or.inr h)

theorem SameComponent.mono {T T' : TransferSystem G} (hle : T ≤ T') {A B : Subgroup G}
    (h : SameComponent T A B) : SameComponent T' A B := by
  induction h with
  | rel x y hxy =>
    exact Relation.EqvGen.rel x y (hxy.imp (T.rel_mono hle) (T.rel_mono hle))
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂

/-- Every cospan $A \to C \leftarrow B$ in a $G$-transfer system $T$ restricts to the span
$A \leftarrow A \cap B \to B$. -/
theorem span_of_cospan (T : TransferSystem G) {A B C : Subgroup G}
    (hAC : T.rel A C) (hBC : T.rel B C) :
    T.rel (A ⊓ B) A ∧ T.rel (A ⊓ B) B := by
  have hAB_B : T.rel (A ⊓ B) B := T.res_of_le (T.le_of_rel hBC) hAC
  have hBA_A : T.rel (B ⊓ A) A := T.res_of_le (T.le_of_rel hAC) hBC
  rw [inf_comm] at hBA_A
  exact ⟨hBA_A, hAB_B⟩

/-- Two subgroups in the same connected component of a $G$-transfer system $T$ are joined by a
directed span $A \leftarrow L \to B$ of length at most two in $T$. -/
theorem zigzag_span (T : TransferSystem G) {A B : Subgroup G}
    (h : SameComponent T A B) : ∃ L : Subgroup G, T.rel L A ∧ T.rel L B := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h | h
    · exact ⟨x, T.refl x, h⟩
    · exact ⟨y, h, T.refl y⟩
  | refl x => exact ⟨x, T.refl x, T.refl x⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨L, h₁, h₂⟩
    exact ⟨L, h₂, h₁⟩
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hL₁x, hL₁y⟩
    rcases ih₂ with ⟨L₂, hL₂y, hL₂z⟩
    rcases span_of_cospan T hL₁y hL₂y with ⟨h₁, h₂⟩
    exact ⟨L₁ ⊓ L₂, T.trans h₁ hL₁x, T.trans h₂ hL₂z⟩

/-- Two subgroups lie in the same connected component of $T$ if and only if they are joined by a
span $A \leftarrow L \to B$ in $T$. -/
theorem sameComponent_iff_exists_span (T : TransferSystem G) {A B : Subgroup G} :
    SameComponent T A B ↔ ∃ L : Subgroup G, T.rel L A ∧ T.rel L B :=
  ⟨zigzag_span T, fun ⟨_, hLA, hLB⟩ ↦ (SameComponent.of_rel_symm hLA).trans
    (SameComponent.of_rel hLB)⟩

/-- If two subgroups lie in the same connected component of a $G$-transfer system $T$, then there
is an undirected path of length at most two between them in $T$. -/
theorem zigzag (T : TransferSystem G) {A B : Subgroup G}
    (h : SameComponent T A B) :
    ∃ L : Subgroup G, UndirectedEdge T A L ∧ UndirectedEdge T L B := by
  rcases zigzag_span T h with ⟨L, hLA, hLB⟩
  exact ⟨L, Or.inr hLA, Or.inl hLB⟩

/-- The equivalence relation on `Subgroup G` partitioning subgroups into connected components of
a $G$-transfer system $T$. -/
def componentSetoid (T : TransferSystem G) : Setoid (Subgroup G) where
  r := SameComponent T
  iseqv := ⟨SameComponent.refl T, SameComponent.symm, SameComponent.trans⟩

/-- The type of connected components of a $G$-transfer system $T$. -/
def Component (T : TransferSystem G) : Type _ :=
  Quotient (componentSetoid T)

instance instNonemptyComponent (T : TransferSystem G) : Nonempty (Component T) :=
  ⟨Quotient.mk (componentSetoid T) ⊥⟩

instance instFiniteComponent [Finite G] (T : TransferSystem G) : Finite (Component T) := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Quotient.finite (componentSetoid T)

/-- The connected component of $T$ containing a subgroup $H \le G$. -/
def componentMk (T : TransferSystem G) (H : Subgroup G) : Component T :=
  Quotient.mk (componentSetoid T) H

@[simp]
theorem componentMk_eq_iff (T : TransferSystem G) {K H : Subgroup G} :
    componentMk T K = componentMk T H ↔ SameComponent T K H :=
  Quotient.eq

theorem componentMk_surjective (T : TransferSystem G) :
    Function.Surjective (componentMk T) :=
  Quotient.mk_surjective

/-- Eliminator lifting a component-invariant function on `Subgroup G` to `Component T`. -/
def Component.lift {α : Sort*} (T : TransferSystem G) (f : Subgroup G → α)
    (hf : ∀ K H, SameComponent T K H → f K = f H) : Component T → α :=
  Quotient.lift f hf

@[simp]
theorem Component.lift_mk {α : Sort*} (T : TransferSystem G) (f : Subgroup G → α)
    (hf : ∀ K H, SameComponent T K H → f K = f H) (H : Subgroup G) :
    Component.lift T f hf (componentMk T H) = f H := by
  rfl

theorem Component.ind (T : TransferSystem G) {p : Component T → Prop}
    (h : ∀ H : Subgroup G, p (componentMk T H)) (c : Component T) : p c :=
  Quotient.ind h c

/-- The underlying set of subgroups in the connected component of $H$ in $T$. -/
def componentSet (T : TransferSystem G) (H : Subgroup G) : Set (Subgroup G) :=
  {K : Subgroup G | SameComponent T H K}

theorem componentSet_def (T : TransferSystem G) (H : Subgroup G) :
    componentSet T H = {K : Subgroup G | SameComponent T H K} := by rfl

@[simp]
theorem mem_componentSet_iff (T : TransferSystem G) {H K : Subgroup G} :
    K ∈ componentSet T H ↔ SameComponent T H K := by rfl

theorem self_mem_componentSet (T : TransferSystem G) (H : Subgroup G) :
    H ∈ componentSet T H :=
  SameComponent.refl T H

theorem componentSet_eq_iff (T : TransferSystem G) {K H : Subgroup G} :
    componentSet T K = componentSet T H ↔ SameComponent T K H := by
  constructor
  · intro h
    have hK : K ∈ componentSet T H := h ▸ self_mem_componentSet T K
    exact hK.symm
  · intro h
    ext M
    exact ⟨h.symm.trans, h.trans⟩

/-- A $G$-transfer system $T$ is connected if every pair of subgroups lies in the same connected
component of $T$. -/
def IsConnected (T : TransferSystem G) : Prop :=
  ∀ K H : Subgroup G, SameComponent T K H

theorem isConnected_def (T : TransferSystem G) :
    IsConnected T ↔ ∀ K H : Subgroup G, SameComponent T K H := by rfl

theorem isConnected_iff_subsingleton_component (T : TransferSystem G) :
    IsConnected T ↔ Subsingleton (Component T) := by
  constructor
  · intro h
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    rcases componentMk_surjective T c₁ with ⟨K, rfl⟩
    rcases componentMk_surjective T c₂ with ⟨H, rfl⟩
    exact (componentMk_eq_iff T).mpr (h K H)
  · intro h K H
    exact (componentMk_eq_iff T).mp (Subsingleton.elim _ _)

theorem isConnected_iff_natCard_component_eq_one (T : TransferSystem G) :
    IsConnected T ↔ Nat.card (Component T) = 1 := by
  rw [isConnected_iff_subsingleton_component, Nat.card_eq_one_iff_unique]
  exact ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨h, _⟩ ↦ h⟩

theorem isConnected_iff_componentSet_bot_eq_univ (T : TransferSystem G) :
    IsConnected T ↔ componentSet T ⊥ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  exact ⟨fun h H ↦ h ⊥ H, fun h K H ↦ (h K).symm.trans (h H)⟩

@[simp]
theorem isConnected_top : IsConnected (⊤ : TransferSystem G) := fun K H ↦ by
  have hK : (⊤ : TransferSystem G).rel ⊥ K := by simp
  have hH : (⊤ : TransferSystem G).rel ⊥ H := by simp
  exact (SameComponent.of_rel_symm hK).trans (SameComponent.of_rel hH)

/-- Two subgroups lie in the same connected component of $T$ if and only if they lie in the same
connected component of the saturated hull $\mathrm{Hull}(T)$. -/
theorem sameComponent_iff_saturatedHull (T : TransferSystem G) (K H : Subgroup G) :
    SameComponent T K H ↔ SameComponent T.saturatedHull K H := by
  refine ⟨SameComponent.mono T.le_saturatedHull, fun h ↦ ?_⟩
  induction h with
  | rel x y hxy =>
    have aux : ∀ {A B : Subgroup G}, T.saturatedHull.rel A B → SameComponent T A B := by
      intro A B hAB
      rw [TransferSystem.saturatedHull_rel_iff] at hAB
      rcases hAB with ⟨hAB_le, L, hLA, hLB⟩
      have hLK : T.rel L A := T.rel_of_le_of_rel hLA hAB_le hLB
      exact (SameComponent.of_rel_symm hLK).trans (SameComponent.of_rel hLB)
    exact hxy.elim aux fun hyx ↦ (aux hyx).symm
  | refl x => exact SameComponent.refl T x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If $K \le H$ lie in the same connected component of a $G$-transfer system $T$, then the
saturated hull $\mathrm{Hull}(T)$ contains the edge $K \to H$. -/
theorem saturatedHull_rel_of_le_of_sameComponent (T : TransferSystem G) {K H : Subgroup G}
    (hle : K ≤ H) (hcomp : SameComponent T K H) : T.saturatedHull.rel K H := by
  rcases zigzag_span T hcomp with ⟨L, hLK, hLH⟩
  exact T.saturatedHull_rel_iff.mpr ⟨hle, L, T.le_of_rel hLK, hLH⟩

/-- Canonical bijection between the connected components of $T$ and those of $\mathrm{Hull}(T)$. -/
def componentEquivSaturatedHull (T : TransferSystem G) :
    Component T ≃ Component T.saturatedHull where
  toFun := Quotient.lift (componentMk T.saturatedHull) fun _ _ h ↦
    (componentMk_eq_iff T.saturatedHull).mpr ((sameComponent_iff_saturatedHull T _ _).mp h)
  invFun := Quotient.lift (componentMk T) fun _ _ h ↦
    (componentMk_eq_iff T).mpr ((sameComponent_iff_saturatedHull T _ _).mpr h)
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl

@[simp]
theorem natCard_component_saturatedHull (T : TransferSystem G) :
    Nat.card (Component T.saturatedHull) = Nat.card (Component T) :=
  Nat.card_congr (componentEquivSaturatedHull T).symm

@[simp]
theorem isConnected_saturatedHull_iff (T : TransferSystem G) :
    IsConnected T.saturatedHull ↔ IsConnected T := by
  simp only [isConnected_def, ← sameComponent_iff_saturatedHull]

/-- For any $G$-transfer system $T$, $\mathrm{Hull}(T) = T_c$ if and only if $T$ is connected. -/
theorem saturatedHull_eq_top_iff_isConnected (T : TransferSystem G) :
    T.saturatedHull = ⊤ ↔ IsConnected T := by
  constructor
  · intro h
    rw [← isConnected_saturatedHull_iff, h]
    exact isConnected_top
  · intro h
    ext K H
    rw [TransferSystem.top_rel_iff]
    exact ⟨T.saturatedHull.le_of_rel,
      fun hle ↦ saturatedHull_rel_of_le_of_sameComponent T hle (h K H)⟩

/-! ### 2. Compatible Pairs, Lesser Simply Paired Systems, and First Main Theorem -/

/-- Every saturated $G$-transfer system $T'$ containing $T$ forms a compatible pair $(T, T')$. -/
theorem isCompatiblePair_of_isSaturated {T T' : TransferSystem G}
    (hT' : T'.IsSaturated) (hle : T ≤ T') : T.IsCompatiblePair T' := by
  rw [TransferSystem.isCompatiblePair_iff]
  refine ⟨hle, fun A B C hBA hCA hTBA hT'BCB ↦ ?_⟩
  have hT'BA : T'.rel B A := T.rel_mono hle hTBA
  have hT'BCA : T'.rel (B ⊓ C) A := T'.trans hT'BCB hT'BA
  exact (T'.isSaturated_iff.mp hT') inf_le_right hCA hT'BCA

/-- For every $G$-transfer system $T$, $(T, \mathrm{Hull}(T))$ is a compatible pair. -/
theorem isCompatiblePair_saturatedHull (T : TransferSystem G) :
    T.IsCompatiblePair T.saturatedHull :=
  isCompatiblePair_of_isSaturated T.isSaturated_saturatedHull T.le_saturatedHull

/-- For every $G$-transfer system $T$, $(T, T_c)$ is a compatible pair. -/
theorem isCompatiblePair_top (T : TransferSystem G) :
    T.IsCompatiblePair ⊤ :=
  isCompatiblePair_of_isSaturated TransferSystem.isSaturated_top le_top

/-- If $(T, T')$ is a compatible pair of $G$-transfer systems, then $\mathrm{Hull}(T) \le T'$. -/
theorem saturatedHull_le_of_isCompatiblePair {T T' : TransferSystem G}
    (h : T.IsCompatiblePair T') : T.saturatedHull ≤ T' :=
  h.saturatedHull_le

/-- A $G$-transfer system $T$ is *lesser simply paired* if, for every $G$-transfer system $T'$
containing $T$, $(T, T')$ is a compatible pair if and only if $T' = \mathrm{Hull}(T)$ or
$T' = T_c$. -/
def IsLesserSimplyPaired (T : TransferSystem G) : Prop :=
  ∀ T' : TransferSystem G, T ≤ T' → (T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤)

theorem isLesserSimplyPaired_def (T : TransferSystem G) :
    IsLesserSimplyPaired T ↔
      ∀ T' : TransferSystem G, T ≤ T' →
        (T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤) := by
  rfl

theorem isLesserSimplyPaired_iff (T : TransferSystem G) :
    IsLesserSimplyPaired T ↔
      ∀ T' : TransferSystem G, T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤ := by
  constructor
  · intro h T'
    constructor
    · intro hcompat
      exact (h T' hcompat.le).mp hcompat
    · rintro (rfl | rfl)
      · exact isCompatiblePair_saturatedHull T
      · exact isCompatiblePair_top T
  · intro h T' _
    exact h T'

/-- Every connected $G$-transfer system is lesser simply paired. -/
theorem isLesserSimplyPaired_of_isConnected {T : TransferSystem G}
    (h : IsConnected T) : IsLesserSimplyPaired T := by
  rw [isLesserSimplyPaired_iff]
  have hhull : T.saturatedHull = ⊤ := (saturatedHull_eq_top_iff_isConnected T).mpr h
  intro T'
  constructor
  · intro hcompat
    right
    exact top_unique (hhull ▸ hcompat.saturatedHull_le)
  · rintro (rfl | rfl)
    · exact isCompatiblePair_saturatedHull T
    · exact isCompatiblePair_top T

/-- If a $G$-transfer system $T$ has exactly one connected component, then $T$ is lesser simply
paired. -/
theorem isLesserSimplyPaired_of_natCard_component_eq_one {T : TransferSystem G}
    (h : Nat.card (Component T) = 1) : IsLesserSimplyPaired T :=
  isLesserSimplyPaired_of_isConnected ((isConnected_iff_natCard_component_eq_one T).mpr h)

/-- First main theorem: for any group $G$ and $G$-transfer system $T$, $\mathrm{Hull}(T) = T_c$ if
and only if $T$ is connected, and in this case $T$ is the multiplicative part of a unique
compatible pair (namely $(T, T_c)$). -/
theorem saturatedHull_eq_top_iff_and_unique_compatible (T : TransferSystem G) :
    (T.saturatedHull = ⊤ ↔ IsConnected T) ∧
      (IsConnected T → ∃! T' : TransferSystem G, T.IsCompatiblePair T') := by
  refine ⟨saturatedHull_eq_top_iff_isConnected T, fun hconn ↦ ?_⟩
  have hhull : T.saturatedHull = ⊤ := (saturatedHull_eq_top_iff_isConnected T).mpr hconn
  refine ⟨⊤, isCompatiblePair_top T, fun T' hcompat ↦ ?_⟩
  exact top_unique (hhull ▸ hcompat.saturatedHull_le)

end GroupTransferSystems

end Papers.arxiv_2401_13523

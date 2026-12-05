module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristen Mazur, Angelica M. Osorno,
   Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro, "Uniquely
   compatible transfer systems for cyclic groups of order $p^rq^s$", arXiv:2401.13523,
   https://arxiv.org/abs/2401.13523v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13523.Basic
public import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice

/-!
# Lattice and Grid Transfer Systems and Canonical Subgroup-Lattice Bridges

Coordinate $C_{p^r q^s}$-transfer systems on `Fin (r + 1) × Fin (s + 1)`, connected-component and
lesser-simply-paired invariance across order isomorphisms of `LatticeTransferSystem`, and
canonical bridges between `TransferSystem G` (for cyclic groups of order $p^r q^s$ or $p^n$) and
grid/chain transfer systems for `arXiv:2401.13523v1`.

## Main declarations

- `Papers.arxiv_2401_13523.LatticeSameComponent`,
  `Papers.arxiv_2401_13523.LatticeComponent`,
  `Papers.arxiv_2401_13523.LatticeIsConnected`,
  `Papers.arxiv_2401_13523.LatticeIsLesserSimplyPaired`: connected components and lesser simply
  paired predicate on `LatticeTransferSystem L`, with zigzag spans, hull completeness, and
  order-isomorphism invariance.
- `Papers.arxiv_2401_13523.GridTransferSystem`,
  `Papers.arxiv_2401_13523.grid_res_coord`,
  `Papers.arxiv_2401_13523.gridComponent`,
  `Papers.arxiv_2401_13523.gridZeroComponent`,
  `Papers.arxiv_2401_13523.gridTopComponent`: coordinate $C_{p^r q^s}$-transfer systems and
  component notation $[(i, j)]_T$, $[(0, 0)]_T$, $[(r, s)]_T$.
- `Papers.arxiv_2401_13523.transferSystemOrderIsoGrid`,
  `Papers.arxiv_2401_13523.transferSystemOrderIsoChain`: canonical subgroup-lattice order
  isomorphisms for cyclic groups of order $p^r q^s$ and $p^n$, preserving component counts,
  connectivity, saturated hulls, compatible pairs, and the lesser simply paired property.

## Source correspondence

- Section 2, Definition  (`main.tex`,
  lines 770–779): `GridTransferSystem`, `grid_res_coord`, `transferSystemOrderIsoGrid`.
- Section 2, Notation  (lines 820–822): `gridComponent`,
  `gridZeroComponent`, `gridTopComponent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13523

open AlgebraicTopology

/-! ### 1. Connected Components and Lesser Simply Paired API on `LatticeTransferSystem` -/

section LatticeTransferSystems

variable {L L' : Type*} [SemilatticeInf L] [SemilatticeInf L']

/-- Undirected edge relation on a lattice transfer system $T$. -/
def LatticeUndirectedEdge (T : LatticeTransferSystem L) (x y : L) : Prop :=
  T.rel x y ∨ T.rel y x

@[simp]
theorem latticeUndirectedEdge_iff (T : LatticeTransferSystem L) {x y : L} :
    LatticeUndirectedEdge T x y ↔ T.rel x y ∨ T.rel y x := by rfl

/-- Connected-component relation on a lattice transfer system $T$. -/
def LatticeSameComponent (T : LatticeTransferSystem L) : L → L → Prop :=
  Relation.EqvGen (LatticeUndirectedEdge T)

theorem LatticeSameComponent.refl (T : LatticeTransferSystem L) (x : L) :
    LatticeSameComponent T x x :=
  Relation.EqvGen.refl x

theorem LatticeSameComponent.symm {T : LatticeTransferSystem L} {x y : L}
    (h : LatticeSameComponent T x y) : LatticeSameComponent T y x :=
  Relation.EqvGen.symm x y h

theorem LatticeSameComponent.trans {T : LatticeTransferSystem L} {x y z : L}
    (h₁ : LatticeSameComponent T x y) (h₂ : LatticeSameComponent T y z) :
    LatticeSameComponent T x z :=
  Relation.EqvGen.trans x y z h₁ h₂

theorem LatticeSameComponent.of_rel {T : LatticeTransferSystem L} {x y : L}
    (h : T.rel x y) : LatticeSameComponent T x y :=
  Relation.EqvGen.rel x y (Or.inl h)

theorem LatticeSameComponent.of_rel_symm {T : LatticeTransferSystem L} {x y : L}
    (h : T.rel y x) : LatticeSameComponent T x y :=
  Relation.EqvGen.rel x y (Or.inr h)

theorem LatticeSameComponent.mono {T T' : LatticeTransferSystem L} (hle : T ≤ T') {x y : L}
    (h : LatticeSameComponent T x y) : LatticeSameComponent T' x y := by
  induction h with
  | rel a b hab =>
    exact Relation.EqvGen.rel a b (hab.imp (T.rel_mono hle) (T.rel_mono hle))
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans a b c ih₁ ih₂

/-- Zigzag span reduction for lattice transfer systems: two elements in the same connected
component of $T$ are joined by a span $x \leftarrow z \to y$ in $T$. -/
theorem lattice_zigzag_span (T : LatticeTransferSystem L) {x y : L}
    (h : LatticeSameComponent T x y) : ∃ z : L, T.rel z x ∧ T.rel z y := by
  induction h with
  | rel a b hab =>
    rcases hab with h | h
    · exact ⟨a, T.refl a, h⟩
    · exact ⟨b, h, T.refl b⟩
  | refl a => exact ⟨a, T.refl a, T.refl a⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨z, h₁, h₂⟩
    exact ⟨z, h₂, h₁⟩
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨z₁, hz₁a, hz₁b⟩
    rcases ih₂ with ⟨z₂, hz₂b, hz₂c⟩
    have h₁₂ : T.rel (z₁ ⊓ z₂) z₂ := T.res_of_le (T.le_of_rel hz₂b) hz₁b
    have h₂₁ : T.rel (z₂ ⊓ z₁) z₁ := T.res_of_le (T.le_of_rel hz₁b) hz₂b
    rw [inf_comm] at h₂₁
    exact ⟨z₁ ⊓ z₂, T.trans h₂₁ hz₁a, T.trans h₁₂ hz₂c⟩

theorem latticeSameComponent_iff_exists_span (T : LatticeTransferSystem L) {x y : L} :
    LatticeSameComponent T x y ↔ ∃ z : L, T.rel z x ∧ T.rel z y :=
  ⟨lattice_zigzag_span T, fun ⟨_, hzx, hzy⟩ ↦
    (LatticeSameComponent.of_rel_symm hzx).trans (LatticeSameComponent.of_rel hzy)⟩

/-- Undirected path of length at most two between elements in the same connected component of a
lattice transfer system. -/
theorem lattice_zigzag (T : LatticeTransferSystem L) {x y : L}
    (h : LatticeSameComponent T x y) :
    ∃ z : L, LatticeUndirectedEdge T x z ∧ LatticeUndirectedEdge T z y := by
  rcases lattice_zigzag_span T h with ⟨z, hzx, hzy⟩
  exact ⟨z, Or.inr hzx, Or.inl hzy⟩

/-- Setoid of connected components of a lattice transfer system $T$. -/
def latticeComponentSetoid (T : LatticeTransferSystem L) : Setoid L where
  r := LatticeSameComponent T
  iseqv := ⟨LatticeSameComponent.refl T, LatticeSameComponent.symm, LatticeSameComponent.trans⟩

/-- Connected components of a lattice transfer system $T$. -/
def LatticeComponent (T : LatticeTransferSystem L) : Type _ :=
  Quotient (latticeComponentSetoid T)

instance instNonemptyLatticeComponent [Nonempty L] (T : LatticeTransferSystem L) :
    Nonempty (LatticeComponent T) :=
  Nonempty.map (Quotient.mk (latticeComponentSetoid T)) ‹Nonempty L›

instance instFiniteLatticeComponent [Finite L] (T : LatticeTransferSystem L) :
    Finite (LatticeComponent T) :=
  Quotient.finite (latticeComponentSetoid T)

/-- Quotient map sending $x \in L$ to its connected component in $T$. -/
def latticeComponentMk (T : LatticeTransferSystem L) (x : L) : LatticeComponent T :=
  Quotient.mk (latticeComponentSetoid T) x

@[simp]
theorem latticeComponentMk_eq_iff (T : LatticeTransferSystem L) {x y : L} :
    latticeComponentMk T x = latticeComponentMk T y ↔ LatticeSameComponent T x y :=
  Quotient.eq

theorem latticeComponentMk_surjective (T : LatticeTransferSystem L) :
    Function.Surjective (latticeComponentMk T) :=
  Quotient.mk_surjective

/-- Eliminator lifting a component-invariant function on `L` to `LatticeComponent T`. -/
def LatticeComponent.lift {α : Sort*} (T : LatticeTransferSystem L) (f : L → α)
    (hf : ∀ x y, LatticeSameComponent T x y → f x = f y) : LatticeComponent T → α :=
  Quotient.lift f hf

@[simp]
theorem LatticeComponent.lift_mk {α : Sort*} (T : LatticeTransferSystem L) (f : L → α)
    (hf : ∀ x y, LatticeSameComponent T x y → f x = f y) (x : L) :
    LatticeComponent.lift T f hf (latticeComponentMk T x) = f x := by
  rfl

theorem LatticeComponent.ind (T : LatticeTransferSystem L) {p : LatticeComponent T → Prop}
    (h : ∀ x : L, p (latticeComponentMk T x)) (c : LatticeComponent T) : p c :=
  Quotient.ind h c

/-- Underlying set of elements in the connected component of $x \in L$ in $T$. -/
def latticeComponentSet (T : LatticeTransferSystem L) (x : L) : Set L :=
  {y : L | LatticeSameComponent T x y}

@[simp]
theorem mem_latticeComponentSet_iff (T : LatticeTransferSystem L) {x y : L} :
    y ∈ latticeComponentSet T x ↔ LatticeSameComponent T x y := by rfl

theorem self_mem_latticeComponentSet (T : LatticeTransferSystem L) (x : L) :
    x ∈ latticeComponentSet T x :=
  LatticeSameComponent.refl T x

theorem latticeComponentSet_eq_iff (T : LatticeTransferSystem L) {x y : L} :
    latticeComponentSet T x = latticeComponentSet T y ↔ LatticeSameComponent T x y := by
  constructor
  · intro h
    have hx : x ∈ latticeComponentSet T y := h ▸ self_mem_latticeComponentSet T x
    exact hx.symm
  · intro h
    ext z
    exact ⟨h.symm.trans, h.trans⟩

/-- Connectivity predicate for a lattice transfer system $T$. -/
def LatticeIsConnected (T : LatticeTransferSystem L) : Prop :=
  ∀ x y : L, LatticeSameComponent T x y

theorem latticeIsConnected_def (T : LatticeTransferSystem L) :
    LatticeIsConnected T ↔ ∀ x y : L, LatticeSameComponent T x y := by rfl

theorem latticeIsConnected_iff_natCard_eq_one [Nonempty L] (T : LatticeTransferSystem L) :
    LatticeIsConnected T ↔ Nat.card (LatticeComponent T) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, inferInstance⟩
    rcases Quotient.mk_surjective c₁ with ⟨x, rfl⟩
    rcases Quotient.mk_surjective c₂ with ⟨y, rfl⟩
    exact (latticeComponentMk_eq_iff T).mpr (h x y)
  · rintro ⟨hsub, _⟩ x y
    exact (latticeComponentMk_eq_iff T).mp (hsub.elim _ _)

@[simp]
theorem latticeIsConnected_top [OrderBot L] :
    LatticeIsConnected (⊤ : LatticeTransferSystem L) := fun x y ↦ by
  have hx : (⊤ : LatticeTransferSystem L).rel ⊥ x := by simp
  have hy : (⊤ : LatticeTransferSystem L).rel ⊥ y := by simp
  exact (LatticeSameComponent.of_rel_symm hx).trans (LatticeSameComponent.of_rel hy)

theorem latticeSameComponent_iff_saturatedHull (T : LatticeTransferSystem L) (x y : L) :
    LatticeSameComponent T x y ↔ LatticeSameComponent T.saturatedHull x y := by
  refine ⟨LatticeSameComponent.mono T.le_saturatedHull, fun h ↦ ?_⟩
  induction h with
  | rel a b hab =>
    have aux : ∀ {u v : L}, T.saturatedHull.rel u v → LatticeSameComponent T u v := by
      intro u v huv
      rw [LatticeTransferSystem.saturatedHull_rel_iff] at huv
      rcases huv with ⟨huv_le, w, hwu, hwv⟩
      exact (LatticeSameComponent.of_rel_symm (T.rel_of_le_of_rel hwu huv_le hwv)).trans
        (LatticeSameComponent.of_rel hwv)
    exact hab.elim aux fun hba ↦ (aux hba).symm
  | refl a => exact LatticeSameComponent.refl T a
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lattice_saturatedHull_rel_of_le_of_sameComponent (T : LatticeTransferSystem L) {x y : L}
    (hle : x ≤ y) (hcomp : LatticeSameComponent T x y) : T.saturatedHull.rel x y := by
  rcases lattice_zigzag_span T hcomp with ⟨z, hzx, hzy⟩
  exact T.saturatedHull_rel_iff.mpr ⟨hle, z, T.le_of_rel hzx, hzy⟩

theorem lattice_saturatedHull_eq_top_iff_isConnected [OrderBot L]
    (T : LatticeTransferSystem L) :
    T.saturatedHull = ⊤ ↔ LatticeIsConnected T := by
  constructor
  · intro h x y
    rw [latticeSameComponent_iff_saturatedHull, h]
    exact latticeIsConnected_top x y
  · intro h
    ext x y
    rw [LatticeTransferSystem.top_rel_iff]
    exact ⟨T.saturatedHull.le_of_rel,
      fun hle ↦ lattice_saturatedHull_rel_of_le_of_sameComponent T hle (h x y)⟩

theorem lattice_isCompatiblePair_of_isSaturated {T T' : LatticeTransferSystem L}
    (hT' : T'.IsSaturated) (hle : T ≤ T') : T.IsCompatiblePair T' := by
  rw [LatticeTransferSystem.isCompatiblePair_iff]
  refine ⟨hle, fun a b c hba hca hTba hT'bcb ↦ ?_⟩
  exact (T'.isSaturated_iff.mp hT') inf_le_right hca (T'.trans hT'bcb (T.rel_mono hle hTba))

theorem lattice_isCompatiblePair_saturatedHull (T : LatticeTransferSystem L) :
    T.IsCompatiblePair T.saturatedHull :=
  lattice_isCompatiblePair_of_isSaturated T.isSaturated_saturatedHull T.le_saturatedHull

theorem lattice_isCompatiblePair_top (T : LatticeTransferSystem L) :
    T.IsCompatiblePair ⊤ :=
  lattice_isCompatiblePair_of_isSaturated LatticeTransferSystem.isSaturated_top le_top

/-- Lesser simply paired predicate on a lattice transfer system $T$. -/
def LatticeIsLesserSimplyPaired (T : LatticeTransferSystem L) : Prop :=
  ∀ T' : LatticeTransferSystem L, T ≤ T' →
    (T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤)

theorem latticeIsLesserSimplyPaired_def (T : LatticeTransferSystem L) :
    LatticeIsLesserSimplyPaired T ↔
      ∀ T' : LatticeTransferSystem L, T ≤ T' →
        (T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤) := by
  rfl

theorem latticeIsLesserSimplyPaired_iff (T : LatticeTransferSystem L) :
    LatticeIsLesserSimplyPaired T ↔
      ∀ T' : LatticeTransferSystem L, T.IsCompatiblePair T' ↔ T' = T.saturatedHull ∨ T' = ⊤ := by
  constructor
  · intro h T'
    refine ⟨fun hc ↦ (h T' hc.le).mp hc, ?_⟩
    rintro (rfl | rfl)
    · exact lattice_isCompatiblePair_saturatedHull T
    · exact lattice_isCompatiblePair_top T
  · exact fun h T' _ ↦ h T'

theorem lattice_isLesserSimplyPaired_of_isConnected [OrderBot L]
    {T : LatticeTransferSystem L} (h : LatticeIsConnected T) :
    LatticeIsLesserSimplyPaired T := by
  rw [latticeIsLesserSimplyPaired_iff]
  have hhull : T.saturatedHull = ⊤ := (lattice_saturatedHull_eq_top_iff_isConnected T).mpr h
  intro T'
  refine ⟨fun hc ↦ Or.inr (top_unique (hhull ▸ hc.saturatedHull_le)), ?_⟩
  rintro (rfl | rfl)
  · exact lattice_isCompatiblePair_saturatedHull T
  · exact lattice_isCompatiblePair_top T

@[simp]
theorem latticeSameComponent_orderIsoOfOrderIso_iff (e : L ≃o L')
    (T : LatticeTransferSystem L) {x' y' : L'} :
    LatticeSameComponent (LatticeTransferSystem.orderIsoOfOrderIso e T) x' y' ↔
      LatticeSameComponent T (e.symm x') (e.symm y') := by
  simp only [latticeSameComponent_iff_exists_span,
    LatticeTransferSystem.orderIsoOfOrderIso_rel_iff]
  exact ⟨fun ⟨z', h₁, h₂⟩ ↦ ⟨e.symm z', h₁, h₂⟩,
    fun ⟨z, h₁, h₂⟩ ↦ ⟨e z, by simpa using h₁, by simpa using h₂⟩⟩

/-- Component bijection induced by an order isomorphism $e : L \simeq_o L'$. -/
def latticeComponentEquivOfOrderIso (e : L ≃o L') (T : LatticeTransferSystem L) :
    LatticeComponent T ≃ LatticeComponent (LatticeTransferSystem.orderIsoOfOrderIso e T) where
  toFun := Quotient.lift
    (fun x ↦ latticeComponentMk (LatticeTransferSystem.orderIsoOfOrderIso e T) (e x))
    fun x y h ↦ by
      change LatticeSameComponent T x y at h
      exact (latticeComponentMk_eq_iff _).mpr <| by
        simpa [latticeSameComponent_orderIsoOfOrderIso_iff] using h
  invFun := Quotient.lift (fun x' ↦ latticeComponentMk T (e.symm x'))
    fun x' y' h ↦ by
      change LatticeSameComponent _ x' y' at h
      exact (latticeComponentMk_eq_iff T).mpr <|
        (latticeSameComponent_orderIsoOfOrderIso_iff e T).mp h
  left_inv := Quotient.ind fun x ↦ by
    change latticeComponentMk T (e.symm (e x)) = latticeComponentMk T x
    simp
  right_inv := Quotient.ind fun x' ↦ by
    change latticeComponentMk _ (e (e.symm x')) = latticeComponentMk _ x'
    simp

@[simp]
theorem natCard_latticeComponent_orderIsoOfOrderIso (e : L ≃o L')
    (T : LatticeTransferSystem L) :
    Nat.card (LatticeComponent (LatticeTransferSystem.orderIsoOfOrderIso e T)) =
      Nat.card (LatticeComponent T) :=
  Nat.card_congr (latticeComponentEquivOfOrderIso e T).symm

@[simp]
theorem latticeIsConnected_orderIsoOfOrderIso_iff (e : L ≃o L')
    (T : LatticeTransferSystem L) :
    LatticeIsConnected (LatticeTransferSystem.orderIsoOfOrderIso e T) ↔
      LatticeIsConnected T := by
  constructor
  · intro h x y
    simpa [latticeSameComponent_orderIsoOfOrderIso_iff] using h (e x) (e y)
  · intro h x' y'
    rw [latticeSameComponent_orderIsoOfOrderIso_iff]
    exact h _ _

@[simp]
theorem latticeIsLesserSimplyPaired_orderIsoOfOrderIso_iff (e : L ≃o L')
    (T : LatticeTransferSystem L) :
    LatticeIsLesserSimplyPaired (LatticeTransferSystem.orderIsoOfOrderIso e T) ↔
      LatticeIsLesserSimplyPaired T := by
  simp only [latticeIsLesserSimplyPaired_iff]
  let E := LatticeTransferSystem.orderIsoOfOrderIso e
  have htopE : E ⊤ = ⊤ := LatticeTransferSystem.orderIsoOfOrderIso_top e
  have hhullE : E T.saturatedHull = (E T).saturatedHull :=
    LatticeTransferSystem.orderIsoOfOrderIso_saturatedHull e T
  constructor
  · intro h T'
    have hE := h (E T')
    rw [LatticeTransferSystem.isCompatiblePair_orderIsoOfOrderIso_iff,
      ← hhullE, ← htopE, E.injective.eq_iff, E.injective.eq_iff] at hE
    exact hE
  · intro h T''
    have hE := h (E.symm T'')
    have hc : T.IsCompatiblePair (E.symm T'') ↔ (E T).IsCompatiblePair T'' := by
      rw [← LatticeTransferSystem.isCompatiblePair_orderIsoOfOrderIso_iff e T (E.symm T''),
        E.apply_symm_apply]
    have h1 : E.symm T'' = T.saturatedHull ↔ T'' = (E T).saturatedHull := by
      rw [← E.injective.eq_iff, E.apply_symm_apply, hhullE]
    have h2 : E.symm T'' = ⊤ ↔ T'' = ⊤ := by
      rw [← E.injective.eq_iff, E.apply_symm_apply, htopE]
    rw [← hc, hE, h1, h2]

end LatticeTransferSystems

/-! ### 2. Commutative-Group Bridge and $C_{p^r q^s}$ Grid Transfer Systems -/

section GridBridges

variable {G : Type*} [Group G] [IsMulCommutative G]
variable {L : Type*} [SemilatticeInf L]

@[simp]
theorem latticeSameComponent_orderIsoOfSubgroupOrderIso_iff (e : Subgroup G ≃o L)
    (T : TransferSystem G) {x y : L} :
    LatticeSameComponent (TransferSystem.orderIsoOfSubgroupOrderIso e T) x y ↔
      SameComponent T (e.symm x) (e.symm y) := by
  simp only [latticeSameComponent_iff_exists_span, sameComponent_iff_exists_span,
    TransferSystem.orderIsoOfSubgroupOrderIso_rel_iff]
  exact ⟨fun ⟨z, h₁, h₂⟩ ↦ ⟨e.symm z, h₁, h₂⟩,
    fun ⟨K, h₁, h₂⟩ ↦ ⟨e K, by simpa using h₁, by simpa using h₂⟩⟩

/-- Bijection between connected components of $T$ and those of its image under
`TransferSystem.orderIsoOfSubgroupOrderIso e`. -/
def componentEquivOfSubgroupOrderIso (e : Subgroup G ≃o L) (T : TransferSystem G) :
    Component T ≃ LatticeComponent (TransferSystem.orderIsoOfSubgroupOrderIso e T) where
  toFun := Component.lift T
    (fun H ↦ latticeComponentMk (TransferSystem.orderIsoOfSubgroupOrderIso e T) (e H))
    fun K H h ↦ (latticeComponentMk_eq_iff _).mpr <| by
      simpa [latticeSameComponent_orderIsoOfSubgroupOrderIso_iff] using h
  invFun := LatticeComponent.lift (TransferSystem.orderIsoOfSubgroupOrderIso e T)
    (fun x ↦ componentMk T (e.symm x))
    fun x y h ↦ (componentMk_eq_iff T).mpr <|
      (latticeSameComponent_orderIsoOfSubgroupOrderIso_iff e T).mp h
  left_inv := Component.ind T fun H ↦ by simp
  right_inv := LatticeComponent.ind _ fun x ↦ by simp

@[simp]
theorem natCard_latticeComponent_orderIsoOfSubgroupOrderIso (e : Subgroup G ≃o L)
    (T : TransferSystem G) :
    Nat.card (LatticeComponent (TransferSystem.orderIsoOfSubgroupOrderIso e T)) =
      Nat.card (Component T) :=
  Nat.card_congr (componentEquivOfSubgroupOrderIso e T).symm

@[simp]
theorem latticeIsConnected_orderIsoOfSubgroupOrderIso_iff (e : Subgroup G ≃o L)
    (T : TransferSystem G) :
    LatticeIsConnected (TransferSystem.orderIsoOfSubgroupOrderIso e T) ↔ IsConnected T := by
  rw [latticeIsConnected_def, isConnected_def]
  constructor
  · intro h K H
    simpa [latticeSameComponent_orderIsoOfSubgroupOrderIso_iff] using h (e K) (e H)
  · intro h x y
    rw [latticeSameComponent_orderIsoOfSubgroupOrderIso_iff]
    exact h _ _

@[simp]
theorem latticeIsLesserSimplyPaired_orderIsoOfSubgroupOrderIso_iff (e : Subgroup G ≃o L)
    (T : TransferSystem G) :
    LatticeIsLesserSimplyPaired (TransferSystem.orderIsoOfSubgroupOrderIso e T) ↔
      IsLesserSimplyPaired T := by
  simp only [latticeIsLesserSimplyPaired_iff, isLesserSimplyPaired_iff]
  let E := TransferSystem.orderIsoOfSubgroupOrderIso e
  have htopE : E ⊤ = ⊤ := TransferSystem.orderIsoOfSubgroupOrderIso_top e
  have hhullE : E T.saturatedHull = (E T).saturatedHull :=
    TransferSystem.orderIsoOfSubgroupOrderIso_saturatedHull e T
  constructor
  · intro h T'
    have hE := h (E T')
    rw [TransferSystem.isCompatiblePair_orderIsoOfSubgroupOrderIso_iff,
      ← hhullE, ← htopE, E.injective.eq_iff, E.injective.eq_iff] at hE
    exact hE
  · intro h T''
    have hE := h (E.symm T'')
    have hc : T.IsCompatiblePair (E.symm T'') ↔ (E T).IsCompatiblePair T'' := by
      rw [← TransferSystem.isCompatiblePair_orderIsoOfSubgroupOrderIso_iff e T (E.symm T''),
        E.apply_symm_apply]
    have h1 : E.symm T'' = T.saturatedHull ↔ T'' = (E T).saturatedHull := by
      rw [← E.injective.eq_iff, E.apply_symm_apply, hhullE]
    have h2 : E.symm T'' = ⊤ ↔ T'' = ⊤ := by
      rw [← E.injective.eq_iff, E.apply_symm_apply, htopE]
    rw [← hc, hE, h1, h2]

end GridBridges

/-- Coordinate $C_{p^r q^s}$-transfer system on the $(r + 1) \times (s + 1)$ grid
`Fin (r + 1) × Fin (s + 1)`, where $(i, j)$ represents the subgroup of order $p^i q^j$. -/
abbrev GridTransferSystem (r s : ℕ) : Type :=
  LatticeTransferSystem (Fin (r + 1) × Fin (s + 1))

/-- Coordinate restriction property of a $C_{p^r q^s}$-transfer system on the grid: if
$(i_1, j_1) \to (i_2, j_2)$ lies in $T$, then for every vertex $(a, b)$ we have
$(\min(i_1, a), \min(j_1, b)) \to (\min(i_2, a), \min(j_2, b))$ in $T$. -/
theorem grid_res_coord {r s : ℕ} (T : GridTransferSystem r s)
    {i₁ i₂ a : Fin (r + 1)} {j₁ j₂ b : Fin (s + 1)}
    (h : T.rel (i₁, j₁) (i₂, j₂)) :
    T.rel (min i₁ a, min j₁ b) (min i₂ a, min j₂ b) :=
  T.res (a, b) h

/-- Connected component $[(i, j)]_T$ of a vertex $v = (i, j)$ in a grid transfer system $T$. -/
def gridComponent {r s : ℕ} (T : GridTransferSystem r s)
    (v : Fin (r + 1) × Fin (s + 1)) : Set (Fin (r + 1) × Fin (s + 1)) :=
  latticeComponentSet T v

theorem gridComponent_def {r s : ℕ} (T : GridTransferSystem r s)
    (v : Fin (r + 1) × Fin (s + 1)) :
    gridComponent T v = latticeComponentSet T v := by rfl

@[simp]
theorem mem_gridComponent_iff {r s : ℕ} (T : GridTransferSystem r s)
    {u v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ gridComponent T u ↔ LatticeSameComponent T u v := by rfl

theorem self_mem_gridComponent {r s : ℕ} (T : GridTransferSystem r s)
    (v : Fin (r + 1) × Fin (s + 1)) : v ∈ gridComponent T v :=
  LatticeSameComponent.refl T v

theorem gridComponent_eq_iff {r s : ℕ} (T : GridTransferSystem r s)
    {u v : Fin (r + 1) × Fin (s + 1)} :
    gridComponent T u = gridComponent T v ↔ LatticeSameComponent T u v :=
  latticeComponentSet_eq_iff T

/-- Connected component $[(0, 0)]_T$ of the origin $(0, 0)$ in a grid transfer system $T$. -/
def gridZeroComponent {r s : ℕ} (T : GridTransferSystem r s) :
    Set (Fin (r + 1) × Fin (s + 1)) :=
  gridComponent T (0, 0)

theorem gridZeroComponent_def {r s : ℕ} (T : GridTransferSystem r s) :
    gridZeroComponent T = gridComponent T (0, 0) := by rfl

@[simp]
theorem mem_gridZeroComponent_iff {r s : ℕ} (T : GridTransferSystem r s)
    {v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ gridZeroComponent T ↔ LatticeSameComponent T (0, 0) v := by rfl

/-- Connected component $[(r, s)]_T$ of the top-right vertex $(r, s)$ in a grid transfer
system $T$. -/
def gridTopComponent {r s : ℕ} (T : GridTransferSystem r s) :
    Set (Fin (r + 1) × Fin (s + 1)) :=
  gridComponent T (Fin.last r, Fin.last s)

theorem gridTopComponent_def {r s : ℕ} (T : GridTransferSystem r s) :
    gridTopComponent T = gridComponent T (Fin.last r, Fin.last s) := by rfl

@[simp]
theorem mem_gridTopComponent_iff {r s : ℕ} (T : GridTransferSystem r s)
    {v : Fin (r + 1) × Fin (s + 1)} :
    v ∈ gridTopComponent T ↔ LatticeSameComponent T (Fin.last r, Fin.last s) v := by rfl

section CyclicGridBridges

variable {G : Type*} [Group G] [IsCyclic G]

/-- Canonical order isomorphism identifying `TransferSystem G` for a cyclic group $G$ of order
$p^r q^s$ ($p \neq q$ primes) with `GridTransferSystem r s`. -/
noncomputable def transferSystemOrderIsoGrid {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s) :
    TransferSystem G ≃o GridTransferSystem r s :=
  TransferSystem.orderIsoOfSubgroupOrderIso (IsCyclic.subgroupOrderIsoFinProd hp hq hpq hG)

theorem transferSystemOrderIsoGrid_def {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s) :
    transferSystemOrderIsoGrid hp hq hpq hG =
      TransferSystem.orderIsoOfSubgroupOrderIso
        (IsCyclic.subgroupOrderIsoFinProd hp hq hpq hG) := by rfl

@[simp]
theorem natCard_latticeComponent_transferSystemOrderIsoGrid {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) :
    Nat.card (LatticeComponent (transferSystemOrderIsoGrid hp hq hpq hG T)) =
      Nat.card (Component T) :=
  natCard_latticeComponent_orderIsoOfSubgroupOrderIso _ T

@[simp]
theorem latticeIsConnected_transferSystemOrderIsoGrid_iff {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) :
    LatticeIsConnected (transferSystemOrderIsoGrid hp hq hpq hG T) ↔ IsConnected T :=
  latticeIsConnected_orderIsoOfSubgroupOrderIso_iff _ T

@[simp]
theorem latticeIsLesserSimplyPaired_transferSystemOrderIsoGrid_iff {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) :
    LatticeIsLesserSimplyPaired (transferSystemOrderIsoGrid hp hq hpq hG T) ↔
      IsLesserSimplyPaired T :=
  latticeIsLesserSimplyPaired_orderIsoOfSubgroupOrderIso_iff _ T

@[simp]
theorem sameComponent_bot_iff_grid_zero {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) (H : Subgroup G) :
    LatticeSameComponent (transferSystemOrderIsoGrid hp hq hpq hG T) (0, 0)
        (IsCyclic.subgroupOrderIsoFinProd hp hq hpq hG H) ↔
      SameComponent T ⊥ H := by
  rw [transferSystemOrderIsoGrid_def, latticeSameComponent_orderIsoOfSubgroupOrderIso_iff,
    IsCyclic.subgroupOrderIsoFinProd_symm_zero, OrderIso.symm_apply_apply]

theorem mem_gridZeroComponent_transferSystemOrderIsoGrid_iff {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ r * q ^ s)
    (T : TransferSystem G) (H : Subgroup G) :
    IsCyclic.subgroupOrderIsoFinProd hp hq hpq hG H ∈
        gridZeroComponent (transferSystemOrderIsoGrid hp hq hpq hG T) ↔
      SameComponent T ⊥ H := by
  rw [mem_gridZeroComponent_iff, sameComponent_bot_iff_grid_zero]

/-- Canonical order isomorphism identifying `TransferSystem G` for a cyclic group $G$ of prime-power
order $p^n$ with `LatticeTransferSystem (Fin (n + 1))`. -/
noncomputable def transferSystemOrderIsoChain {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    TransferSystem G ≃o LatticeTransferSystem (Fin (n + 1)) :=
  TransferSystem.orderIsoOfSubgroupOrderIso (IsCyclic.subgroupOrderIsoFin hp hG)

theorem transferSystemOrderIsoChain_def {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    transferSystemOrderIsoChain hp hG =
      TransferSystem.orderIsoOfSubgroupOrderIso (IsCyclic.subgroupOrderIsoFin hp hG) := by rfl

@[simp]
theorem natCard_latticeComponent_transferSystemOrderIsoChain {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) :
    Nat.card (LatticeComponent (transferSystemOrderIsoChain hp hG T)) =
      Nat.card (Component T) :=
  natCard_latticeComponent_orderIsoOfSubgroupOrderIso _ T

@[simp]
theorem latticeIsConnected_transferSystemOrderIsoChain_iff {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) :
    LatticeIsConnected (transferSystemOrderIsoChain hp hG T) ↔ IsConnected T :=
  latticeIsConnected_orderIsoOfSubgroupOrderIso_iff _ T

@[simp]
theorem latticeIsLesserSimplyPaired_transferSystemOrderIsoChain_iff {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) :
    LatticeIsLesserSimplyPaired (transferSystemOrderIsoChain hp hG T) ↔
      IsLesserSimplyPaired T :=
  latticeIsLesserSimplyPaired_orderIsoOfSubgroupOrderIso_iff _ T

@[simp]
theorem sameComponent_bot_iff_chain_zero {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) (H : Subgroup G) :
    LatticeSameComponent (transferSystemOrderIsoChain hp hG T) 0
        (IsCyclic.subgroupOrderIsoFin hp hG H) ↔
      SameComponent T ⊥ H := by
  rw [transferSystemOrderIsoChain_def, latticeSameComponent_orderIsoOfSubgroupOrderIso_iff,
    IsCyclic.subgroupOrderIsoFin_symm_zero, OrderIso.symm_apply_apply]

end CyclicGridBridges

end Papers.arxiv_2401_13523

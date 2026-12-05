module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2405_04625.Implications

/-!
# Kripke–Neighbourhood Frames and Counterexamples for Open and Closed Implications

This module formalizes the topological counterexample on `TopologicalSpace.Opens ℝ`,
Kripke–neighbourhood frames (`KNFrame`), their associated strong algebras, fullification embeddings,
and standard frame characterizations of open and closed implications (`arXiv:2405.04625v1`) under
standard Lean axioms:

1. **Topological counterexample on `Opens ℝ`**: the unit shift `realShiftOpen` and transferred
   strong algebra `Order.realShiftStrongAlgebra` with $(U \to V) = (U + 1) \Rightarrow (V + 1)$,
   together with proofs that it is neither open nor closed.
2. **Kripke–neighbourhood frames (`Order.KNFrame`)**: the relational diamond `Order.diamondRel`,
   admissible upper sets `Order.KNUpset` and their bounded distributive lattice structure
   `F.Upset`, the frame structure `Order.KNFrame`, neighbourhood sets `F.nbhdSet`, full and
   standard KN-frames (`KNFrame.IsFull`, `KNFrame.standard`), and frame-level openness and
   closedness (`KNFrame.IsOpen`, `KNFrame.IsClosed`).
3. **Strong algebras of KN-frames**: the frame implication `F.impSet`, the strong algebra
   `KNFrame.strongAlgebra` ($\mathfrak{A}(\mathcal{K})$), and transfer of openness and closedness
   from `F` to `F.strongAlgebra`.
4. **Standard frames and fullification**: simplified implication formula and meet/join
   internalization for `KNFrame.standard R hR`, fullification `KNFrame.toFull` together with the
   strong algebra embedding `KNFrame.toFullEmbedding`, and a 2-element discrete poset witness
   showing that fullification does not preserve openness or closedness.
5. **Standard open and closed frames**: openness for $R \subseteq {\le}$, closedness for
   $R^{\mathrm{op}} \subseteq {\le}$, and the 2-element poset witness
   `Order.closedNotOpenStandardKNFrame` whose strong algebra is closed but not open.

## Main declarations

- `Order.realShiftOpen`, `Order.realShiftStrongAlgebra`,
  `Order.not_isOpen_realShiftStrongAlgebra`, `Order.not_isClosed_realShiftStrongAlgebra`:
  shift implication on `TopologicalSpace.Opens ℝ` failing both openness and closedness.
- `Order.diamondRel`, `Order.KNUpset`, `Order.KNFrame`, `Order.KNFrame.Upset`,
  `Order.KNFrame.nbhdSet`, `Order.KNFrame.IsFull`, `Order.KNFrame.standard`,
  `Order.KNFrame.IsOpen`, `Order.KNFrame.IsClosed`: Kripke–neighbourhood frames and predicates.
- `Order.KNFrame.impSet`, `Order.KNFrame.strongAlgebra`,
  `Order.KNFrame.isOpen_strongAlgebra_of_isOpen`,
  `Order.KNFrame.isClosed_strongAlgebra_of_isClosed`: strong algebra associated to a KN-frame.
- `Order.KNFrame.mem_standard_strongAlgebra_imp_iff`,
  `Order.KNFrame.isMeetInternalizing_standard`, `Order.KNFrame.isJoinInternalizing_standard`,
  `Order.KNFrame.toFull`, `Order.KNFrame.toFullUpset`, `Order.KNFrame.toFullEmbedding`,
  `Order.toFullCounterexampleKNFrame`: standard frame properties, fullification embedding, and
  non-preservation of openness/closedness under fullification.
- `Order.KNFrame.isOpen_standard_of_subset_le`,
  `Order.KNFrame.isOpen_standard_strongAlgebra_of_subset_le`,
  `Order.KNFrame.isClosed_standard_of_inv_subset_le`,
  `Order.KNFrame.isClosed_standard_strongAlgebra_of_inv_subset_le`,
  `Order.closedNotOpenStandardKNFrame`,
  `Order.isClosed_closedNotOpenStandardKNFrame_strongAlgebra`,
  `Order.not_isOpen_closedNotOpenStandardKNFrame_strongAlgebra`: standard open/closed frames and
  closed-not-open separation witness.

## Source correspondence

- `main.tex` (`arXiv:2405.04625v1`):
  - Section 3, Example 3.4: `Order.realShiftOpen`,
    `Order.realShiftStrongAlgebra`, `Order.not_isOpen_realShiftStrongAlgebra`,
    `Order.not_isClosed_realShiftStrongAlgebra`.
  - Section 3, Definition 3.5 (`main.tex` lines 168–183): `Order.diamondRel`, `Order.KNUpset`,
    `Order.KNFrame`, `Order.KNFrame.Upset`, `Order.KNFrame.nbhdSet`, `Order.KNFrame.IsFull`,
    `Order.KNFrame.standard`, `Order.KNFrame.IsOpen`, `Order.KNFrame.IsClosed`.
  - Section 3, Example 3.6: `Order.KNFrame.impSet`,
    `Order.KNFrame.compl_impSet_eq`, `Order.KNFrame.strongAlgebra`,
    `Order.KNFrame.isOpen_strongAlgebra_of_isOpen`,
    `Order.KNFrame.isClosed_strongAlgebra_of_isClosed`.
  - Section 3, Remark 3.7:
    `Order.KNFrame.mem_standard_strongAlgebra_imp_iff`,
    `Order.KNFrame.isMeetInternalizing_standard`, `Order.KNFrame.isJoinInternalizing_standard`,
    `Order.KNFrame.toFull`, `Order.KNFrame.toFullUpset`, `Order.KNFrame.isFull_toFull`,
    `Order.KNFrame.mem_nbhd_iff_mem_toFull_nbhd`, `Order.KNFrame.toFullEmbedding`,
    `Order.toFullCounterexampleKNFrame`, `Order.isOpen_toFullCounterexampleKNFrame`,
    `Order.isClosed_toFullCounterexampleKNFrame`,
    `Order.not_isOpen_toFull_toFullCounterexampleKNFrame`,
    `Order.not_isClosed_toFull_toFullCounterexampleKNFrame`,
    `Order.exists_knFrame_isOpen_isClosed_not_toFull`.
  - Section 3, Example 3.8:
    `Order.KNFrame.isOpen_standard_of_subset_le`,
    `Order.KNFrame.isOpen_standard_strongAlgebra_of_subset_le`,
    `Order.KNFrame.isClosed_standard_of_inv_subset_le`,
    `Order.KNFrame.isClosed_standard_strongAlgebra_of_inv_subset_le`,
    `Order.closedNotOpenStandardKNFrame`,
    `Order.isClosed_closedNotOpenStandardKNFrame_strongAlgebra`,
    `Order.not_isOpen_closedNotOpenStandardKNFrame_strongAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04625

namespace Order

/-! ### Topological Counterexample on `Opens ℝ` -/

section RealShiftExample

/-- Right unit translation $U \mapsto U + 1 = \{x + 1 \mid x \in U\} = (\cdot - 1)^{-1}(U)$ on
open subsets of `ℝ`. -/
def realShiftOpen (U : TopologicalSpace.Opens ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨(fun x : ℝ ↦ x - 1) ⁻¹' (U : Set ℝ), U.isOpen.preimage (continuous_id.sub continuous_const)⟩

/-- Definitional equality for `Order.realShiftOpen`. -/
theorem realShiftOpen_def (U : TopologicalSpace.Opens ℝ) :
    realShiftOpen U =
      ⟨(fun x : ℝ ↦ x - 1) ⁻¹' (U : Set ℝ),
        U.isOpen.preimage (continuous_id.sub continuous_const)⟩ := rfl

@[simp, grind =] theorem coe_realShiftOpen (U : TopologicalSpace.Opens ℝ) :
    (realShiftOpen U : Set ℝ) = (fun x : ℝ ↦ x - 1) ⁻¹' (U : Set ℝ) := rfl

@[simp, grind =] theorem mem_realShiftOpen_iff {U : TopologicalSpace.Opens ℝ} {x : ℝ} :
    x ∈ realShiftOpen U ↔ x - 1 ∈ U := Iff.rfl

/-- `Order.realShiftOpen` is monotone under inclusion of open sets. -/
theorem monotone_realShiftOpen : Monotone realShiftOpen :=
  fun _ _ h _ hx ↦ h hx

/-- Strong algebra on `TopologicalSpace.Opens ℝ` induced by `realShiftOpen` and Heyting
implication, so that `U ↦ V ↦ (U + 1) ⇨ (V + 1)`. -/
def realShiftStrongAlgebra : StrongAlgebra (TopologicalSpace.Opens ℝ) :=
  (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)).transfer
    ⟨realShiftOpen, monotone_realShiftOpen⟩ id rfl (fun _ _ ↦ rfl)

/-- Definitional equality for `Order.realShiftStrongAlgebra`. -/
theorem realShiftStrongAlgebra_def :
    realShiftStrongAlgebra =
      (StrongAlgebra.ofHeyting (TopologicalSpace.Opens ℝ)).transfer
        ⟨realShiftOpen, monotone_realShiftOpen⟩ id rfl (fun _ _ ↦ rfl) := rfl

@[simp, grind =] theorem realShiftStrongAlgebra_imp (U V : TopologicalSpace.Opens ℝ) :
    realShiftStrongAlgebra.imp U V = realShiftOpen U ⇨ realShiftOpen V := rfl

/-- The shift implication `realShiftStrongAlgebra` on `TopologicalSpace.Opens ℝ` is not open,
witnessed by `U = ⊤` and `V = (0, 1)`. -/
theorem not_isOpen_realShiftStrongAlgebra : ¬ realShiftStrongAlgebra.IsOpen := by
  intro hOpen
  let V : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  have hle : V ≤ realShiftStrongAlgebra.imp ⊤ V :=
    realShiftStrongAlgebra.le_imp_of_isOpen hOpen V ⊤
  have hhalfV : (1 / 2 : ℝ) ∈ V := ⟨div_pos one_pos two_pos, half_lt_self one_pos⟩
  have hhalfImp : (1 / 2 : ℝ) ∈ realShiftStrongAlgebra.imp ⊤ V := hle hhalfV
  have htop : realShiftOpen (⊤ : TopologicalSpace.Opens ℝ) = ⊤ := TopologicalSpace.Opens.ext rfl
  rw [realShiftStrongAlgebra_imp, htop, top_himp, mem_realShiftOpen_iff] at hhalfImp
  exact lt_asymm hhalfImp.1 (sub_neg.mpr (half_lt_self one_pos))

/-- The shift implication `realShiftStrongAlgebra` on `TopologicalSpace.Opens ℝ` is not closed,
witnessed by `U = (-∞, 0)` and the point `1 / 2`. -/
theorem not_isClosed_realShiftStrongAlgebra : ¬ realShiftStrongAlgebra.IsClosed := by
  intro hClosed
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Iio 0, isOpen_Iio⟩
  have htop : U ⊔ realShiftStrongAlgebra.neg U = ⊤ :=
    realShiftStrongAlgebra.sup_neg_eq_top_of_isClosed hClosed U
  have hmem : (1 / 2 : ℝ) ∈ U ⊔ realShiftStrongAlgebra.neg U := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top _
  rcases TopologicalSpace.Opens.mem_sup.mp hmem with hlt | hneg
  · exact lt_asymm (div_pos one_pos two_pos) hlt
  · rw [StrongAlgebra.neg_apply, realShiftStrongAlgebra_imp] at hneg
    have hbot : realShiftOpen (⊥ : TopologicalSpace.Opens ℝ) = ⊥ := TopologicalSpace.Opens.ext rfl
    rw [hbot] at hneg
    have hshift : (1 / 2 : ℝ) ∈ realShiftOpen U := sub_neg.mpr (half_lt_self one_pos)
    exact himp_inf_le (α := TopologicalSpace.Opens ℝ) ⟨hneg, hshift⟩

end RealShiftExample

/-! ### Kripke–Neighbourhood Frames -/

/-- Relational diamond $\lozenge_R(U) = \{x \in K \mid \exists y \in U,\ (x, y) \in R\}$ for a
binary relation `R : SetRel K K` and subset `U : Set K`. -/
def diamondRel {K : Type*} (R : SetRel K K) (U : Set K) : Set K :=
  {x : K | ∃ y ∈ U, (x, y) ∈ R}

/-- Definitional equality for `Order.diamondRel`. -/
theorem diamondRel_def {K : Type*} (R : SetRel K K) (U : Set K) :
    diamondRel R U = {x : K | ∃ y ∈ U, (x, y) ∈ R} := rfl

@[simp, grind =] theorem mem_diamondRel_iff {K : Type*} {R : SetRel K K} {U : Set K} {x : K} :
    x ∈ diamondRel R U ↔ ∃ y ∈ U, (x, y) ∈ R := Iff.rfl

@[simp, grind =] theorem diamondRel_empty {K : Type*} (R : SetRel K K) :
    diamondRel R ∅ = ∅ := by
  ext x
  simp

@[simp, grind =] theorem diamondRel_union {K : Type*} (R : SetRel K K) (U V : Set K) :
    diamondRel R (U ∪ V) = diamondRel R U ∪ diamondRel R V := by
  ext x
  simp only [mem_diamondRel_iff, Set.mem_union]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, h, hxy⟩) (fun h ↦ Or.inr ⟨y, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨y, hy, hxy⟩ ↦ ⟨y, Or.inl hy, hxy⟩)
      (fun ⟨y, hy, hxy⟩ ↦ ⟨y, Or.inr hy, hxy⟩)⟩

/-- `diamondRel R` distributes over arbitrary unions. -/
theorem diamondRel_iUnion {K : Type*} {ι : Sort*} (R : SetRel K K) (U : ι → Set K) :
    diamondRel R (⋃ i, U i) = ⋃ i, diamondRel R (U i) := by
  ext x
  simp only [mem_diamondRel_iff, Set.mem_iUnion]
  exact ⟨fun ⟨y, ⟨i, hy⟩, hxy⟩ ↦ ⟨i, y, hy, hxy⟩, fun ⟨i, y, hy, hxy⟩ ↦ ⟨y, ⟨i, hy⟩, hxy⟩⟩

/-- Admissible upper sets $U(K, \le, B)$ of a preorder `K` belonging to a collection
`B : Set (Set K)`. -/
structure KNUpset (K : Type*) [Preorder K] (B : Set (Set K)) where
  /-- The underlying subset of `K`. -/
  carrier : Set K
  /-- Upward closure of `carrier` with respect to the preorder on `K`. -/
  isUpperSet' : IsUpperSet carrier
  /-- Admissibility of `carrier` in `B`. -/
  mem_admSets' : carrier ∈ B

namespace KNUpset

section Basic

variable {K : Type*} [Preorder K] {B : Set (Set K)}

/-- `SetLike` instance viewing `KNUpset K B` as subsets of `K`. -/
instance instSetLike : SetLike (KNUpset K B) K where
  coe U := U.carrier
  coe_injective := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by congr

/-- Inclusion partial order on `KNUpset K B`. -/
instance instPartialOrder : PartialOrder (KNUpset K B) :=
  PartialOrder.ofSetLike (KNUpset K B)

@[ext] theorem ext {U V : KNUpset K B} (h : ∀ x : K, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h

@[simp, grind =] theorem coe_mk (s : Set K) (hs : IsUpperSet s) (hsB : s ∈ B) :
    ((⟨s, hs, hsB⟩ : KNUpset K B) : Set K) = s := rfl

@[simp, grind =] theorem mem_mk {s : Set K} {hs : IsUpperSet s} {hsB : s ∈ B} {x : K} :
    x ∈ (⟨s, hs, hsB⟩ : KNUpset K B) ↔ x ∈ s := Iff.rfl

@[simp] theorem carrier_eq_coe (U : KNUpset K B) : U.carrier = (U : Set K) := rfl

/-- Every `U : KNUpset K B` is upward closed. -/
theorem isUpperSet (U : KNUpset K B) : IsUpperSet (U : Set K) := U.isUpperSet'

/-- Every `U : KNUpset K B` belongs to the admissible family `B`. -/
theorem mem_admSets (U : KNUpset K B) : (U : Set K) ∈ B := U.mem_admSets'

/-- Upward closure of membership in `KNUpset K B`. -/
theorem mem_of_le {U : KNUpset K B} {x y : K} (hxy : x ≤ y) (hx : x ∈ U) : y ∈ U :=
  U.isUpperSet hxy hx

/-- Order comparison on `KNUpset K B` coincides with inclusion of underlying sets. -/
theorem le_iff_subset {U V : KNUpset K B} : U ≤ V ↔ (U : Set K) ⊆ V := Iff.rfl

end Basic

end KNUpset

/-- A *Kripke–neighbourhood frame* (KN-frame) over a poset `(K, ≤)`, consisting of an
order-compatible binary relation `rel`, a Boolean-closed family `admSets` closed under
`diamondRel`, and a monotone neighbourhood assignment `nbhd` on admissible upsets whose inverse
sets `j(U)` lie in `admSets`. -/
structure KNFrame (K : Type*) [PartialOrder K] where
  /-- The Kripke accessibility relation $R \subseteq K \times K$. -/
  rel : SetRel K K
  /-- The Boolean subalgebra of admissible subsets $B \subseteq \mathcal{P}(K)$. -/
  admSets : Set (Set K)
  /-- The neighbourhood assignment $N : K \to \mathcal{P}(U(K, \le, B))$. -/
  nbhd : K → Set (KNUpset K admSets)
  /-- Order compatibility of `rel`: $x \le y$ and $(y, z) \in R$ imply $(x, z) \in R$. -/
  rel_of_le_left : ∀ {x y z : K}, x ≤ y → (y, z) ∈ rel → (x, z) ∈ rel
  /-- Upward monotonicity of neighbourhoods on admissible upsets. -/
  nbhd_mono : ∀ {x : K} {U V : KNUpset K admSets}, U ≤ V → U ∈ nbhd x → V ∈ nbhd x
  /-- `Set.univ` is admissible. -/
  univ_mem : (Set.univ : Set K) ∈ admSets
  /-- `admSets` is closed under binary unions. -/
  union_mem : ∀ {U V : Set K}, U ∈ admSets → V ∈ admSets → U ∪ V ∈ admSets
  /-- `admSets` is closed under complements. -/
  compl_mem : ∀ {U : Set K}, U ∈ admSets → Uᶜ ∈ admSets
  /-- `admSets` is closed under `diamondRel rel`. -/
  diamond_mem : ∀ {U : Set K}, U ∈ admSets → diamondRel rel U ∈ admSets
  /-- For every admissible upset `U`, `{x : K | U ∈ nbhd x}` belongs to `admSets`. -/
  nbhdOf_mem : ∀ U : KNUpset K admSets, {x : K | U ∈ nbhd x} ∈ admSets

namespace KNFrame

section Lattice

variable {K : Type*} [PartialOrder K]

/-- The type of admissible upsets $U(K, \le, B)$ of a KN-frame `F`. -/
abbrev Upset (F : KNFrame K) : Type _ := KNUpset K F.admSets

/-- The empty set belongs to `F.admSets` as the complement of `Set.univ`. -/
theorem empty_mem (F : KNFrame K) : (∅ : Set K) ∈ F.admSets := by
  simpa using F.compl_mem F.univ_mem

/-- `F.admSets` is closed under binary intersections via De Morgan's law
`U ∩ V = (Uᶜ ∪ Vᶜ)ᶜ`. -/
theorem inter_mem (F : KNFrame K) {U V : Set K} (hU : U ∈ F.admSets) (hV : V ∈ F.admSets) :
    U ∩ V ∈ F.admSets := by
  have h : U ∩ V = (Uᶜ ∪ Vᶜ)ᶜ := by simp
  rw [h]
  exact F.compl_mem (F.union_mem (F.compl_mem hU) (F.compl_mem hV))

/-- Distributive lattice structure on `F.Upset`. -/
instance instDistribLatticeUpset (F : KNFrame K) : DistribLattice F.Upset where
  sup U V := ⟨(U : Set K) ∪ V, U.isUpperSet.union V.isUpperSet,
    F.union_mem U.mem_admSets V.mem_admSets⟩
  inf U V := ⟨(U : Set K) ∩ V, U.isUpperSet.inter V.isUpperSet,
    F.inter_mem U.mem_admSets V.mem_admSets⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf _ _ _ _ hx := by
    rcases hx with ⟨ha | hb, ha' | hc⟩
    · exact Or.inl ha
    · exact Or.inl ha
    · exact Or.inl ha'
    · exact Or.inr ⟨hb, hc⟩

/-- Bounded order structure on `F.Upset`. -/
instance instBoundedOrderUpset (F : KNFrame K) : BoundedOrder F.Upset where
  top := ⟨Set.univ, isUpperSet_univ, F.univ_mem⟩
  bot := ⟨∅, isUpperSet_empty, F.empty_mem⟩
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _

/-- `Inhabited` instance on `F.Upset` via `⊥`. -/
instance instInhabitedUpset (F : KNFrame K) : Inhabited F.Upset := ⟨⊥⟩

@[simp] theorem coe_top (F : KNFrame K) : ((⊤ : F.Upset) : Set K) = Set.univ := rfl

@[simp] theorem coe_bot (F : KNFrame K) : ((⊥ : F.Upset) : Set K) = ∅ := rfl

@[simp, grind =] theorem coe_sup {F : KNFrame K} (U V : F.Upset) :
    ((U ⊔ V : F.Upset) : Set K) = (U : Set K) ∪ V := rfl

@[simp, grind =] theorem coe_inf {F : KNFrame K} (U V : F.Upset) :
    ((U ⊓ V : F.Upset) : Set K) = (U : Set K) ∩ V := rfl

@[simp] theorem mem_top {F : KNFrame K} (x : K) : x ∈ (⊤ : F.Upset) := trivial

@[simp] theorem mem_bot {F : KNFrame K} (x : K) : x ∈ (⊥ : F.Upset) ↔ False := Iff.rfl

@[simp, grind =] theorem mem_sup_iff {F : KNFrame K} {U V : F.Upset} {x : K} :
    x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

@[simp, grind =] theorem mem_inf_iff {F : KNFrame K} {U V : F.Upset} {x : K} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

end Lattice

section Predicates

variable {K : Type*} [PartialOrder K]

/-- The admissible set $j(U) = \{x \in K \mid U \in N(x)\}$ of worlds admitting `U` as a
neighbourhood in `F`. -/
def nbhdSet (F : KNFrame K) (U : F.Upset) : Set K :=
  {x : K | U ∈ F.nbhd x}

/-- Definitional equality for `Order.KNFrame.nbhdSet`. -/
theorem nbhdSet_def (F : KNFrame K) (U : F.Upset) :
    F.nbhdSet U = {x : K | U ∈ F.nbhd x} := rfl

@[simp, grind =] theorem mem_nbhdSet_iff {F : KNFrame K} {U : F.Upset} {x : K} :
    x ∈ F.nbhdSet U ↔ U ∈ F.nbhd x := Iff.rfl

/-- `F.nbhdSet U` belongs to `F.admSets`. -/
theorem nbhdSet_mem_admSets (F : KNFrame K) (U : F.Upset) : F.nbhdSet U ∈ F.admSets :=
  F.nbhdOf_mem U

/-- A KN-frame `F` is *full* if every subset of `K` is admissible (`F.admSets = Set.univ`). -/
def IsFull (F : KNFrame K) : Prop := F.admSets = Set.univ

/-- Definitional equality for `Order.KNFrame.IsFull`. -/
theorem isFull_def (F : KNFrame K) : F.IsFull = (F.admSets = Set.univ) := rfl

/-- Characterization of `Order.KNFrame.IsFull`. -/
@[grind =] theorem isFull_iff {F : KNFrame K} : F.IsFull ↔ F.admSets = Set.univ := Iff.rfl

/-- The *standard KN-frame* associated to an order-compatible relation `R : SetRel K K`, with
`admSets := Set.univ` and principal neighbourhood filter `nbhd k := {U | k ∈ U}`. -/
def standard (R : SetRel K K) (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) :
    KNFrame K where
  rel := R
  admSets := Set.univ
  nbhd k := {U | k ∈ U}
  rel_of_le_left := hR
  nbhd_mono hUV hk := hUV hk
  univ_mem := Set.mem_univ _
  union_mem _ _ := Set.mem_univ _
  compl_mem _ := Set.mem_univ _
  diamond_mem _ := Set.mem_univ _
  nbhdOf_mem _ := Set.mem_univ _

@[simp, grind =] theorem standard_rel (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) :
    (standard R hR).rel = R := rfl

/-- Admissible sets of `KNFrame.standard R hR` are all subsets of `K`. -/
@[simp, grind =] theorem standard_admSets (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) :
    (standard R hR).admSets = Set.univ := rfl

@[simp, grind =] theorem mem_standard_nbhd_iff {R : SetRel K K}
    {hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R}
    {k : K} {U : (standard R hR).Upset} :
    U ∈ (standard R hR).nbhd k ↔ k ∈ U := Iff.rfl

/-- Every standard KN-frame is full. -/
theorem isFull_standard (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) :
    (standard R hR).IsFull := rfl

@[simp, grind =] theorem nbhdSet_standard (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    (U : (standard R hR).Upset) :
    (standard R hR).nbhdSet U = (U : Set K) := rfl

/-- A KN-frame `F` is *open* if `x ∈ U`, `(x, y) ∈ F.rel`, and `V ∈ F.nbhd y` imply
`U ⊓ V ∈ F.nbhd y` for all `x, y : K` and `U, V : F.Upset`. -/
def IsOpen (F : KNFrame K) : Prop :=
  ∀ ⦃x y : K⦄ (U V : F.Upset), x ∈ U → (x, y) ∈ F.rel → V ∈ F.nbhd y → U ⊓ V ∈ F.nbhd y

/-- Definitional equality for `Order.KNFrame.IsOpen`. -/
theorem isOpen_def (F : KNFrame K) :
    F.IsOpen =
      ∀ ⦃x y : K⦄ (U V : F.Upset), x ∈ U → (x, y) ∈ F.rel → V ∈ F.nbhd y → U ⊓ V ∈ F.nbhd y :=
  rfl

@[grind =] theorem isOpen_iff {F : KNFrame K} :
    F.IsOpen ↔
      ∀ ⦃x y : K⦄ (U V : F.Upset), x ∈ U → (x, y) ∈ F.rel → V ∈ F.nbhd y → U ⊓ V ∈ F.nbhd y :=
  Iff.rfl

/-- A KN-frame `F` is *closed* if `x ∉ U`, `(x, y) ∈ F.rel`, and `U ⊔ V ∈ F.nbhd y` imply
`V ∈ F.nbhd y` for all `x, y : K` and `U, V : F.Upset`. -/
def IsClosed (F : KNFrame K) : Prop :=
  ∀ ⦃x y : K⦄ (U V : F.Upset), x ∉ U → (x, y) ∈ F.rel → U ⊔ V ∈ F.nbhd y → V ∈ F.nbhd y

/-- Definitional equality for `Order.KNFrame.IsClosed`. -/
theorem isClosed_def (F : KNFrame K) :
    F.IsClosed =
      ∀ ⦃x y : K⦄ (U V : F.Upset), x ∉ U → (x, y) ∈ F.rel → U ⊔ V ∈ F.nbhd y → V ∈ F.nbhd y :=
  rfl

@[grind =] theorem isClosed_iff {F : KNFrame K} :
    F.IsClosed ↔
      ∀ ⦃x y : K⦄ (U V : F.Upset), x ∉ U → (x, y) ∈ F.rel → U ⊔ V ∈ F.nbhd y → V ∈ F.nbhd y :=
  Iff.rfl

end Predicates

/-! ### Strong Algebra of a KN-Frame -/

section StrongAlgebra

variable {K : Type*} [PartialOrder K]

/-- Underlying set of the frame implication $U \to_{\mathcal{K}} V$:
$\{x \in K \mid \forall y \in K,\ (x, y) \in R \land U \in N(y) \implies V \in N(y)\}$. -/
def impSet (F : KNFrame K) (U V : F.Upset) : Set K :=
  {x : K | ∀ y : K, (x, y) ∈ F.rel → U ∈ F.nbhd y → V ∈ F.nbhd y}

/-- Definitional equality for `Order.KNFrame.impSet`. -/
theorem impSet_def (F : KNFrame K) (U V : F.Upset) :
    F.impSet U V = {x : K | ∀ y : K, (x, y) ∈ F.rel → U ∈ F.nbhd y → V ∈ F.nbhd y} := rfl

@[simp, grind =] theorem mem_impSet_iff {F : KNFrame K} {U V : F.Upset} {x : K} :
    x ∈ F.impSet U V ↔ ∀ y : K, (x, y) ∈ F.rel → U ∈ F.nbhd y → V ∈ F.nbhd y := Iff.rfl

/-- Complement identity
$(U \to_{\mathcal{K}} V)^{\mathrm{c}} = \lozenge_R(j(U) \cap j(V)^{\mathrm{c}})$ for the frame
implication. -/
theorem compl_impSet_eq (F : KNFrame K) (U V : F.Upset) :
    (F.impSet U V)ᶜ = diamondRel F.rel (F.nbhdSet U ∩ (F.nbhdSet V)ᶜ) := by
  ext x
  simp only [Set.mem_compl_iff, mem_impSet_iff, mem_diamondRel_iff, Set.mem_inter_iff,
    mem_nbhdSet_iff]
  push Not
  exact ⟨fun ⟨y, hxy, hU, hV⟩ ↦ ⟨y, ⟨hU, hV⟩, hxy⟩, fun ⟨y, ⟨hU, hV⟩, hxy⟩ ↦ ⟨y, hxy, hU, hV⟩⟩

/-- `F.impSet U V` belongs to the admissible family `F.admSets`. -/
theorem impSet_mem_admSets (F : KNFrame K) (U V : F.Upset) : F.impSet U V ∈ F.admSets := by
  have h : F.impSet U V = (diamondRel F.rel (F.nbhdSet U ∩ (F.nbhdSet V)ᶜ))ᶜ := by
    rw [← compl_impSet_eq, compl_compl]
  rw [h]
  exact F.compl_mem
    (F.diamond_mem
      (F.inter_mem (F.nbhdSet_mem_admSets U) (F.compl_mem (F.nbhdSet_mem_admSets V))))

/-- `F.impSet U V` is upward closed in `K`. -/
theorem isUpperSet_impSet (F : KNFrame K) (U V : F.Upset) : IsUpperSet (F.impSet U V) :=
  fun _ _ hxx' hx y hx'y hUy ↦ hx y (F.rel_of_le_left hxx' hx'y) hUy

/-- The frame implication operation satisfies `IsImplication` on `F.Upset`. -/
theorem isImplication_impSet (F : KNFrame K) :
    IsImplication (fun U V : F.Upset ↦
      (⟨F.impSet U V, F.isUpperSet_impSet U V, F.impSet_mem_admSets U V⟩ : F.Upset)) := by
  refine isImplication_iff_eq_top_of_le_and_trans.mpr
    ⟨fun U V hUV ↦ ?_, fun U V W x ⟨hUV, hVW⟩ ↦ ?_⟩
  · ext x
    simp only [mem_top, iff_true]
    intro y _ hUy
    exact F.nbhd_mono hUV hUy
  · intro y hxy hUy
    exact hVW y hxy (hUV y hxy hUy)

/-- The strong algebra $\mathfrak{A}(\mathcal{K}) = (U(K, \le, B), \to_{\mathcal{K}})$ associated
to a KN-frame `F`. -/
def strongAlgebra (F : KNFrame K) : Order.StrongAlgebra F.Upset where
  imp U V := ⟨F.impSet U V, F.isUpperSet_impSet U V, F.impSet_mem_admSets U V⟩
  isImplication := F.isImplication_impSet

/-- Underlying set of `(F.strongAlgebra.imp U V)` equals `F.impSet U V`. -/
theorem coe_strongAlgebra_imp (F : KNFrame K) (U V : F.Upset) :
    ((F.strongAlgebra.imp U V : F.Upset) : Set K) = F.impSet U V := rfl

@[simp, grind =] theorem mem_strongAlgebra_imp_iff {F : KNFrame K} {U V : F.Upset} {x : K} :
    x ∈ F.strongAlgebra.imp U V ↔ ∀ y : K, (x, y) ∈ F.rel → U ∈ F.nbhd y → V ∈ F.nbhd y :=
  Iff.rfl

/-- If a KN-frame `F` is open, then its strong algebra `F.strongAlgebra` is open. -/
theorem isOpen_strongAlgebra_of_isOpen {F : KNFrame K} (h : F.IsOpen) :
    F.strongAlgebra.IsOpen := by
  rw [F.strongAlgebra.isOpen_iff_le_imp_inf]
  intro U V x hxU
  rw [mem_strongAlgebra_imp_iff]
  intro y hxy hVy
  exact h U V hxU hxy hVy

/-- If a KN-frame `F` is closed, then its strong algebra `F.strongAlgebra` is closed. -/
theorem isClosed_strongAlgebra_of_isClosed {F : KNFrame K} (h : F.IsClosed) :
    F.strongAlgebra.IsClosed := by
  rw [F.strongAlgebra.isClosed_iff_imp_sup_sup_eq_top]
  intro U V
  ext x
  simp only [mem_sup_iff, mem_strongAlgebra_imp_iff, mem_top, iff_true]
  by_cases hxV : x ∈ V
  · exact Or.inr hxV
  · left
    intro y hxy hUVy
    rw [sup_comm] at hUVy
    exact h V U hxV hxy hUVy

end StrongAlgebra

/-! ### Standard Frames and Fullification -/

section StandardAndFull

variable {K : Type*} [PartialOrder K]

/-- Simplified implication formula on a standard KN-frame:
`x ∈ (standard R hR).strongAlgebra.imp U V` if and only if every `R`-successor `y` of `x` in `U`
lies in `V`. -/
theorem mem_standard_strongAlgebra_imp_iff (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    {U V : (standard R hR).Upset} {x : K} :
    x ∈ (standard R hR).strongAlgebra.imp U V ↔ ∀ y : K, (x, y) ∈ R → y ∈ U → y ∈ V := by
  simp only [mem_strongAlgebra_imp_iff, standard_rel]
  rfl

/-- The implication of any standard KN-frame is meet-internalizing. -/
theorem isMeetInternalizing_standard (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) :
    IsMeetInternalizing (standard R hR).strongAlgebra.imp := by
  rw [isMeetInternalizing_iff]
  intro U V W
  ext x
  simp only [mem_inf_iff, mem_strongAlgebra_imp_iff, standard_rel, mem_standard_nbhd_iff]
  exact ⟨fun h ↦ ⟨fun y hxy hyU ↦ (h y hxy hyU).1, fun y hxy hyU ↦ (h y hxy hyU).2⟩,
    fun ⟨h₁, h₂⟩ y hxy hyU ↦ ⟨h₁ y hxy hyU, h₂ y hxy hyU⟩⟩

/-- The implication of any standard KN-frame is join-internalizing. -/
theorem isJoinInternalizing_standard (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) :
    IsJoinInternalizing (standard R hR).strongAlgebra.imp := by
  rw [isJoinInternalizing_iff]
  intro U V W
  ext x
  simp only [mem_inf_iff, mem_strongAlgebra_imp_iff, standard_rel, mem_standard_nbhd_iff,
    mem_sup_iff]
  exact ⟨fun h ↦ ⟨fun y hxy hyU ↦ h y hxy (Or.inl hyU), fun y hxy hyV ↦ h y hxy (Or.inr hyV)⟩,
    fun ⟨h₁, h₂⟩ y hxy hyUV ↦ hyUV.elim (h₁ y hxy) (h₂ y hxy)⟩

/-- Fullification $\mathcal{K}^f = (K, \le, R, \mathcal{P}(K), N^f)$ of a KN-frame `F`, dropping
admissibility restrictions and extending `F.nbhd x` to its upward closure among all upsets. -/
def toFull (F : KNFrame K) : KNFrame K where
  rel := F.rel
  admSets := Set.univ
  nbhd x := {U : KNUpset K Set.univ | ∃ V ∈ F.nbhd x, (V : Set K) ⊆ U}
  rel_of_le_left := F.rel_of_le_left
  nbhd_mono := fun hUW ⟨V, hVx, hVW⟩ ↦ ⟨V, hVx, hVW.trans hUW⟩
  univ_mem := Set.mem_univ _
  union_mem _ _ := Set.mem_univ _
  compl_mem _ := Set.mem_univ _
  diamond_mem _ := Set.mem_univ _
  nbhdOf_mem _ := Set.mem_univ _

@[simp, grind =] theorem toFull_rel (F : KNFrame K) : F.toFull.rel = F.rel := rfl

/-- Admissible sets of `F.toFull` are all subsets of `K`. -/
@[simp, grind =] theorem toFull_admSets (F : KNFrame K) : F.toFull.admSets = Set.univ := rfl

@[simp, grind =] theorem mem_toFull_nbhd_iff {F : KNFrame K} {x : K} {U : F.toFull.Upset} :
    U ∈ F.toFull.nbhd x ↔ ∃ V ∈ F.nbhd x, (V : Set K) ⊆ U := Iff.rfl

/-- The fullification `F.toFull` of any KN-frame `F` is full. -/
theorem isFull_toFull (F : KNFrame K) : F.toFull.IsFull := rfl

/-- Canonical inclusion of an admissible upset `U : F.Upset` into `F.toFull.Upset`. -/
def toFullUpset (F : KNFrame K) (U : F.Upset) : F.toFull.Upset :=
  ⟨U, U.isUpperSet, Set.mem_univ _⟩

@[simp, grind =] theorem coe_toFullUpset (F : KNFrame K) (U : F.Upset) :
    (F.toFullUpset U : Set K) = U := rfl

@[simp, grind =] theorem mem_toFullUpset_iff {F : KNFrame K} {U : F.Upset} {x : K} :
    x ∈ F.toFullUpset U ↔ x ∈ U := Iff.rfl

/-- Neighbourhood preservation for admissible upsets under passage to `F.toFull`:
`U ∈ F.nbhd x ↔ F.toFullUpset U ∈ F.toFull.nbhd x`. -/
theorem mem_nbhd_iff_mem_toFull_nbhd (F : KNFrame K) (x : K) (U : F.Upset) :
    U ∈ F.nbhd x ↔ F.toFullUpset U ∈ F.toFull.nbhd x :=
  ⟨fun hU ↦ ⟨U, hU, Set.Subset.rfl⟩,
    fun ⟨_, hVx, hVU⟩ ↦ F.nbhd_mono hVU hVx⟩

/-- Bundled strong algebra embedding $\mathfrak{A}(\mathcal{K}) \hookrightarrow
\mathfrak{A}(\mathcal{K}^f)$ induced by fullification. -/
def toFullEmbedding (F : KNFrame K) :
    Order.StrongAlgebraEmbedding F.strongAlgebra F.toFull.strongAlgebra where
  toFun := F.toFullUpset
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_imp' U V := by
    ext x
    simp only [mem_toFullUpset_iff, mem_strongAlgebra_imp_iff, toFull_rel]
    exact ⟨fun h y hxy hU ↦
        (F.mem_nbhd_iff_mem_toFull_nbhd y V).mp
          (h y hxy ((F.mem_nbhd_iff_mem_toFull_nbhd y U).mpr hU)),
      fun h y hxy hU ↦
        (F.mem_nbhd_iff_mem_toFull_nbhd y V).mpr
          (h y hxy ((F.mem_nbhd_iff_mem_toFull_nbhd y U).mp hU))⟩
  map_le_map_iff' := Iff.rfl

@[simp] theorem coe_toFullEmbedding (F : KNFrame K) :
    ⇑(F.toFullEmbedding) = F.toFullUpset := rfl

/-- Evaluation of `F.toFullEmbedding` on an upset `U : F.Upset`. -/
theorem toFullEmbedding_apply (F : KNFrame K) (U : F.Upset) :
    F.toFullEmbedding U = F.toFullUpset U := rfl

end StandardAndFull

end KNFrame

section FullificationCounterexample

private lemma antidiagBool_le_eq {x y : {p : Bool × Bool // p.1 ≠ p.2}} (hxy : x ≤ y) :
    x = y := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  obtain ⟨⟨c, d⟩, hcd⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp at hab hcd
  · rfl
  · exact False.elim (Bool.false_ne_true (Bool.eq_false_of_le_false hxy.2).symm)
  · exact False.elim (Bool.false_ne_true (Bool.eq_false_of_le_false hxy.1).symm)
  · rfl

private lemma antidiagBool_isUpperSet (s : Set {p : Bool × Bool // p.1 ≠ p.2}) :
    IsUpperSet s := fun _ _ hxy hx ↦
  (antidiagBool_le_eq hxy) ▸ hx

/-- Concrete 2-point discrete poset KN-frame witness with `admSets = {∅, Set.univ}`,
`rel = Set.univ`, and `nbhd _ = {⊤}` whose openness and closedness are both lost upon passage to
its fullification `toFull`. -/
def toFullCounterexampleKNFrame : KNFrame {p : Bool × Bool // p.1 ≠ p.2} where
  rel := Set.univ
  admSets := {∅, Set.univ}
  nbhd _ := {U | (U : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ}
  rel_of_le_left _ _ := trivial
  nbhd_mono hUV hU := Set.eq_univ_iff_forall.mpr fun x ↦
    KNUpset.le_iff_subset.mp hUV (hU.symm ▸ Set.mem_univ x)
  univ_mem := Set.mem_insert_of_mem _ rfl
  union_mem := by
    rintro U V (rfl | rfl) (rfl | rfl) <;> simp
  compl_mem := by
    rintro U (rfl | rfl) <;> simp
  diamond_mem := by
    rintro U (rfl | rfl)
    · simp
    · have huniv :
          diamondRel (Set.univ : SetRel {p : Bool × Bool // p.1 ≠ p.2} _) Set.univ = Set.univ := by
        ext x
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, trivial⟩⟩
      rw [huniv]
      exact Set.mem_insert_of_mem _ rfl
  nbhdOf_mem U := by
    rcases U.mem_admSets with hU | hU
    · have hempty :
          {x : {p : Bool × Bool // p.1 ≠ p.2} |
            U ∈ ({W : KNUpset {p : Bool × Bool // p.1 ≠ p.2} {∅, Set.univ} |
              (W : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ} : Set _)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hUniv
        have hmem :
            (⟨(true, false), by decide⟩ : {p : Bool × Bool // p.1 ≠ p.2}) ∈ (∅ : Set _) := by
          rw [← hU, hUniv]
          exact Set.mem_univ _
        exact hmem
      rw [hempty]
      exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff] at hU
      have huniv :
          {x : {p : Bool × Bool // p.1 ≠ p.2} |
            U ∈ ({W : KNUpset {p : Bool × Bool // p.1 ≠ p.2} {∅, Set.univ} |
              (W : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ} : Set _)} = Set.univ := by
        ext x
        simp [hU]
      rw [huniv]
      exact Set.mem_insert_of_mem _ rfl

/-- `toFullCounterexampleKNFrame` is open. -/
theorem isOpen_toFullCounterexampleKNFrame : toFullCounterexampleKNFrame.IsOpen := by
  rw [KNFrame.isOpen_iff]
  intro x y U V hxU _ hVy
  change (V : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ at hVy
  have hUeq : (U : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ := by
    rcases U.mem_admSets with hU | hU
    · have hx : x ∈ (U : Set {p : Bool × Bool // p.1 ≠ p.2}) := hxU
      rw [hU] at hx
      exact False.elim hx
    · exact Set.mem_singleton_iff.mp hU
  change ((U ⊓ V : toFullCounterexampleKNFrame.Upset) : Set {p : Bool × Bool // p.1 ≠ p.2}) =
    Set.univ
  simp [hUeq, hVy]

/-- `toFullCounterexampleKNFrame` is closed. -/
theorem isClosed_toFullCounterexampleKNFrame : toFullCounterexampleKNFrame.IsClosed := by
  rw [KNFrame.isClosed_iff]
  intro x y U V hxU _ hUVy
  change ((U ⊔ V : toFullCounterexampleKNFrame.Upset) : Set {p : Bool × Bool // p.1 ≠ p.2}) =
    Set.univ at hUVy
  have hUeq : (U : Set {p : Bool × Bool // p.1 ≠ p.2}) = ∅ := by
    rcases U.mem_admSets with hU | hU
    · exact hU
    · have hUniv : (U : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ :=
        Set.mem_singleton_iff.mp hU
      have hx' : x ∈ (U : Set {p : Bool × Bool // p.1 ≠ p.2}) := by
        rw [hUniv]
        exact Set.mem_univ x
      exact False.elim (hxU hx')
  change (V : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ
  simpa [hUeq] using hUVy

/-- The fullification `toFullCounterexampleKNFrame.toFull` is not open. -/
theorem not_isOpen_toFull_toFullCounterexampleKNFrame :
    ¬ toFullCounterexampleKNFrame.toFull.IsOpen := by
  rw [KNFrame.isOpen_iff]
  intro hOpen
  let p0 : {p : Bool × Bool // p.1 ≠ p.2} := ⟨(true, false), by decide⟩
  let p1 : {p : Bool × Bool // p.1 ≠ p.2} := ⟨(false, true), by decide⟩
  let U : toFullCounterexampleKNFrame.toFull.Upset :=
    ⟨{p0}, antidiagBool_isUpperSet {p0}, Set.mem_univ _⟩
  have hinf := @hOpen p0 p0 U ⊤ (Set.mem_singleton p0) trivial
    ⟨⊤, show (⊤ : toFullCounterexampleKNFrame.Upset) ∈ toFullCounterexampleKNFrame.nbhd p0 from
      rfl, Set.Subset.rfl⟩
  obtain ⟨W, hWp0, hWsub⟩ := (KNFrame.mem_toFull_nbhd_iff).mp hinf
  change (W : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ at hWp0
  have hp1mem : p1 ∈ (U ⊓ ⊤ : toFullCounterexampleKNFrame.toFull.Upset) :=
    hWsub (hWp0.symm ▸ Set.mem_univ p1)
  have hp1eq : p1 = p0 := hp1mem.1
  have hfst : false = true := congrArg (fun q ↦ q.1.1) hp1eq
  exact Bool.false_ne_true hfst

/-- The fullification `toFullCounterexampleKNFrame.toFull` is not closed. -/
theorem not_isClosed_toFull_toFullCounterexampleKNFrame :
    ¬ toFullCounterexampleKNFrame.toFull.IsClosed := by
  rw [KNFrame.isClosed_iff]
  intro hClosed
  let p0 : {p : Bool × Bool // p.1 ≠ p.2} := ⟨(true, false), by decide⟩
  let p1 : {p : Bool × Bool // p.1 ≠ p.2} := ⟨(false, true), by decide⟩
  let U : toFullCounterexampleKNFrame.toFull.Upset :=
    ⟨{p0}, antidiagBool_isUpperSet {p0}, Set.mem_univ _⟩
  let V : toFullCounterexampleKNFrame.toFull.Upset :=
    ⟨{p1}, antidiagBool_isUpperSet {p1}, Set.mem_univ _⟩
  have hxnotU : p1 ∉ U := fun hp ↦ by
    have hfst : false = true := congrArg (fun q ↦ q.1.1) (Set.mem_singleton_iff.mp hp)
    exact Bool.false_ne_true hfst
  have hUVuniv : (⊤ : toFullCounterexampleKNFrame.Upset).carrier ⊆ (U ⊔ V : Set _) := by
    intro q _
    obtain ⟨⟨a, b⟩, hab⟩ := q
    cases a <;> cases b
    · exact False.elim (hab rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact False.elim (hab rfl)
  have hV := @hClosed p1 p0 U V hxnotU trivial ⟨⊤, rfl, hUVuniv⟩
  obtain ⟨W, hWp0, hWsub⟩ := (KNFrame.mem_toFull_nbhd_iff).mp hV
  change (W : Set {p : Bool × Bool // p.1 ≠ p.2}) = Set.univ at hWp0
  have hp0mem : p0 ∈ V := hWsub (hWp0.symm ▸ Set.mem_univ p0)
  have hfst : true = false := congrArg (fun q ↦ q.1.1) (Set.mem_singleton_iff.mp hp0mem)
  exact Bool.false_ne_true hfst.symm

/-- Passage from a KN-frame `F` to its fullification `F.toFull` preserves neither openness nor
closedness in general. -/
theorem exists_knFrame_isOpen_isClosed_not_toFull :
    ∃ (K : Type) (_ : PartialOrder K) (F : KNFrame K),
      F.IsOpen ∧ F.IsClosed ∧ ¬ F.toFull.IsOpen ∧ ¬ F.toFull.IsClosed :=
  ⟨{p : Bool × Bool // p.1 ≠ p.2}, inferInstance, toFullCounterexampleKNFrame,
    isOpen_toFullCounterexampleKNFrame, isClosed_toFullCounterexampleKNFrame,
    not_isOpen_toFull_toFullCounterexampleKNFrame,
    not_isClosed_toFull_toFullCounterexampleKNFrame⟩

end FullificationCounterexample

/-! ### Standard Open and Closed Frames and Separation Witness -/

namespace KNFrame

section StandardOpenClosed

variable {K : Type*} [PartialOrder K]

/-- A standard KN-frame `(K, ≤, R)` is open whenever $R \subseteq {\le}$. -/
theorem isOpen_standard_of_subset_le (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    (hsub : ∀ ⦃x y : K⦄, (x, y) ∈ R → x ≤ y) :
    (standard R hR).IsOpen := by
  rw [isOpen_iff]
  intro x y U V hxU hxy hVy
  rw [mem_standard_nbhd_iff] at hVy ⊢
  rw [mem_inf_iff]
  exact ⟨U.mem_of_le (hsub hxy) hxU, hVy⟩

/-- The strong algebra of a standard KN-frame `(K, ≤, R)` is open whenever $R \subseteq {\le}$. -/
theorem isOpen_standard_strongAlgebra_of_subset_le (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    (hsub : ∀ ⦃x y : K⦄, (x, y) ∈ R → x ≤ y) :
    (standard R hR).strongAlgebra.IsOpen :=
  isOpen_strongAlgebra_of_isOpen (isOpen_standard_of_subset_le R hR hsub)

/-- A standard KN-frame `(K, ≤, R)` is closed whenever $R^{\mathrm{op}} \subseteq {\le}$
(i.e. `(x, y) ∈ R → y ≤ x`). -/
theorem isClosed_standard_of_inv_subset_le (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    (hsub : ∀ ⦃x y : K⦄, (x, y) ∈ R → y ≤ x) :
    (standard R hR).IsClosed := by
  rw [isClosed_iff]
  intro x y U V hxU hxy hUVy
  rw [mem_standard_nbhd_iff] at hUVy ⊢
  rw [mem_sup_iff] at hUVy
  exact hUVy.elim (fun hyU ↦ False.elim (hxU (U.mem_of_le (hsub hxy) hyU))) id

/-- The strong algebra of a standard KN-frame `(K, ≤, R)` is closed whenever
$R^{\mathrm{op}} \subseteq {\le}$ (i.e. `(x, y) ∈ R → y ≤ x`). -/
theorem isClosed_standard_strongAlgebra_of_inv_subset_le (R : SetRel K K)
    (hR : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    (hsub : ∀ ⦃x y : K⦄, (x, y) ∈ R → y ≤ x) :
    (standard R hR).strongAlgebra.IsClosed :=
  isClosed_strongAlgebra_of_isClosed (isClosed_standard_of_inv_subset_le R hR hsub)

end StandardOpenClosed

end KNFrame

section ClosedNotOpenWitness

/-- Explicit 2-element standard KN-frame over `Bool` (`false ≤ true`) with relation
`{(true, false), (false, false)}`, yielding a closed implication that is not open. -/
def closedNotOpenStandardKNFrame : KNFrame Bool :=
  KNFrame.standard {(true, false), (false, false)} fun {x _ z} _ hyz ↦ by
    have hz : z = false := by
      rcases hyz with h | h <;> exact congrArg Prod.snd h
    subst hz
    cases x
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- `closedNotOpenStandardKNFrame.strongAlgebra` is closed. -/
theorem isClosed_closedNotOpenStandardKNFrame_strongAlgebra :
    closedNotOpenStandardKNFrame.strongAlgebra.IsClosed :=
  KNFrame.isClosed_standard_strongAlgebra_of_inv_subset_le _ _ fun {_ y} hxy ↦ by
    have hy : y = false := by
      rcases hxy with h | h <;> exact congrArg Prod.snd h
    subst hy
    exact Bool.false_le _

/-- `closedNotOpenStandardKNFrame.strongAlgebra` is not open, witnessed by `⊤` and `{true}`. -/
theorem not_isOpen_closedNotOpenStandardKNFrame_strongAlgebra :
    ¬ closedNotOpenStandardKNFrame.strongAlgebra.IsOpen := by
  intro hOpen
  let V : closedNotOpenStandardKNFrame.Upset :=
    ⟨{true}, fun a b hab ha ↦ by
      rw [Set.mem_singleton_iff] at ha ⊢
      subst ha
      cases b
      · exact False.elim (Bool.false_ne_true (Bool.eq_false_of_le_false hab).symm)
      · rfl, Set.mem_univ _⟩
  have hle : V ≤ closedNotOpenStandardKNFrame.strongAlgebra.imp ⊤ V :=
    closedNotOpenStandardKNFrame.strongAlgebra.le_imp_of_isOpen hOpen V ⊤
  have htrue : true ∈ closedNotOpenStandardKNFrame.strongAlgebra.imp ⊤ V :=
    hle (Set.mem_singleton true)
  rw [KNFrame.mem_strongAlgebra_imp_iff] at htrue
  have hfalse : false ∈ V :=
    htrue false (Or.inl rfl) (KNFrame.mem_top (F := closedNotOpenStandardKNFrame) false)
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp hfalse)

end ClosedNotOpenWitness

section InvSubsetLeCharacterization

/-- Order-compatibility of `R : SetRel K K` together with $R^{\mathrm{op}} \subseteq {\le}$ holds
if and only if every right-fiber `{y | (y, z) ∈ R}` is downward closed and every pair `(y, z) ∈ R`
has `z` minimal in `K` with `z ≤ y`. -/
theorem invSubsetLe_compat_iff {K : Type*} [PartialOrder K] (R : SetRel K K) :
    ((∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) ∧
        ∀ ⦃x y : K⦄, (x, y) ∈ R → y ≤ x) ↔
      (∀ z : K, IsLowerSet {y : K | (y, z) ∈ R}) ∧
        ∀ ⦃y z : K⦄, (y, z) ∈ R → (∀ w : K, w ≤ z → w = z) ∧ z ≤ y := by
  refine ⟨fun ⟨hCompat, hInv⟩ ↦ ⟨fun z _ _ hba ha ↦ hCompat hba ha, fun y z hyz ↦ ?_⟩,
    fun ⟨hLower, hMin⟩ ↦ ⟨fun hxy hyz ↦ hLower _ hxy hyz, fun _ _ hxy ↦ (hMin hxy).2⟩⟩
  refine ⟨fun w hwz ↦ le_antisymm hwz ?_, hInv hyz⟩
  exact hInv (hCompat (hwz.trans (hInv hyz)) hyz)

/-- Under order-compatibility and $R^{\mathrm{op}} \subseteq {\le}$, distinct right-fibers of `R`
are disjoint: `(y, z₁) ∈ R` and `(y, z₂) ∈ R` force `z₁ = z₂`. -/
theorem invSubsetLe_compat_right_unique {K : Type*} [PartialOrder K] {R : SetRel K K}
    (hCompat : ∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R)
    (hInv : ∀ ⦃x y : K⦄, (x, y) ∈ R → y ≤ x)
    {y z₁ z₂ : K} (h₁ : (y, z₁) ∈ R) (h₂ : (y, z₂) ∈ R) : z₁ = z₂ :=
  le_antisymm (hInv (hCompat (hInv h₂) h₁)) (hInv (hCompat (hInv h₁) h₂))

/-- Order-compatibility of `R : SetRel K K` together with both $R \subseteq {\le}$ and
$R^{\mathrm{op}} \subseteq {\le}$ holds if and only if `R` is the identity diagonal over a subset
`L` of minimal elements of `K`. -/
theorem subsetLe_and_invSubsetLe_compat_iff {K : Type*} [PartialOrder K] (R : SetRel K K) :
    ((∀ {x y z : K}, x ≤ y → (y, z) ∈ R → (x, z) ∈ R) ∧
        (∀ ⦃x y : K⦄, (x, y) ∈ R → x ≤ y) ∧ (∀ ⦃x y : K⦄, (x, y) ∈ R → y ≤ x)) ↔
      ∃ L : Set K, (∀ k ∈ L, ∀ w : K, w ≤ k → w = k) ∧
        R = {(x, y) : K × K | x = y ∧ y ∈ L} := by
  refine ⟨fun ⟨hCompat, hSub, hInv⟩ ↦ ⟨{k : K | (k, k) ∈ R}, ?_, ?_⟩, ?_⟩
  · intro k hk w hwk
    exact le_antisymm hwk (hInv (hCompat hwk hk))
  · ext ⟨x, y⟩
    refine ⟨fun hxy ↦ ?_, fun ⟨hEq, hy⟩ ↦ hEq ▸ hy⟩
    have hEq : x = y := le_antisymm (hSub hxy) (hInv hxy)
    exact ⟨hEq, hEq ▸ hxy⟩
  · rintro ⟨L, hMin, rfl⟩
    refine ⟨fun {x y z} hxy ⟨hyz, hzL⟩ ↦ ⟨hMin z hzL x (hyz ▸ hxy), hzL⟩,
      fun _ _ ⟨hEq, _⟩ ↦ hEq.le, fun _ _ ⟨hEq, _⟩ ↦ hEq.ge⟩

/-- On the 3-element chain `Fin 3` (`0 < 1 < 2`), the two-element graph relation `{(2, 0), (0, 0)}`
over the minimal element `0` with `f 0 = 2 ≥ 0` fails order-compatibility at `1 ≤ 2`. -/
theorem not_compat_twoPointGraphFin3 :
    ¬ ∀ {x y z : Fin 3}, x ≤ y →
        (y, z) ∈ ({(2, 0), (0, 0)} : SetRel (Fin 3) (Fin 3)) →
        (x, z) ∈ ({(2, 0), (0, 0)} : SetRel (Fin 3) (Fin 3)) := by
  intro hCompat
  have hmem : ((1 : Fin 3), (0 : Fin 3)) ∈ ({(2, 0), (0, 0)} : SetRel (Fin 3) (Fin 3)) :=
    hCompat (show (1 : Fin 3) ≤ 2 by decide) (Or.inl rfl)
  rcases hmem with h | h <;> exact absurd (congrArg Prod.fst h) (by decide)

/-- Relation `{(2, 0), (1, 0), (0, 0)}` on the 3-element chain `Fin 3` (`0 < 1 < 2`). -/
def chainThreeInvRel : SetRel (Fin 3) (Fin 3) :=
  {(2, 0), (1, 0), (0, 0)}

/-- `chainThreeInvRel` is order-compatible and satisfies $R^{\mathrm{op}} \subseteq {\le}$. -/
theorem chainThreeInvRel_compat_and_invSubsetLe :
    (∀ {x y z : Fin 3}, x ≤ y → (y, z) ∈ chainThreeInvRel → (x, z) ∈ chainThreeInvRel) ∧
      ∀ ⦃x y : Fin 3⦄, (x, y) ∈ chainThreeInvRel → y ≤ x := by
  refine ⟨fun {x y z} _ hyz ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hz : z = 0 := by
      rcases hyz with h | h | h <;> exact congrArg Prod.snd h
    subst hz
    fin_cases x
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · have hy : y = 0 := by
      rcases hxy with h | h | h <;> exact congrArg Prod.snd h
    subst hy
    exact Fin.zero_le x

/-- `chainThreeInvRel` cannot be written in the form
`{(f k, k) | k ∈ L} ∪ {(k, k) | k ∈ L}` for any subset `L` of minimal elements of `Fin 3` and any
function `f : L → Fin 3`. -/
theorem not_exists_graph_eq_chainThreeInvRel :
    ¬ ∃ (L : Set (Fin 3)) (_ : ∀ k ∈ L, ∀ w : Fin 3, w ≤ k → w = k) (f : L → Fin 3),
        chainThreeInvRel = {(x, y) : Fin 3 × Fin 3 | ∃ hy : y ∈ L, x = f ⟨y, hy⟩ ∨ x = y} := by
  rintro ⟨L, _, f, hEq⟩
  have h10 : ((1 : Fin 3), (0 : Fin 3)) ∈ chainThreeInvRel := Or.inr (Or.inl rfl)
  have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈ chainThreeInvRel := Or.inl rfl
  rw [hEq] at h10 h20
  obtain ⟨h0L, h1f⟩ := h10
  obtain ⟨_, h2f⟩ := h20
  have hf1 : f ⟨0, h0L⟩ = 1 :=
    (h1f.resolve_right (by decide)).symm
  have hf2 : f ⟨0, h0L⟩ = 2 :=
    (h2f.resolve_right (by decide)).symm
  exact absurd (hf1.symm.trans hf2) (by decide)

end InvSubsetLeCharacterization

end Order

end Papers.arxiv_2405_04625

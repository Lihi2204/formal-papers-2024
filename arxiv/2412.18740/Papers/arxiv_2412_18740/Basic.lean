module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension

/-!
# Poset Dimension, Chain Conditions, and Set-Family Foundations

This module develops the order-theoretic and set-family foundations from Section 2 (together
with the cover, basis-set, and domination definitions used later in Sections 3.3, 3.5, and 4) of
Cory H. Colbert, *Chain Conditions and Optimal Elements in Generalized Union-Closed Families of
Sets* (`arXiv:2412.18740`).

On partially ordered sets $(X, \le)$, we relate the length $\ell(C) = |C| - 1$ of finite nonempty
chains $C \subseteq X$ (`chainLength`) to `Order.krullDim X`, connect `Order.height` and
`Order.coheight` to the Krull dimensions of down-sets `Set.Iic x` and up-sets `Set.Ici x`,
characterize height-$1$ elements, and prove that finite-dimensional preorders satisfy both the
descending chain condition (`WellFoundedLT`) and the ascending chain condition (`WellFoundedGT`).

On set families $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ ordered by inclusion, we formalize
nontriviality, member-containing and member-avoiding subfamilies $\mathcal{F}_x$ and
$\mathcal{F}_x^c$, the neighborhood collection $\mathscr{N}(\mathcal{F}) = \{\mathcal{F}_x :
x \in U_{\mathcal{F}}\}$, separating families, the finite / countable / arbitrary union-closure
hierarchy, abundant elements, optimal elements, covert elements, basis sets, $x$-covers, family
domination, and the existence of minimal and maximal members under chain conditions.

## Main declarations

- `Papers.arxiv_2412_18740.chainLength`, `Papers.arxiv_2412_18740.chainLength_le_krullDim`,
  `Papers.arxiv_2412_18740.krullDim_eq_iSup_chainLength`: length $|C| - 1$ of a finite chain
  and its supremum characterization of `Order.krullDim`.
- `Papers.arxiv_2412_18740.height_eq_krullDim_downSet`,
  `Papers.arxiv_2412_18740.coheight_eq_krullDim_upSet`,
  `Papers.arxiv_2412_18740.height_eq_one_iff`: down-set/up-set characterizations of `Order.height`
  and `Order.coheight`, and height-one characterization.
- `Papers.arxiv_2412_18740.wellFoundedLT_of_krullDim_ne_top`,
  `Papers.arxiv_2412_18740.wellFoundedGT_of_krullDim_ne_top`,
  `Papers.arxiv_2412_18740.wellFoundedLT_of_finiteDimensionalOrder`,
  `Papers.arxiv_2412_18740.wellFoundedGT_of_finiteDimensionalOrder`: descending and ascending
  chain conditions for finite-dimensional preorders.
- `Papers.arxiv_2412_18740.IsNontrivialFamily`, `Papers.arxiv_2412_18740.containingSubfamily`,
  `Papers.arxiv_2412_18740.avoidingSubfamily`, `Papers.arxiv_2412_18740.containingSubfamilies`,
  `Papers.arxiv_2412_18740.IsSeparatingFamily`, `Papers.arxiv_2412_18740.IsUnionClosed`,
  `Papers.arxiv_2412_18740.IsCountablyUnionClosed`,
  `Papers.arxiv_2412_18740.IsArbitrarilyUnionClosed`, `Papers.arxiv_2412_18740.IsAbundant`,
  `Papers.arxiv_2412_18740.IsOptimal`, `Papers.arxiv_2412_18740.IsCovert`,
  `Papers.arxiv_2412_18740.IsBasisSet`, `Papers.arxiv_2412_18740.IsElemCover`,
  `Papers.arxiv_2412_18740.DominatesFamily`: core set-family predicates and operations.
- `Papers.arxiv_2412_18740.minimal_mem_iff_isMin_subtype`,
  `Papers.arxiv_2412_18740.maximal_mem_iff_isMax_subtype`,
  `Papers.arxiv_2412_18740.exists_minimal_mem_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_minimal_subset_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_maximal_mem_of_wellFoundedGT`,
  `Papers.arxiv_2412_18740.exists_maximal_superset_of_wellFoundedGT`: correspondence between
  `Minimal`/`Maximal` on $(\mathcal{F}, \subseteq)$ and `IsMin`/`IsMax` on the subtype
  $\mathcal{F}$, and existence under chain conditions.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 2, Definition
  `\label{posetDefinitions}` (lines 179–181): `chainLength`, `chainLength_le_krullDim`,
  `krullDim_eq_iSup_chainLength`, `height_eq_krullDim_downSet`, `coheight_eq_krullDim_upSet`,
  `height_eq_one_iff`, `wellFoundedLT_of_krullDim_ne_top`, `wellFoundedGT_of_krullDim_ne_top`,
  `wellFoundedLT_of_finiteDimensionalOrder`, `wellFoundedGT_of_finiteDimensionalOrder`.
- Section 2, Definition `\label{familyDefinitions}` (lines 184–186): `IsNontrivialFamily`,
  `isNontrivialFamily_iff_nonempty_and_ne_singleton_empty`, `containingSubfamily`,
  `avoidingSubfamily`, `containingSubfamilies`, `IsSeparatingFamily`, `IsUnionClosed`,
  `IsCountablyUnionClosed`, `IsArbitrarilyUnionClosed`, `IsAbundant`,
  `isAbundant_iff_cardinal_le`, `isAbundant_iff_ncard_of_finite`, `IsOptimal`, `isOptimal_iff`.
- Section 2, Remark `\label{minFmaxF}` (lines 188–190): `minimal_mem_iff_isMin_subtype`,
  `maximal_mem_iff_isMax_subtype`, `exists_minimal_mem_of_wellFoundedLT`,
  `exists_minimal_subset_of_wellFoundedLT`, `exists_maximal_mem_of_wellFoundedGT`,
  `exists_maximal_superset_of_wellFoundedGT`.
- Section 3.3 (lines 259–272), Section 3.5 (lines 308–310), and Section 4 (lines 473–475):
  `IsCovert`, `IsCovert.isAbundant`, `IsBasisSet`, `IsElemCover`, `isElemCover_iff`,
  `DominatesFamily`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

section PosetFoundations

/-- The length $\ell(C) = |C| - 1$ of a finite subset (in particular, a finite nonempty chain)
`C` of `X`. -/
def chainLength {X : Type u} (C : Finset X) : ℕ :=
  C.card - 1

theorem chainLength_def {X : Type u} (C : Finset X) :
    chainLength C = C.card - 1 := by
  rfl

@[simp, grind =]
theorem chainLength_eq {X : Type u} (C : Finset X) :
    chainLength C = C.card - 1 := by
  rfl

private lemma exists_ltSeries_of_isChain {X : Type u} [PartialOrder X] :
    ∀ (n : ℕ) {C : Finset X}, IsChain (· ≤ ·) (C : Set X) → C.Nonempty → C.card - 1 = n →
      ∃ p : LTSeries X, p.length = n ∧ ∀ i, p i ∈ C
  | 0, _, _, ⟨x, hx⟩, _ => ⟨RelSeries.singleton _ x, rfl, fun _ ↦ hx⟩
  | n + 1, C, hC, hne, hcard => by
      classical
      have hne_sub : (Set.univ : Set (C : Set X)).Nonempty :=
        ⟨⟨hne.choose, hne.choose_spec⟩, Set.mem_univ _⟩
      obtain ⟨⟨m, hm⟩, -, hmin⟩ := wellFounded_lt.has_min (Set.univ : Set (C : Set X)) hne_sub
      let C' : Finset X := C.erase m
      have hC'_card : C'.card = n + 1 := by
        rw [Finset.card_erase_of_mem hm, hcard]
      have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by lia)
      have hC'_chain : IsChain (· ≤ ·) (C' : Set X) :=
        hC.mono (by intro y hy; exact Finset.mem_of_mem_erase hy)
      obtain ⟨p, hp_len, hp_mem⟩ :=
        exists_ltSeries_of_isChain n hC'_chain hC'_ne (by lia)
      have hhead_mem' : p.head ∈ C' := hp_mem 0
      have hhead_mem : p.head ∈ C := Finset.mem_of_mem_erase hhead_mem'
      have hhead_ne : p.head ≠ m := Finset.ne_of_mem_erase hhead_mem'
      have hnot_lt : ¬ p.head < m := fun hlt ↦
        hmin ⟨p.head, hhead_mem⟩ (Set.mem_univ _) hlt
      have hm_le : m ≤ p.head := hC.le_of_not_gt hhead_mem hm hnot_lt
      have hm_lt : m < p.head := lt_of_le_of_ne hm_le hhead_ne.symm
      refine ⟨p.cons m hm_lt, by simp [hp_len], fun i ↦ ?_⟩
      have hmem_list : (p.cons m hm_lt) i ∈ (p.cons m hm_lt).toList := by
        rw [RelSeries.mem_toList]
        exact ⟨i, rfl⟩
      rw [RelSeries.toList_cons, List.mem_cons] at hmem_list
      rcases hmem_list with heq | hmem_p
      · rw [heq]
        exact Finset.mem_coe.mp hm
      · rw [RelSeries.mem_toList] at hmem_p
        rcases hmem_p with ⟨j, hj⟩
        rw [← hj]
        exact Finset.mem_of_mem_erase (hp_mem j)

/-- Every finite nonempty chain `C` in a partial order `X` has chain length bounded above by the
Krull dimension `Order.krullDim X`. -/
theorem chainLength_le_krullDim {X : Type u} [PartialOrder X] {C : Finset X}
    (hC : IsChain (· ≤ ·) (C : Set X)) (hne : C.Nonempty) :
    (chainLength C : WithBot ℕ∞) ≤ Order.krullDim X := by
  obtain ⟨p, hp_len, -⟩ := exists_ltSeries_of_isChain (chainLength C) hC hne rfl
  rw [← hp_len]
  exact LTSeries.length_le_krullDim p

/-- For any partial order `X`, `Order.krullDim X` equals the supremum of `(chainLength C)` over
all finite nonempty chains `C` in `X`. -/
theorem krullDim_eq_iSup_chainLength (X : Type u) [PartialOrder X] :
    Order.krullDim X =
      ⨆ (C : Finset X) (_ : IsChain (· ≤ ·) (C : Set X)) (_ : C.Nonempty),
        (chainLength C : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup_le fun C ↦ iSup_le fun hC ↦ iSup_le fun hne ↦
    chainLength_le_krullDim hC hne)
  rw [Order.krullDim]
  refine iSup_le fun p ↦ ?_
  classical
  let C : Finset X := Finset.univ.image p
  have hC_coe : (C : Set X) = Set.range p := by
    simp [C]
  have hC_chain : IsChain (· ≤ ·) (C : Set X) := by
    rw [hC_coe]
    exact p.monotone.isChain_range
  have hC_ne : C.Nonempty := ⟨p 0, Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
  have hC_len : chainLength C = p.length := by
    rw [chainLength_eq, Finset.card_image_of_injective _ p.strictMono.injective, Finset.card_univ,
      Fintype.card_fin]
    lia
  rw [← hC_len]
  exact le_iSup_of_le C (le_iSup_of_le hC_chain (le_iSup_of_le hC_ne le_rfl))

/-- The height `Order.height x` of `x` in a preorder `X` equals the Krull dimension of its
down-set `Set.Iic x`. -/
theorem height_eq_krullDim_downSet {X : Type u} [Preorder X] (x : X) :
    (Order.height x : WithBot ℕ∞) = Order.krullDim (Set.Iic x) :=
  Order.height_eq_krullDim_Iic x

/-- The coheight `Order.coheight x` of `x` in a preorder `X` equals the Krull dimension of its
up-set `Set.Ici x`. -/
theorem coheight_eq_krullDim_upSet {X : Type u} [Preorder X] (x : X) :
    (Order.coheight x : WithBot ℕ∞) = Order.krullDim (Set.Ici x) :=
  Order.coheight_eq_krullDim_Ici x

/-- An element `x` in a preorder `X` has height `1` if and only if there exists a strictly smaller
element `y < x`, and every element strictly below `x` is minimal. -/
theorem height_eq_one_iff {X : Type u} [Preorder X] (x : X) :
    Order.height x = 1 ↔ (∃ y : X, y < x) ∧ ∀ y : X, y < x → IsMin y := by
  have hcoe : Order.height x = ((1 : ℕ) : ℕ∞) ↔
      Order.height x < ⊤ ∧ (1 = 0 ∨ ∃ y < x, Order.height y = ((1 - 1 : ℕ) : ℕ∞)) ∧
        ∀ y < x, Order.height y < ((1 : ℕ) : ℕ∞) :=
    Order.height_eq_coe_iff (x := x) (n := 1)
  simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, one_ne_zero, false_or,
    Order.height_eq_zero] at hcoe
  constructor
  · intro hx
    obtain ⟨-, ⟨y, hyx, -⟩, hlt⟩ := hcoe.mp hx
    refine ⟨⟨y, hyx⟩, fun z hzx ↦ ?_⟩
    have hzero : Order.height z = 0 := by
      have hz := hlt z hzx
      cases hz_val : Order.height z with
      | top => simp [hz_val] at hz
      | coe n =>
        rw [hz_val, Nat.cast_lt_one] at hz
        simp [hz]
    exact Order.height_eq_zero.mp hzero
  · rintro ⟨⟨y, hyx⟩, hall⟩
    refine hcoe.mpr ⟨?_, ⟨y, hyx, hall y hyx⟩, fun z hzx ↦ ?_⟩
    · have hle : Order.height x ≤ 1 := by
        refine Order.height_le_coe_iff.mpr fun z hzx ↦ ?_
        rw [Order.height_eq_zero.mpr (hall z hzx)]
        exact zero_lt_one
      exact hle.trans_lt ENat.one_lt_top
    · rw [Order.height_eq_zero.mpr (hall z hzx)]
      exact zero_lt_one

/-- Any preorder whose Krull dimension is not `⊤` satisfies the descending chain condition
(`WellFoundedLT`). -/
theorem wellFoundedLT_of_krullDim_ne_top {X : Type u} [Preorder X]
    (h : Order.krullDim X ≠ ⊤) : WellFoundedLT X := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact WellFounded.intro isEmptyElim
  · have hnot_inf : ¬ InfiniteDimensionalOrder X := mt Order.krullDim_eq_top_iff.mpr h
    have hfin : FiniteDimensionalOrder X := not_infiniteDimensionalOrder_iff.mp hnot_inf
    exact SetRel.IsWellFounded.of_finiteDimensional (r := {(a, b) : X × X | a < b})

/-- Any preorder whose Krull dimension is not `⊤` satisfies the ascending chain condition
(`WellFoundedGT`). -/
theorem wellFoundedGT_of_krullDim_ne_top {X : Type u} [Preorder X]
    (h : Order.krullDim X ≠ ⊤) : WellFoundedGT X := by
  have hdual : Order.krullDim Xᵒᵈ ≠ ⊤ := by rwa [Order.krullDim_orderDual]
  have hwf : WellFoundedLT Xᵒᵈ := wellFoundedLT_of_krullDim_ne_top hdual
  exact (wellFoundedGT_dual_iff Xᵒᵈ).mp hwf

/-- Any finite-dimensional preorder satisfies the descending chain condition (`WellFoundedLT`). -/
theorem wellFoundedLT_of_finiteDimensionalOrder (X : Type u) [Preorder X]
    [FiniteDimensionalOrder X] : WellFoundedLT X :=
  wellFoundedLT_of_krullDim_ne_top Order.krullDim_ne_top_of_finiteDimensionalOrder

/-- Any finite-dimensional preorder satisfies the ascending chain condition (`WellFoundedGT`). -/
theorem wellFoundedGT_of_finiteDimensionalOrder (X : Type u) [Preorder X]
    [FiniteDimensionalOrder X] : WellFoundedGT X :=
  wellFoundedGT_of_krullDim_ne_top Order.krullDim_ne_top_of_finiteDimensionalOrder

end PosetFoundations

section SetFamilies

variable {α : Type u}

/-- A family of sets `ℱ : Set (Set α)` is *nontrivial* if `ℱ` is nonempty and its universe
`⋃₀ ℱ` is nonempty. -/
def IsNontrivialFamily (ℱ : Set (Set α)) : Prop :=
  ℱ.Nonempty ∧ (⋃₀ ℱ).Nonempty

theorem isNontrivialFamily_def {ℱ : Set (Set α)} :
    IsNontrivialFamily ℱ ↔ ℱ.Nonempty ∧ (⋃₀ ℱ).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem isNontrivialFamily_iff {ℱ : Set (Set α)} :
    IsNontrivialFamily ℱ ↔ (⋃₀ ℱ).Nonempty :=
  ⟨fun h ↦ h.2, fun ⟨_, hx⟩ ↦
    let ⟨A, hA, _⟩ := mem_sUnion.mp hx
    ⟨⟨A, hA⟩, ⟨_, hx⟩⟩⟩

/-- Every nontrivial family of sets is nonempty. -/
theorem IsNontrivialFamily.nonempty {ℱ : Set (Set α)} (h : IsNontrivialFamily ℱ) :
    ℱ.Nonempty := h.1

/-- The universe `⋃₀ ℱ` of a nontrivial family of sets `ℱ` is nonempty. -/
theorem IsNontrivialFamily.sUnion_nonempty {ℱ : Set (Set α)} (h : IsNontrivialFamily ℱ) :
    (⋃₀ ℱ).Nonempty := h.2

/-- A family of sets `ℱ` is nontrivial if and only if `ℱ` is nonempty and `ℱ ≠ {∅}`. -/
theorem isNontrivialFamily_iff_nonempty_and_ne_singleton_empty {ℱ : Set (Set α)} :
    IsNontrivialFamily ℱ ↔ ℱ.Nonempty ∧ ℱ ≠ {∅} := by
  refine ⟨fun ⟨hne, hsU⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hne_empty⟩ ↦ ⟨hne, ?_⟩⟩
  · rintro rfl
    simp at hsU
  · by_contra hsU
    rw [not_nonempty_iff_eq_empty, sUnion_eq_empty] at hsU
    apply hne_empty
    ext A
    simp only [mem_singleton_iff]
    refine ⟨fun hA ↦ hsU A hA, ?_⟩
    rintro rfl
    obtain ⟨B, hB⟩ := hne
    rwa [← hsU B hB]

/-- The subfamily $\mathcal{F}_x = \{A \in \mathcal{F} : x \in A\}$ of members of `ℱ` containing
`x`. -/
def containingSubfamily (ℱ : Set (Set α)) (x : α) : Set (Set α) := {A ∈ ℱ | x ∈ A}

theorem containingSubfamily_def (ℱ : Set (Set α)) (x : α) :
    containingSubfamily ℱ x = {A ∈ ℱ | x ∈ A} := by rfl

@[simp, grind =]
theorem mem_containingSubfamily {ℱ : Set (Set α)} {x : α} {A : Set α} :
    A ∈ containingSubfamily ℱ x ↔ A ∈ ℱ ∧ x ∈ A := by rfl

/-- The subfamily `containingSubfamily ℱ x` is contained in `ℱ`. -/
theorem containingSubfamily_subset {ℱ : Set (Set α)} {x : α} :
    containingSubfamily ℱ x ⊆ ℱ := by
  intro A hA
  exact (mem_containingSubfamily.mp hA).1

@[simp]
theorem containingSubfamily_nonempty {ℱ : Set (Set α)} {x : α} :
    (containingSubfamily ℱ x).Nonempty ↔ x ∈ ⋃₀ ℱ := by
  simp [Set.Nonempty, mem_sUnion]

/-- The subfamily $\mathcal{F}_x^c = \mathcal{F} \setminus \mathcal{F}_x$ of members of `ℱ` not
containing `x`. -/
def avoidingSubfamily (ℱ : Set (Set α)) (x : α) : Set (Set α) := ℱ \ containingSubfamily ℱ x

theorem avoidingSubfamily_def (ℱ : Set (Set α)) (x : α) :
    avoidingSubfamily ℱ x = ℱ \ containingSubfamily ℱ x := by rfl

@[simp, grind =]
theorem mem_avoidingSubfamily {ℱ : Set (Set α)} {x : α} {A : Set α} :
    A ∈ avoidingSubfamily ℱ x ↔ A ∈ ℱ ∧ x ∉ A := by
  rw [avoidingSubfamily_def, mem_sdiff, mem_containingSubfamily]
  exact ⟨fun ⟨hA, hx⟩ ↦ ⟨hA, fun hxA ↦ hx ⟨hA, hxA⟩⟩, fun ⟨hA, hxA⟩ ↦ ⟨hA, fun h ↦ hxA h.2⟩⟩

/-- The subfamily `avoidingSubfamily ℱ x` is contained in `ℱ`. -/
theorem avoidingSubfamily_subset {ℱ : Set (Set α)} {x : α} :
    avoidingSubfamily ℱ x ⊆ ℱ := by
  rw [avoidingSubfamily_def]
  exact sdiff_subset

@[simp]
theorem containingSubfamily_union_avoidingSubfamily {ℱ : Set (Set α)} {x : α} :
    containingSubfamily ℱ x ∪ avoidingSubfamily ℱ x = ℱ := by
  rw [avoidingSubfamily_def]
  exact union_sdiff_cancel containingSubfamily_subset

/-- The containing and avoiding subfamilies of `ℱ` at `x` are disjoint. -/
theorem disjoint_containingSubfamily_avoidingSubfamily {ℱ : Set (Set α)} {x : α} :
    Disjoint (containingSubfamily ℱ x) (avoidingSubfamily ℱ x) := by
  rw [avoidingSubfamily_def]
  exact disjoint_sdiff_right

/-- The neighborhood collection
$\mathscr{N}(\mathcal{F}) = \{\mathcal{F}_x : x \in U_{\mathcal{F}}\}$ of member-containing
subfamilies indexed by elements of the universe `⋃₀ ℱ`. -/
def containingSubfamilies (ℱ : Set (Set α)) : Set (Set (Set α)) :=
  containingSubfamily ℱ '' (⋃₀ ℱ)

theorem containingSubfamilies_def (ℱ : Set (Set α)) :
    containingSubfamilies ℱ = containingSubfamily ℱ '' (⋃₀ ℱ) := by rfl

@[simp, grind =]
theorem mem_containingSubfamilies {ℱ : Set (Set α)} {𝒜 : Set (Set α)} :
    𝒜 ∈ containingSubfamilies ℱ ↔ ∃ x ∈ ⋃₀ ℱ, containingSubfamily ℱ x = 𝒜 := by rfl

/-- For every `x ∈ ⋃₀ ℱ`, `containingSubfamily ℱ x` belongs to `containingSubfamilies ℱ`. -/
theorem containingSubfamily_mem_containingSubfamilies {ℱ : Set (Set α)} {x : α}
    (hx : x ∈ ⋃₀ ℱ) : containingSubfamily ℱ x ∈ containingSubfamilies ℱ :=
  mem_image_of_mem _ hx

/-- A family of sets `ℱ` is *separating* if the map $x \mapsto \mathcal{F}_x$ is injective on the
universe `⋃₀ ℱ`. -/
def IsSeparatingFamily (ℱ : Set (Set α)) : Prop := Set.InjOn (containingSubfamily ℱ) (⋃₀ ℱ)

theorem isSeparatingFamily_def {ℱ : Set (Set α)} :
    IsSeparatingFamily ℱ ↔ Set.InjOn (containingSubfamily ℱ) (⋃₀ ℱ) := Iff.rfl

@[simp, grind =]
theorem isSeparatingFamily_iff {ℱ : Set (Set α)} :
    IsSeparatingFamily ℱ ↔
      ∀ ⦃x⦄, x ∈ ⋃₀ ℱ → ∀ ⦃y⦄, y ∈ ⋃₀ ℱ →
        containingSubfamily ℱ x = containingSubfamily ℱ y → x = y := Iff.rfl

/-- In a separating family `ℱ`, two elements of `⋃₀ ℱ` with the same containing subfamily are
equal. -/
theorem IsSeparatingFamily.eq_of_containingSubfamily_eq {ℱ : Set (Set α)}
    (hℱ : IsSeparatingFamily ℱ) {x y : α} (hx : x ∈ ⋃₀ ℱ) (hy : y ∈ ⋃₀ ℱ)
    (hxy : containingSubfamily ℱ x = containingSubfamily ℱ y) : x = y := hℱ hx hy hxy

/-- A family of sets `ℱ` is *union-closed* if `A ∪ B ∈ ℱ` for all `A, B ∈ ℱ`. -/
def IsUnionClosed (ℱ : Set (Set α)) : Prop := ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ∪ B ∈ ℱ

theorem isUnionClosed_def {ℱ : Set (Set α)} :
    IsUnionClosed ℱ ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ∪ B ∈ ℱ := Iff.rfl

theorem isUnionClosed_iff {ℱ : Set (Set α)} :
    IsUnionClosed ℱ ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ∪ B ∈ ℱ := Iff.rfl

/-- Closure under binary unions in a union-closed family. -/
theorem IsUnionClosed.union_mem {ℱ : Set (Set α)} (hℱ : IsUnionClosed ℱ)
    {A B : Set α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) : A ∪ B ∈ ℱ := hℱ hA hB

/-- Any union-closed family is closed under nonempty `Finset`-indexed unions. -/
theorem IsUnionClosed.biUnion_finset_mem {ℱ : Set (Set α)} (hℱ : IsUnionClosed ℱ)
    {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {f : ι → Set α}
    (hf : ∀ i ∈ s, f i ∈ ℱ) : (⋃ i ∈ s, f i) ∈ ℱ := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i =>
      simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
      have heq : (⋃ j ∈ Finset.cons i t hit, f j) = f i ∪ ⋃ j ∈ t, f j := by
        ext x
        simp
      rw [heq]
      exact hℱ.union_mem (hf i (Finset.mem_cons_self i t))
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- A family of sets is union-closed if and only if it is closed under unions of finite nonempty
subcollections. -/
theorem isUnionClosed_iff_sUnion_finite_nonempty {ℱ : Set (Set α)} :
    IsUnionClosed ℱ ↔ ∀ ⦃S⦄, S ⊆ ℱ → S.Finite → S.Nonempty → ⋃₀ S ∈ ℱ := by
  refine ⟨fun hℱ S hS hfin hne ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · have hmem : (⋃ B ∈ hfin.toFinset, B) ∈ ℱ :=
      hℱ.biUnion_finset_mem (hfin.toFinset_nonempty.mpr hne)
        (fun B hB ↦ hS (hfin.mem_toFinset.mp hB))
    have heq : (⋃ B ∈ hfin.toFinset, B) = ⋃₀ S := by
      ext x
      simp [mem_sUnion]
    rwa [← heq]
  · have hS : ({A, B} : Set (Set α)) ⊆ ℱ := by
      intro C hC
      rcases mem_insert_iff.mp hC with rfl | hCB
      · exact hA
      · exact mem_singleton_iff.mp hCB ▸ hB
    simpa [sUnion_pair] using h hS ((finite_singleton B).insert A) (insert_nonempty A {B})

/-- If `ℱ` is union-closed, then `containingSubfamily ℱ x` is union-closed. -/
theorem IsUnionClosed.containingSubfamily {ℱ : Set (Set α)} (hℱ : IsUnionClosed ℱ) (x : α) :
    IsUnionClosed (containingSubfamily ℱ x) :=
  fun _ hA _ hB ↦ ⟨hℱ.union_mem hA.1 hB.1, mem_union_left _ hA.2⟩

/-- If `ℱ` is union-closed, then `avoidingSubfamily ℱ x` is union-closed. -/
theorem IsUnionClosed.avoidingSubfamily {ℱ : Set (Set α)} (hℱ : IsUnionClosed ℱ) (x : α) :
    IsUnionClosed (avoidingSubfamily ℱ x) := by
  intro A hA B hB
  rw [mem_avoidingSubfamily] at hA hB ⊢
  exact ⟨hℱ.union_mem hA.1 hB.1, fun hx ↦ hx.elim hA.2 hB.2⟩

/-- A family of sets `ℱ` is *countably union-closed* if `⋃₀ S ∈ ℱ` for every countable nonempty
subcollection `S ⊆ ℱ`. -/
def IsCountablyUnionClosed (ℱ : Set (Set α)) : Prop :=
  ∀ ⦃S⦄, S ⊆ ℱ → S.Countable → S.Nonempty → ⋃₀ S ∈ ℱ

theorem isCountablyUnionClosed_def {ℱ : Set (Set α)} :
    IsCountablyUnionClosed ℱ ↔ ∀ ⦃S⦄, S ⊆ ℱ → S.Countable → S.Nonempty → ⋃₀ S ∈ ℱ :=
  Iff.rfl

theorem isCountablyUnionClosed_iff {ℱ : Set (Set α)} :
    IsCountablyUnionClosed ℱ ↔ ∀ ⦃S⦄, S ⊆ ℱ → S.Countable → S.Nonempty → ⋃₀ S ∈ ℱ :=
  Iff.rfl

/-- Closure under countable nonempty `sUnion` in a countably union-closed family. -/
theorem IsCountablyUnionClosed.sUnion_mem {ℱ : Set (Set α)} (hℱ : IsCountablyUnionClosed ℱ)
    {S : Set (Set α)} (hS : S ⊆ ℱ) (hcnt : S.Countable) (hne : S.Nonempty) : ⋃₀ S ∈ ℱ :=
  hℱ hS hcnt hne

/-- Any countably union-closed family is closed under `ℕ`-indexed unions of its members. -/
theorem IsCountablyUnionClosed.iUnion_nat_mem {ℱ : Set (Set α)} (hℱ : IsCountablyUnionClosed ℱ)
    {f : ℕ → Set α} (hf : ∀ n, f n ∈ ℱ) : (⋃ n, f n) ∈ ℱ := by
  rw [← sUnion_range]
  exact hℱ (range_subset_iff.mpr hf) (countable_range f) (range_nonempty f)

/-- A family of sets is countably union-closed if and only if it is closed under `ℕ`-indexed
unions of sequences in the family. -/
theorem isCountablyUnionClosed_iff_nat_iUnion {ℱ : Set (Set α)} :
    IsCountablyUnionClosed ℱ ↔ ∀ f : ℕ → Set α, (∀ n, f n ∈ ℱ) → (⋃ n, f n) ∈ ℱ := by
  refine ⟨fun hℱ f hf ↦ hℱ.iUnion_nat_mem hf, fun h S hS hcnt hne ↦ ?_⟩
  obtain ⟨f, rfl⟩ := hcnt.exists_eq_range hne
  rw [sUnion_range]
  exact h f fun n ↦ hS (mem_range_self n)

/-- Every countably union-closed family is union-closed. -/
theorem IsCountablyUnionClosed.isUnionClosed {ℱ : Set (Set α)} (hℱ : IsCountablyUnionClosed ℱ) :
    IsUnionClosed ℱ :=
  isUnionClosed_iff_sUnion_finite_nonempty.mpr fun _ hS hfin hne ↦ hℱ hS hfin.countable hne

/-- A family of sets `ℱ` is *arbitrarily union-closed* if `⋃₀ S ∈ ℱ` for every nonempty
subcollection `S ⊆ ℱ`. -/
def IsArbitrarilyUnionClosed (ℱ : Set (Set α)) : Prop :=
  ∀ ⦃S⦄, S ⊆ ℱ → S.Nonempty → ⋃₀ S ∈ ℱ

theorem isArbitrarilyUnionClosed_def {ℱ : Set (Set α)} :
    IsArbitrarilyUnionClosed ℱ ↔ ∀ ⦃S⦄, S ⊆ ℱ → S.Nonempty → ⋃₀ S ∈ ℱ :=
  Iff.rfl

theorem isArbitrarilyUnionClosed_iff {ℱ : Set (Set α)} :
    IsArbitrarilyUnionClosed ℱ ↔ ∀ ⦃S⦄, S ⊆ ℱ → S.Nonempty → ⋃₀ S ∈ ℱ :=
  Iff.rfl

/-- Closure under nonempty `sUnion` in an arbitrarily union-closed family. -/
theorem IsArbitrarilyUnionClosed.sUnion_mem {ℱ : Set (Set α)}
    (hℱ : IsArbitrarilyUnionClosed ℱ) {S : Set (Set α)} (hS : S ⊆ ℱ) (hne : S.Nonempty) :
    ⋃₀ S ∈ ℱ :=
  hℱ hS hne

/-- A family of sets on `α : Type u` is arbitrarily union-closed if and only if it is closed under
unions indexed by any nonempty `ι : Type u`. -/
theorem isArbitrarilyUnionClosed_iff_iUnion {ℱ : Set (Set α)} :
    IsArbitrarilyUnionClosed ℱ ↔
      ∀ (ι : Type u) [Nonempty ι] (f : ι → Set α), (∀ i, f i ∈ ℱ) → (⋃ i, f i) ∈ ℱ := by
  refine ⟨fun hℱ ι _ f hf ↦ ?_, fun h S hS hne ↦ ?_⟩
  · rw [← sUnion_range]
    exact hℱ (range_subset_iff.mpr hf) (range_nonempty f)
  · have : Nonempty S := hne.to_subtype
    have heq : (⋃ A : S, A.1) = ⋃₀ S := by
      ext x
      simp [mem_sUnion]
    rw [← heq]
    exact h S Subtype.val fun A ↦ hS A.2

/-- Every arbitrarily union-closed family is countably union-closed. -/
theorem IsArbitrarilyUnionClosed.isCountablyUnionClosed {ℱ : Set (Set α)}
    (hℱ : IsArbitrarilyUnionClosed ℱ) : IsCountablyUnionClosed ℱ :=
  fun _ hS _ hne ↦ hℱ hS hne

/-- Every arbitrarily union-closed family is union-closed. -/
theorem IsArbitrarilyUnionClosed.isUnionClosed {ℱ : Set (Set α)}
    (hℱ : IsArbitrarilyUnionClosed ℱ) : IsUnionClosed ℱ :=
  hℱ.isCountablyUnionClosed.isUnionClosed

/-- Any nonempty arbitrarily union-closed family contains its own universe `⋃₀ ℱ`. -/
theorem IsArbitrarilyUnionClosed.sUnion_self_mem {ℱ : Set (Set α)}
    (hℱ : IsArbitrarilyUnionClosed ℱ) (hne : ℱ.Nonempty) : ⋃₀ ℱ ∈ ℱ :=
  hℱ Subset.rfl hne

/-- An element `x` is *abundant* in a family of sets `ℱ` if `x ∈ ⋃₀ ℱ` and there exists an
injective map from `avoidingSubfamily ℱ x` into `containingSubfamily ℱ x`. -/
def IsAbundant (ℱ : Set (Set α)) (x : α) : Prop :=
  x ∈ ⋃₀ ℱ ∧ Nonempty (avoidingSubfamily ℱ x ↪ containingSubfamily ℱ x)

theorem isAbundant_def {ℱ : Set (Set α)} {x : α} :
    IsAbundant ℱ x ↔ x ∈ ⋃₀ ℱ ∧ Nonempty (avoidingSubfamily ℱ x ↪ containingSubfamily ℱ x) :=
  Iff.rfl

@[simp, grind =]
theorem isAbundant_iff {ℱ : Set (Set α)} {x : α} :
    IsAbundant ℱ x ↔ x ∈ ⋃₀ ℱ ∧ Nonempty (avoidingSubfamily ℱ x ↪ containingSubfamily ℱ x) :=
  Iff.rfl

/-- Every abundant element of `ℱ` belongs to the universe `⋃₀ ℱ`. -/
theorem IsAbundant.mem_sUnion {ℱ : Set (Set α)} {x : α} (hx : IsAbundant ℱ x) :
    x ∈ ⋃₀ ℱ :=
  hx.1

/-- An abundant element admits an injection from `avoidingSubfamily ℱ x` into
`containingSubfamily ℱ x`. -/
theorem IsAbundant.nonempty_embedding {ℱ : Set (Set α)} {x : α} (hx : IsAbundant ℱ x) :
    Nonempty (avoidingSubfamily ℱ x ↪ containingSubfamily ℱ x) :=
  hx.2

/-- Cardinal characterization of abundance: `x` is abundant in `ℱ` if and only if `x ∈ ⋃₀ ℱ` and
`Cardinal.mk (avoidingSubfamily ℱ x) ≤ Cardinal.mk (containingSubfamily ℱ x)`. -/
theorem isAbundant_iff_cardinal_le {ℱ : Set (Set α)} {x : α} :
    IsAbundant ℱ x ↔
      x ∈ ⋃₀ ℱ ∧
        Cardinal.mk (avoidingSubfamily ℱ x) ≤ Cardinal.mk (containingSubfamily ℱ x) := by
  rw [isAbundant_iff, Cardinal.le_def]

/-- For a finite family `ℱ`, an element `x` is abundant in `ℱ` if and only if `x ∈ ⋃₀ ℱ` and `x`
belongs to at least half of the sets in `ℱ` (`ℱ.ncard ≤ 2 * (containingSubfamily ℱ x).ncard`). -/
theorem isAbundant_iff_ncard_of_finite {ℱ : Set (Set α)} {x : α} (hℱ : ℱ.Finite) :
    IsAbundant ℱ x ↔ x ∈ ⋃₀ ℱ ∧ ℱ.ncard ≤ 2 * (containingSubfamily ℱ x).ncard := by
  have hcont : (containingSubfamily ℱ x).Finite := hℱ.subset containingSubfamily_subset
  have havoid : (avoidingSubfamily ℱ x).Finite := hℱ.subset avoidingSubfamily_subset
  have hsum : ℱ.ncard = (containingSubfamily ℱ x).ncard + (avoidingSubfamily ℱ x).ncard := by
    conv_lhs => rw [← containingSubfamily_union_avoidingSubfamily (ℱ := ℱ) (x := x)]
    exact ncard_union_eq disjoint_containingSubfamily_avoidingSubfamily hcont havoid
  rw [isAbundant_iff_cardinal_le, ← Set.cast_ncard havoid, ← Set.cast_ncard hcont, Nat.cast_le]
  exact and_congr_right fun _ ↦ by lia

/-- An element `x` is *optimal* in a family of sets `ℱ` if `x ∈ ⋃₀ ℱ` and
`containingSubfamily ℱ x` is maximal with respect to inclusion in `containingSubfamilies ℱ`. -/
def IsOptimal (ℱ : Set (Set α)) (x : α) : Prop :=
  x ∈ ⋃₀ ℱ ∧ Maximal (· ∈ containingSubfamilies ℱ) (containingSubfamily ℱ x)

theorem isOptimal_def {ℱ : Set (Set α)} {x : α} :
    IsOptimal ℱ x ↔
      x ∈ ⋃₀ ℱ ∧ Maximal (· ∈ containingSubfamilies ℱ) (containingSubfamily ℱ x) :=
  Iff.rfl

/-- Unfolded characterization of optimality: `x` is optimal in `ℱ` if and only if `x ∈ ⋃₀ ℱ` and
for every `y ∈ ⋃₀ ℱ`, `containingSubfamily ℱ x ⊆ containingSubfamily ℱ y` implies equality. -/
theorem isOptimal_iff {ℱ : Set (Set α)} {x : α} :
    IsOptimal ℱ x ↔
      x ∈ ⋃₀ ℱ ∧ ∀ ⦃y⦄, y ∈ ⋃₀ ℱ →
        containingSubfamily ℱ x ⊆ containingSubfamily ℱ y →
        containingSubfamily ℱ x = containingSubfamily ℱ y := by
  refine ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, fun y hy hsub ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hx, ?_⟩⟩
  · exact (hmax.eq_of_ge (containingSubfamily_mem_containingSubfamilies hy) hsub).symm
  · refine ⟨containingSubfamily_mem_containingSubfamilies hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hsub
    exact (h hy hsub).symm.subset

/-- Every optimal element of `ℱ` belongs to `⋃₀ ℱ`. -/
theorem IsOptimal.mem_sUnion {ℱ : Set (Set α)} {x : α} (hx : IsOptimal ℱ x) :
    x ∈ ⋃₀ ℱ :=
  hx.1

/-- If `x` is optimal in `ℱ`, then `containingSubfamily ℱ x` is maximal in
`containingSubfamilies ℱ`. -/
theorem IsOptimal.maximal {ℱ : Set (Set α)} {x : α} (hx : IsOptimal ℱ x) :
    Maximal (· ∈ containingSubfamilies ℱ) (containingSubfamily ℱ x) :=
  hx.2

/-- If `x` is optimal in `ℱ` and `y ∈ ⋃₀ ℱ` satisfies
`containingSubfamily ℱ x ⊆ containingSubfamily ℱ y`, then the two subfamilies are equal. -/
theorem IsOptimal.containingSubfamily_eq_of_subset {ℱ : Set (Set α)} {x : α}
    (hx : IsOptimal ℱ x) {y : α} (hy : y ∈ ⋃₀ ℱ)
    (hsub : containingSubfamily ℱ x ⊆ containingSubfamily ℱ y) :
    containingSubfamily ℱ x = containingSubfamily ℱ y :=
  (isOptimal_iff.mp hx).2 hy hsub

/-- An element `x` is *covert* in a family of sets `ℱ` if `x ∈ ⋃₀ ℱ`, `{x} ∉ ℱ`, and `A ∪ {x} ∈ ℱ`
for every `A ∈ avoidingSubfamily ℱ x`. -/
def IsCovert (ℱ : Set (Set α)) (x : α) : Prop :=
  x ∈ ⋃₀ ℱ ∧ {x} ∉ ℱ ∧ ∀ ⦃A⦄, A ∈ avoidingSubfamily ℱ x → A ∪ {x} ∈ ℱ

theorem isCovert_def {ℱ : Set (Set α)} {x : α} :
    IsCovert ℱ x ↔ x ∈ ⋃₀ ℱ ∧ {x} ∉ ℱ ∧ ∀ ⦃A⦄, A ∈ avoidingSubfamily ℱ x → A ∪ {x} ∈ ℱ :=
  Iff.rfl

@[simp, grind =]
theorem isCovert_iff {ℱ : Set (Set α)} {x : α} :
    IsCovert ℱ x ↔ x ∈ ⋃₀ ℱ ∧ {x} ∉ ℱ ∧ ∀ ⦃A⦄, A ∈ avoidingSubfamily ℱ x → A ∪ {x} ∈ ℱ :=
  Iff.rfl

/-- Every covert element of `ℱ` is abundant in `ℱ` via the injection `A ↦ A ∪ {x}`. -/
theorem IsCovert.isAbundant {ℱ : Set (Set α)} {x : α} (hx : IsCovert ℱ x) :
    IsAbundant ℱ x := by
  refine ⟨hx.1, ⟨⟨fun A ↦ ⟨A.1 ∪ {x}, hx.2.2 A.2, mem_union_right _ (mem_singleton x)⟩, ?_⟩⟩⟩
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hAB
  have hval : A ∪ {x} = B ∪ {x} := congrArg Subtype.val hAB
  rw [mem_avoidingSubfamily] at hA hB
  apply Subtype.ext
  ext y
  by_cases hy : y = x
  · subst hy
    simp [hA.2, hB.2]
  · have hmem : y ∈ A ∪ {x} ↔ y ∈ B ∪ {x} := by rw [hval]
    simpa [hy] using hmem

/-- A member `B` of `ℱ` is a *basis set* in `ℱ` if `B = X ∪ Y` with `X, Y ∈ ℱ` implies `B = X` or
`B = Y`. -/
def IsBasisSet (ℱ : Set (Set α)) (B : Set α) : Prop :=
  B ∈ ℱ ∧ ∀ ⦃X⦄, X ∈ ℱ → ∀ ⦃Y⦄, Y ∈ ℱ → B = X ∪ Y → B = X ∨ B = Y

theorem isBasisSet_def {ℱ : Set (Set α)} {B : Set α} :
    IsBasisSet ℱ B ↔ B ∈ ℱ ∧ ∀ ⦃X⦄, X ∈ ℱ → ∀ ⦃Y⦄, Y ∈ ℱ → B = X ∪ Y → B = X ∨ B = Y :=
  Iff.rfl

@[simp, grind =]
theorem isBasisSet_iff {ℱ : Set (Set α)} {B : Set α} :
    IsBasisSet ℱ B ↔ B ∈ ℱ ∧ ∀ ⦃X⦄, X ∈ ℱ → ∀ ⦃Y⦄, Y ∈ ℱ → B = X ∪ Y → B = X ∨ B = Y :=
  Iff.rfl

/-- In a family of sets `ℱ`, `B` is an *$x$-cover* of `A` if `A, B ∈ ℱ`, `x ∈ B`, and `B` covers
`A` in the inclusion poset `(ℱ, ⊆)`. -/
def IsElemCover (ℱ : Set (Set α)) (x : α) (A B : Set α) : Prop :=
  ∃ (hA : A ∈ ℱ) (hB : B ∈ ℱ), x ∈ B ∧ (⟨A, hA⟩ : ℱ) ⋖ (⟨B, hB⟩ : ℱ)

theorem isElemCover_def {ℱ : Set (Set α)} {x : α} {A B : Set α} :
    IsElemCover ℱ x A B ↔
      ∃ (hA : A ∈ ℱ) (hB : B ∈ ℱ), x ∈ B ∧ (⟨A, hA⟩ : ℱ) ⋖ (⟨B, hB⟩ : ℱ) :=
  Iff.rfl

/-- Explicit set-theoretic characterization of an $x$-cover in `(ℱ, ⊆)`. -/
theorem isElemCover_iff {ℱ : Set (Set α)} {x : α} {A B : Set α} :
    IsElemCover ℱ x A B ↔
      A ∈ ℱ ∧ B ∈ containingSubfamily ℱ x ∧ A ⊂ B ∧
        ∀ ⦃C⦄, C ∈ ℱ → A ⊆ C → C ⊆ B → C = A ∨ C = B := by
  constructor
  · rintro ⟨hA, hB, hxB, hcov⟩
    rw [covBy_iff_lt_and_eq_or_eq] at hcov
    refine ⟨hA, ⟨hB, hxB⟩, hcov.1, fun C hC hAC hCB ↦ ?_⟩
    rcases hcov.2 ⟨C, hC⟩ hAC hCB with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro ⟨hA, ⟨hB, hxB⟩, hAB, hmid⟩
    refine ⟨hA, hB, hxB, covBy_iff_lt_and_eq_or_eq.mpr ⟨hAB, ?_⟩⟩
    rintro ⟨C, hC⟩ hAC hCB
    rcases hmid hC hAC hCB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- If `B` is an $x$-cover of `A` in `ℱ`, then `A ∈ ℱ`. -/
theorem IsElemCover.mem_left {ℱ : Set (Set α)} {x : α} {A B : Set α}
    (h : IsElemCover ℱ x A B) : A ∈ ℱ :=
  (isElemCover_iff.mp h).1

/-- If `B` is an $x$-cover of `A` in `ℱ`, then `B ∈ containingSubfamily ℱ x`. -/
theorem IsElemCover.mem_containingSubfamily {ℱ : Set (Set α)} {x : α} {A B : Set α}
    (h : IsElemCover ℱ x A B) : B ∈ containingSubfamily ℱ x :=
  (isElemCover_iff.mp h).2.1

/-- If `B` is an $x$-cover of `A` in `ℱ`, then `A ⊂ B`. -/
theorem IsElemCover.ssubset {ℱ : Set (Set α)} {x : α} {A B : Set α}
    (h : IsElemCover ℱ x A B) : A ⊂ B :=
  (isElemCover_iff.mp h).2.2.1

/-- If `B` is an $x$-cover of `A` in `ℱ`, then `(⟨A, _⟩ : ℱ) ⋖ ⟨B, _⟩`. -/
theorem IsElemCover.covBy {ℱ : Set (Set α)} {x : α} {A B : Set α}
    (h : IsElemCover ℱ x A B) :
    (⟨A, h.mem_left⟩ : ℱ) ⋖ ⟨B, (containingSubfamily_subset h.mem_containingSubfamily)⟩ := by
  have hiff := isElemCover_iff.mp h
  refine covBy_iff_lt_and_eq_or_eq.mpr ⟨hiff.2.2.1, fun ⟨C, hC⟩ hAC hCB ↦ ?_⟩
  rcases hiff.2.2.2 hC hAC hCB with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A family of sets `ℱ` *dominates* `𝒢` if every member of `ℱ` contains some member of `𝒢`. -/
def DominatesFamily (ℱ 𝒢 : Set (Set α)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ → ∃ B ∈ 𝒢, B ⊆ A

theorem dominatesFamily_def {ℱ 𝒢 : Set (Set α)} :
    DominatesFamily ℱ 𝒢 ↔ ∀ ⦃A⦄, A ∈ ℱ → ∃ B ∈ 𝒢, B ⊆ A :=
  Iff.rfl

@[simp, grind =]
theorem dominatesFamily_iff {ℱ 𝒢 : Set (Set α)} :
    DominatesFamily ℱ 𝒢 ↔ ∀ ⦃A⦄, A ∈ ℱ → ∃ B ∈ 𝒢, B ⊆ A :=
  Iff.rfl

/-- For `A ∈ ℱ`, `A` is minimal among members of `ℱ` if and only if `⟨A, hA⟩` is minimal in the
subtype poset `(ℱ, ⊆)`. -/
theorem minimal_mem_iff_isMin_subtype {ℱ : Set (Set α)} {A : Set α} (hA : A ∈ ℱ) :
    Minimal (· ∈ ℱ) A ↔ IsMin (⟨A, hA⟩ : ℱ) := by
  refine ⟨fun h ⟨B, hB⟩ hBA ↦ h.2 hB hBA, fun h ↦ ⟨hA, fun B hB hBA ↦ h (b := ⟨B, hB⟩) hBA⟩⟩

/-- For `A ∈ ℱ`, `A` is maximal among members of `ℱ` if and only if `⟨A, hA⟩` is maximal in the
subtype poset `(ℱ, ⊆)`. -/
theorem maximal_mem_iff_isMax_subtype {ℱ : Set (Set α)} {A : Set α} (hA : A ∈ ℱ) :
    Maximal (· ∈ ℱ) A ↔ IsMax (⟨A, hA⟩ : ℱ) := by
  refine ⟨fun h ⟨B, hB⟩ hAB ↦ h.2 hB hAB, fun h ↦ ⟨hA, fun B hB hAB ↦ h (b := ⟨B, hB⟩) hAB⟩⟩

/-- If `(ℱ, ⊆)` satisfies the descending chain condition and `ℱ` is nonempty, then `ℱ` has an
inclusion-minimal member. -/
theorem exists_minimal_mem_of_wellFoundedLT {ℱ : Set (Set α)} [WellFoundedLT ℱ]
    (hne : ℱ.Nonempty) : ∃ M, Minimal (· ∈ ℱ) M := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨⟨M, hM⟩, hmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun _ : ℱ ↦ True) ⟨⟨A, hA⟩, trivial⟩
  exact ⟨M, (minimal_mem_iff_isMin_subtype hM).mpr (minimal_true.mp hmin)⟩

/-- If `(ℱ, ⊆)` satisfies the descending chain condition and `A ∈ ℱ`, then `A` contains an
inclusion-minimal member of `ℱ`. -/
theorem exists_minimal_subset_of_wellFoundedLT {ℱ : Set (Set α)} [WellFoundedLT ℱ]
    {A : Set α} (hA : A ∈ ℱ) : ∃ M, Minimal (· ∈ ℱ) M ∧ M ⊆ A := by
  obtain ⟨⟨M, hM⟩, hMA, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun _ : ℱ ↦ True) (⟨A, hA⟩ : ℱ) trivial
  exact ⟨M, (minimal_mem_iff_isMin_subtype hM).mpr (minimal_true.mp hmin), hMA⟩

/-- If `(ℱ, ⊆)` satisfies the ascending chain condition and `ℱ` is nonempty, then `ℱ` has an
inclusion-maximal member. -/
theorem exists_maximal_mem_of_wellFoundedGT {ℱ : Set (Set α)} [WellFoundedGT ℱ]
    (hne : ℱ.Nonempty) : ∃ M, Maximal (· ∈ ℱ) M := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨⟨M, hM⟩, hmax⟩ :=
    exists_maximal_of_wellFoundedGT (fun _ : ℱ ↦ True) ⟨⟨A, hA⟩, trivial⟩
  exact ⟨M, (maximal_mem_iff_isMax_subtype hM).mpr (maximal_true.mp hmax)⟩

/-- If `(ℱ, ⊆)` satisfies the ascending chain condition and `A ∈ ℱ`, then `A` is contained in an
inclusion-maximal member of `ℱ`. -/
theorem exists_maximal_superset_of_wellFoundedGT {ℱ : Set (Set α)} [WellFoundedGT ℱ]
    {A : Set α} (hA : A ∈ ℱ) : ∃ M, Maximal (· ∈ ℱ) M ∧ A ⊆ M := by
  obtain ⟨⟨M, hM⟩, hAM, hmax⟩ :=
    exists_maximal_ge_of_wellFoundedGT (fun _ : ℱ ↦ True) (⟨A, hA⟩ : ℱ) trivial
  exact ⟨M, (maximal_mem_iff_isMax_subtype hM).mpr (maximal_true.mp hmax), hAM⟩

end SetFamilies

end Papers.arxiv_2412_18740

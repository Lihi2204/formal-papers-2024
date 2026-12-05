module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Spectrality and monoids", arXiv:2407.04644v2 (published in Palest. J. Math.,
14(1), (2025), pp. 423-426), https://arxiv.org/abs/2407.04644v2. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.IdealLattice
public import Mathlib.Topology.Order.LowerUpperTopology

/-!
# Ideal Spaces of Monoids and the Coarse Lower Topology

This module defines the ideal spaces and coarse lower topologies used in the formalization of
Amartya Goswami, *Spectrality and monoids* (`arXiv:2407.04644v2`):

1. `Papers.arxiv_2407_04644.ProperIdeal`: proper left semigroup ideals of `M` (`toIdeal ≠ ⊤`,
   allowing the empty ideal `⊥`), equipped with `SetLike`, `PartialOrder`, `SemilatticeInf`,
   `OrderBot` (when `M` is nonempty), `SemilatticeSup` (for `[Monoid M]`), `OrderTop` (for
   `[CommMonoid M]`), the closed subbasis `ProperIdeal.closedSubbasisSet`, and the coarse lower
   topology `ProperIdeal.coarseLowerTopology`, identified with `Topology.lower` and the subspace
   topology from `Topology.WithLower (SemigroupIdeal M)`.
2. `Papers.arxiv_2407_04644.NonemptyIdeal`: nonempty left semigroup ideals of `M` (matching
   $\mathcal{I}_M$ in Section 2 of `arXiv:2407.04644v2`), equipped with `SetLike`, `PartialOrder`,
   `SemilatticeSup`, `SemilatticeInf` (for `[CommSemigroup M]`), `OrderTop` (when `M` is nonempty),
   `Topology.lower`, and the algebraic complete lattice `NonemptyIdeal.completeLatticeOfLeast`
   whenever `M` admits a least nonempty ideal (instantiated automatically for `[MonoidWithZero M]`).
3. `Papers.arxiv_2407_04644.NonemptyProperIdeal`: nonempty proper left semigroup ideals of `M`
   (matching $\mathcal{I}^+_M$ in Section 2 of `arXiv:2407.04644v2`), equipped with `SetLike`,
   `PartialOrder`, embeddings into `NonemptyIdeal M` and `ProperIdeal M`, `SemilatticeInf` (for
   `[CommSemigroup M]`), `SemilatticeSup` (for `[Monoid M]`), the closed subbasis
   `NonemptyProperIdeal.closedSubbasisSet`, and the coarse lower topology
   `NonemptyProperIdeal.coarseLowerTopology`, identified with `Topology.lower` and with the
   subspace topologies induced from `NonemptyIdeal M` and `ProperIdeal M`.

## Main declarations

- `Papers.arxiv_2407_04644.ProperIdeal`, `Papers.arxiv_2407_04644.ProperIdeal.toIdeal_injective`,
  `Papers.arxiv_2407_04644.ProperIdeal.closedSubbasisSet`,
  `Papers.arxiv_2407_04644.ProperIdeal.coarseLowerTopology`,
  `Papers.arxiv_2407_04644.ProperIdeal.coarseLowerTopology_eq_lower`,
  `Papers.arxiv_2407_04644.ProperIdeal.coarseLowerTopology_eq_induced`.
- `Papers.arxiv_2407_04644.NonemptyIdeal`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.toIdeal_injective`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.completeLatticeOfLeast`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.isCompactElement_principal_sup_of_least`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.isCompactlyGenerated_of_least`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.isCompactElement_top_of_least`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.instCompleteLatticeOfMonoidWithZero`,
  `Papers.arxiv_2407_04644.NonemptyIdeal.instIsCompactlyGeneratedOfMonoidWithZero`.
- `Papers.arxiv_2407_04644.NonemptyProperIdeal`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.toNonemptyIdeal`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.toProperIdeal`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.closedSubbasisSet`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.coarseLowerTopology`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.coarseLowerTopology_eq_lower`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.coarseLowerTopology_eq_induced`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.coarseLowerTopology_eq_induced_properIdeal`.

## Source correspondence

- `main.tex`:
  - Section 2 (Preliminaries): `Papers.arxiv_2407_04644.ProperIdeal`,
    `Papers.arxiv_2407_04644.NonemptyIdeal`, `Papers.arxiv_2407_04644.NonemptyProperIdeal`,
    `Papers.arxiv_2407_04644.ProperIdeal.closedSubbasisSet`,
    `Papers.arxiv_2407_04644.ProperIdeal.coarseLowerTopology`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.closedSubbasisSet`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.coarseLowerTopology`,
    `Papers.arxiv_2407_04644.NonemptyIdeal.completeLatticeOfLeast`,
    `Papers.arxiv_2407_04644.NonemptyIdeal.isCompactlyGenerated_of_least`.
  - See `README.md` (`## Formalization Notes`) for the comparison between the empty-ideal and
    nonempty-ideal conventions.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2407_04644

/-! ### 1. Proper Semigroup Ideals (`ProperIdeal`) -/

/-- Proper left semigroup ideals of `M` (allowing the empty ideal `⊥`). -/
@[ext]
structure ProperIdeal (M : Type*) [Mul M] where
  /-- The underlying left semigroup ideal. -/
  toIdeal : SemigroupIdeal M
  /-- The ideal is proper (`toIdeal ≠ ⊤`). -/
  ne_top : toIdeal ≠ ⊤

namespace ProperIdeal

section Mul

variable {M : Type*} [Mul M]

/-- Set-like membership instance on `ProperIdeal M` via the underlying `SemigroupIdeal M`. -/
instance instSetLike : SetLike (ProperIdeal M) M where
  coe I := (I.toIdeal : Set M)
  coe_injective := by
    intro I J h
    ext1
    exact SetLike.coe_injective h

/-- Inclusion partial order on `ProperIdeal M`. -/
instance instPartialOrder : PartialOrder (ProperIdeal M) :=
  .ofSetLike (ProperIdeal M)

/-- The coercion `ProperIdeal.toIdeal` is injective. -/
theorem toIdeal_injective : Function.Injective (toIdeal : ProperIdeal M → SemigroupIdeal M) :=
  fun _ _ h ↦ ProperIdeal.ext h

@[simp]
theorem le_iff {I J : ProperIdeal M} : I ≤ J ↔ I.toIdeal ≤ J.toIdeal :=
  Iff.rfl

@[simp]
theorem lt_iff {I J : ProperIdeal M} : I < J ↔ I.toIdeal < J.toIdeal :=
  Iff.rfl

/-- Intersection semilattice structure on `ProperIdeal M`. -/
instance instSemilatticeInf : SemilatticeInf (ProperIdeal M) where
  toPartialOrder := instPartialOrder
  inf I J := ⟨I.toIdeal ⊓ J.toIdeal, fun h ↦ I.ne_top (top_unique (h ▸ inf_le_left))⟩
  inf_le_left I J := (inf_le_left : I.toIdeal ⊓ J.toIdeal ≤ I.toIdeal)
  inf_le_right I J := (inf_le_right : I.toIdeal ⊓ J.toIdeal ≤ J.toIdeal)
  le_inf I J K (h1 : I.toIdeal ≤ J.toIdeal) (h2 : I.toIdeal ≤ K.toIdeal) :=
    (_root_.le_inf h1 h2 : I.toIdeal ≤ J.toIdeal ⊓ K.toIdeal)

@[simp]
theorem toIdeal_inf (I J : ProperIdeal M) : (I ⊓ J).toIdeal = I.toIdeal ⊓ J.toIdeal :=
  rfl

/-- For any nonempty magma `M`, the empty ideal `⊥` is the least element of `ProperIdeal M`. -/
instance instOrderBot [Nonempty M] : OrderBot (ProperIdeal M) where
  bot :=
    ⟨⊥, fun h ↦ by
      obtain ⟨x⟩ := ‹Nonempty M›
      have hx : x ∈ (⊥ : SemigroupIdeal M) := h ▸ Set.mem_univ x
      exact hx⟩
  bot_le I := (bot_le : (⊥ : SemigroupIdeal M) ≤ I.toIdeal)

@[simp]
theorem toIdeal_bot [Nonempty M] : (⊥ : ProperIdeal M).toIdeal = ⊥ :=
  rfl

/-- For a left ideal `J : SemigroupIdeal M`, the subbasic closed set
`{I : ProperIdeal M | J ≤ I.toIdeal}` in the coarse lower topology. -/
def closedSubbasisSet (J : SemigroupIdeal M) : Set (ProperIdeal M) :=
  {I | J ≤ I.toIdeal}

/-- Unfolding equation for `ProperIdeal.closedSubbasisSet`. -/
theorem closedSubbasisSet_def (J : SemigroupIdeal M) :
    closedSubbasisSet J = {I : ProperIdeal M | J ≤ I.toIdeal} :=
  rfl

@[simp, grind =]
theorem mem_closedSubbasisSet_iff {J : SemigroupIdeal M} {I : ProperIdeal M} :
    I ∈ closedSubbasisSet J ↔ J ≤ I.toIdeal :=
  Iff.rfl

@[simp]
theorem closedSubbasisSet_top : closedSubbasisSet (⊤ : SemigroupIdeal M) = ∅ := by
  ext I
  simp only [mem_closedSubbasisSet_iff, top_le_iff, mem_empty_iff_false, iff_false]
  exact I.ne_top

/-- On a proper ideal `I`, `closedSubbasisSet I.toIdeal` equals `Set.Ici I`. -/
theorem closedSubbasisSet_eq_Ici (I : ProperIdeal M) :
    closedSubbasisSet I.toIdeal = Ici I :=
  rfl

end Mul

section Topology

/-- The coarse lower topology on `ProperIdeal M`, generated by the complements of the subbasic
closed sets `closedSubbasisSet J` for `J : SemigroupIdeal M`. -/
@[instance_reducible]
def coarseLowerTopology (M : Type*) [Mul M] : TopologicalSpace (ProperIdeal M) :=
  generateFrom {s : Set (ProperIdeal M) | ∃ J : SemigroupIdeal M, (closedSubbasisSet J)ᶜ = s}

/-- Unfolding equation for `ProperIdeal.coarseLowerTopology`. -/
theorem coarseLowerTopology_def (M : Type*) [Mul M] :
    coarseLowerTopology M =
      generateFrom {s : Set (ProperIdeal M) |
        ∃ J : SemigroupIdeal M, (closedSubbasisSet J)ᶜ = s} :=
  rfl

/-- `ProperIdeal M` is endowed with the coarse lower topology. -/
instance instTopologicalSpace {M : Type*} [Mul M] : TopologicalSpace (ProperIdeal M) :=
  coarseLowerTopology M

/-- The coarse lower topology on `ProperIdeal M` coincides with the order-theoretic lower
topology `Topology.lower (ProperIdeal M)`. -/
theorem coarseLowerTopology_eq_lower (M : Type*) [Mul M] :
    coarseLowerTopology M = lower (ProperIdeal M) := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro _ ⟨a, rfl⟩
    exact GenerateOpen.basic _ ⟨a.toIdeal, by rw [closedSubbasisSet_eq_Ici]⟩
  · refine le_generateFrom ?_
    rintro _ ⟨J, rfl⟩
    by_cases hJ : J = ⊤
    · subst hJ
      rw [closedSubbasisSet_top, compl_empty]
      exact @isOpen_univ _ (lower (ProperIdeal M))
    · exact GenerateOpen.basic _ ⟨⟨J, hJ⟩, by ext I; simp⟩

/-- `ProperIdeal M` satisfies `Topology.IsLower` with respect to its coarse lower topology. -/
instance instIsLower {M : Type*} [Mul M] : IsLower (ProperIdeal M) :=
  ⟨coarseLowerTopology_eq_lower M⟩

/-- The coarse lower topology on `ProperIdeal M` coincides with the subspace topology induced from
`Topology.WithLower (SemigroupIdeal M)`. -/
theorem coarseLowerTopology_eq_induced (M : Type*) [Mul M] :
    coarseLowerTopology M =
      induced (fun I : ProperIdeal M ↦ WithLower.toLower I.toIdeal) inferInstance := by
  have hlower : (inferInstance : TopologicalSpace (WithLower (SemigroupIdeal M))) =
      generateFrom {s : Set (WithLower (SemigroupIdeal M)) |
        ∃ J : WithLower (SemigroupIdeal M), (Ici J)ᶜ = s} :=
    rfl
  rw [hlower, induced_generateFrom_eq, coarseLowerTopology_def]
  congr 1
  ext s
  constructor
  · rintro ⟨J, rfl⟩
    refine ⟨(Ici (WithLower.toLower J))ᶜ, ⟨WithLower.toLower J, rfl⟩, ?_⟩
    ext I
    simp only [mem_preimage, mem_compl_iff, mem_Ici, WithLower.toLower_le_toLower,
      mem_closedSubbasisSet_iff]
  · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
    refine ⟨WithLower.ofLower J, ?_⟩
    ext I
    simp only [mem_compl_iff, mem_closedSubbasisSet_iff, mem_preimage, mem_Ici]
    rfl

end Topology

section Monoid

variable {M : Type*} [Monoid M]

/-- In any monoid `M`, the union of two proper left ideals is proper, giving a join-semilattice
structure on `ProperIdeal M`. -/
instance instSemilatticeSup : SemilatticeSup (ProperIdeal M) where
  toPartialOrder := instPartialOrder
  sup I J :=
    ⟨I.toIdeal ⊔ J.toIdeal, fun h ↦ by
      have h1 : (1 : M) ∈ I.toIdeal ⊔ J.toIdeal := (SemigroupIdeal.eq_top_iff_one_mem _).mp h
      rcases SemigroupIdeal.mem_sSup.mp (by simpa only [← sSup_pair] using h1) with
        ⟨K, rfl | rfl, hK⟩
      · exact (SemigroupIdeal.ne_top_iff_one_notMem I.toIdeal).mp I.ne_top hK
      · exact (SemigroupIdeal.ne_top_iff_one_notMem J.toIdeal).mp J.ne_top hK⟩
  le_sup_left I J := (le_sup_left : I.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  le_sup_right I J := (le_sup_right : J.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  sup_le I J K (h1 : I.toIdeal ≤ K.toIdeal) (h2 : J.toIdeal ≤ K.toIdeal) :=
    (_root_.sup_le h1 h2 : I.toIdeal ⊔ J.toIdeal ≤ K.toIdeal)

@[simp]
theorem toIdeal_sup (I J : ProperIdeal M) : (I ⊔ J).toIdeal = I.toIdeal ⊔ J.toIdeal :=
  rfl

end Monoid

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid `M`, `SemigroupIdeal.nonunitsIdeal M` is the greatest element of
`ProperIdeal M`. -/
instance instOrderTop : OrderTop (ProperIdeal M) where
  top := ⟨SemigroupIdeal.nonunitsIdeal M, SemigroupIdeal.nonunitsIdeal_ne_top⟩
  le_top I := SemigroupIdeal.le_nonunitsIdeal_iff_ne_top.mpr I.ne_top

@[simp]
theorem toIdeal_top : (⊤ : ProperIdeal M).toIdeal = SemigroupIdeal.nonunitsIdeal M :=
  rfl

end CommMonoid

end ProperIdeal

/-! ### 2. Nonempty Semigroup Ideals (`NonemptyIdeal`) -/

/-- Nonempty left semigroup ideals of `M`. -/
@[ext]
structure NonemptyIdeal (M : Type*) [Mul M] where
  /-- The underlying left semigroup ideal. -/
  toIdeal : SemigroupIdeal M
  /-- The ideal is nonempty. -/
  nonempty : (toIdeal : Set M).Nonempty

namespace NonemptyIdeal

section Mul

variable {M : Type*} [Mul M]

/-- Set-like membership instance on `NonemptyIdeal M` via the underlying `SemigroupIdeal M`. -/
instance instSetLike : SetLike (NonemptyIdeal M) M where
  coe I := (I.toIdeal : Set M)
  coe_injective := by
    intro I J h
    ext1
    exact SetLike.coe_injective h

/-- Inclusion partial order on `NonemptyIdeal M`. -/
instance instPartialOrder : PartialOrder (NonemptyIdeal M) :=
  .ofSetLike (NonemptyIdeal M)

/-- The coercion `NonemptyIdeal.toIdeal` is injective. -/
theorem toIdeal_injective : Function.Injective (toIdeal : NonemptyIdeal M → SemigroupIdeal M) :=
  fun _ _ h ↦ NonemptyIdeal.ext h

@[simp]
theorem le_iff {I J : NonemptyIdeal M} : I ≤ J ↔ I.toIdeal ≤ J.toIdeal :=
  Iff.rfl

@[simp]
theorem lt_iff {I J : NonemptyIdeal M} : I < J ↔ I.toIdeal < J.toIdeal :=
  Iff.rfl

/-- Union join-semilattice structure on `NonemptyIdeal M`. -/
instance instSemilatticeSup : SemilatticeSup (NonemptyIdeal M) where
  toPartialOrder := instPartialOrder
  sup I J := ⟨I.toIdeal ⊔ J.toIdeal, I.nonempty.mono subset_union_left⟩
  le_sup_left I J := (le_sup_left : I.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  le_sup_right I J := (le_sup_right : J.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  sup_le I J K (h1 : I.toIdeal ≤ K.toIdeal) (h2 : J.toIdeal ≤ K.toIdeal) :=
    (_root_.sup_le h1 h2 : I.toIdeal ⊔ J.toIdeal ≤ K.toIdeal)

@[simp]
theorem toIdeal_sup (I J : NonemptyIdeal M) : (I ⊔ J).toIdeal = I.toIdeal ⊔ J.toIdeal :=
  rfl

/-- Intersection meet-semilattice structure on `NonemptyIdeal N` for a commutative semigroup `N`. -/
instance instSemilatticeInf {N : Type*} [CommSemigroup N] : SemilatticeInf (NonemptyIdeal N) where
  toPartialOrder := instPartialOrder
  inf I J := ⟨I.toIdeal ⊓ J.toIdeal, SemigroupIdeal.nonempty_inf I.nonempty J.nonempty⟩
  inf_le_left I J := (inf_le_left : I.toIdeal ⊓ J.toIdeal ≤ I.toIdeal)
  inf_le_right I J := (inf_le_right : I.toIdeal ⊓ J.toIdeal ≤ J.toIdeal)
  le_inf I J K (h1 : I.toIdeal ≤ J.toIdeal) (h2 : I.toIdeal ≤ K.toIdeal) :=
    (_root_.le_inf h1 h2 : I.toIdeal ≤ J.toIdeal ⊓ K.toIdeal)

@[simp]
theorem toIdeal_inf {N : Type*} [CommSemigroup N] (I J : NonemptyIdeal N) :
    (I ⊓ J).toIdeal = I.toIdeal ⊓ J.toIdeal :=
  rfl

/-- For any nonempty magma `M`, the full ideal `⊤` is the greatest element of `NonemptyIdeal M`. -/
instance instOrderTop [Nonempty M] : OrderTop (NonemptyIdeal M) where
  top := ⟨⊤, Set.univ_nonempty⟩
  le_top I := (le_top : I.toIdeal ≤ ⊤)

@[simp]
theorem toIdeal_top [Nonempty M] : (⊤ : NonemptyIdeal M).toIdeal = ⊤ :=
  rfl

/-- `NonemptyIdeal M` is equipped with the lower topology `Topology.lower`. -/
instance instTopologicalSpace : TopologicalSpace (NonemptyIdeal M) :=
  lower (NonemptyIdeal M)

/-- `NonemptyIdeal M` satisfies `Topology.IsLower`. -/
instance instIsLower : IsLower (NonemptyIdeal M) :=
  ⟨rfl⟩

end Mul

section LeastNonempty

/-- Complete lattice structure on `NonemptyIdeal M` whenever `M` possesses a least nonempty left
ideal `K` (the semigroup kernel). -/
@[instance_reducible]
def completeLatticeOfLeast {M : Type*} [Monoid M] (K : SemigroupIdeal M)
    (hKne : (K : Set M).Nonempty) (hKmin : ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I) :
    CompleteLattice (NonemptyIdeal M) where
  toPartialOrder := instPartialOrder
  sup I J := ⟨I.toIdeal ⊔ J.toIdeal, I.nonempty.mono subset_union_left⟩
  le_sup_left I J := (le_sup_left : I.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  le_sup_right I J := (le_sup_right : J.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  sup_le I J K' (h1 : I.toIdeal ≤ K'.toIdeal) (h2 : J.toIdeal ≤ K'.toIdeal) :=
    (_root_.sup_le h1 h2 : I.toIdeal ⊔ J.toIdeal ≤ K'.toIdeal)
  inf I J := ⟨I.toIdeal ⊓ J.toIdeal, hKne.mono (le_inf (hKmin _ I.nonempty) (hKmin _ J.nonempty))⟩
  inf_le_left I J := (inf_le_left : I.toIdeal ⊓ J.toIdeal ≤ I.toIdeal)
  inf_le_right I J := (inf_le_right : I.toIdeal ⊓ J.toIdeal ≤ J.toIdeal)
  le_inf I J K' (h1 : I.toIdeal ≤ J.toIdeal) (h2 : I.toIdeal ≤ K'.toIdeal) :=
    (_root_.le_inf h1 h2 : I.toIdeal ≤ J.toIdeal ⊓ K'.toIdeal)
  top := ⟨⊤, ⟨1, Set.mem_univ 1⟩⟩
  le_top I := (le_top : I.toIdeal ≤ ⊤)
  bot := ⟨K, hKne⟩
  bot_le I := hKmin _ I.nonempty
  sSup S := ⟨sSup (toIdeal '' S) ⊔ K, hKne.mono subset_union_right⟩
  sInf S :=
    ⟨sInf (toIdeal '' S),
      hKne.mono ((le_sInf fun _ ⟨(I : NonemptyIdeal M), _, hI⟩ ↦
        hI ▸ hKmin _ I.nonempty : K ≤ sInf (toIdeal '' S)))⟩
  isLUB_sSup _ :=
    ⟨fun I hI ↦ le_iff.mpr (le_sup_of_le_left (le_sSup ⟨I, hI, rfl⟩)),
      fun I hI ↦ le_iff.mpr (_root_.sup_le
        (sSup_le fun _ ⟨_, hJ, hJe⟩ ↦ hJe ▸ le_iff.mp (hI hJ)) (hKmin _ I.nonempty))⟩
  isGLB_sInf _ :=
    ⟨fun I hI ↦ le_iff.mpr (sInf_le ⟨I, hI, rfl⟩),
      fun _ hI ↦ le_iff.mpr (le_sInf fun _ ⟨_, hJ, hJe⟩ ↦ hJe ▸ le_iff.mp (hI hJ))⟩

/-- In `NonemptyIdeal.completeLatticeOfLeast`, every join `SemigroupIdeal.closure {a} ⊔ K` with a
principal ideal is a compact element. -/
theorem isCompactElement_principal_sup_of_least {M : Type*} [Monoid M] (K : SemigroupIdeal M)
    (hKne : (K : Set M).Nonempty) (hKmin : ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I)
    (a : M) :
    IsCompactElement
      (⟨SemigroupIdeal.closure ({a} : Set M) ⊔ K, hKne.mono subset_union_right⟩ :
        NonemptyIdeal M) := by
  intro S u hSne _ hlub hle
  obtain ⟨I₀, hI₀⟩ := hSne
  let v : NonemptyIdeal M :=
    ⟨sSup (toIdeal '' S), hKne.mono ((hKmin _ I₀.nonempty).trans (le_sSup ⟨I₀, hI₀, rfl⟩))⟩
  have hv_ub : v ∈ upperBounds S := fun I hI ↦ le_iff.mpr (le_sSup ⟨I, hI, rfl⟩)
  have huv : u ≤ v := hlub.2 hv_ub
  have hca : SemigroupIdeal.closure ({a} : Set M) ≤ sSup (toIdeal '' S) :=
    le_sup_left.trans ((le_iff.mp hle).trans (le_iff.mp huv))
  obtain ⟨_, ⟨I, hI, rfl⟩, haI⟩ := SemigroupIdeal.closure_singleton_le_sSup_iff.mp hca
  exact ⟨I, hI, le_iff.mpr (_root_.sup_le haI (hKmin _ I.nonempty))⟩

/-- Whenever a monoid `M` has a least nonempty left ideal `K`, `NonemptyIdeal M` is compactly
generated (algebraic). -/
theorem isCompactlyGenerated_of_least {M : Type*} [Monoid M] (K : SemigroupIdeal M)
    (hKne : (K : Set M).Nonempty) (hKmin : ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I) :
    IsCompactlyGenerated (NonemptyIdeal M) := by
  refine ⟨fun I ↦ ?_⟩
  let p : M → NonemptyIdeal M :=
    fun a ↦ ⟨SemigroupIdeal.closure ({a} : Set M) ⊔ K, hKne.mono subset_union_right⟩
  refine ⟨p '' (I : Set M), ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact isCompactElement_principal_sup_of_least K hKne hKmin a
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact le_iff.mpr
        (_root_.sup_le (SemigroupIdeal.closure_singleton_le_iff.mpr ha) (hKmin _ I.nonempty))
    · intro b hb x hx
      have hx_mem : x ∈ (p x).toIdeal :=
        subset_union_left (SemigroupIdeal.mem_closure_of_mem (mem_singleton x))
      exact le_iff.mp (hb ⟨x, hx, rfl⟩) hx_mem

/-- Whenever a monoid `M` has a least nonempty left ideal `K`, the top element `⊤ : NonemptyIdeal M`
is compact. -/
theorem isCompactElement_top_of_least {M : Type*} [Monoid M] (K : SemigroupIdeal M)
    (hKne : (K : Set M).Nonempty) (hKmin : ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I) :
    IsCompactElement (⊤ : NonemptyIdeal M) := by
  have htop :
      (⊤ : NonemptyIdeal M) =
        ⟨SemigroupIdeal.closure ({(1 : M)} : Set M) ⊔ K, hKne.mono subset_union_right⟩ := by
    ext1
    simp only [toIdeal_top, SemigroupIdeal.closure_singleton_one, top_sup_eq]
  rw [htop]
  exact isCompactElement_principal_sup_of_least K hKne hKmin 1

end LeastNonempty

section MonoidWithZero

variable {M : Type*} [MonoidWithZero M]

/-- For a monoid with zero `M`, `NonemptyIdeal M` is a complete lattice with bottom element
`SemigroupIdeal.closure {0}`. -/
instance instCompleteLatticeOfMonoidWithZero : CompleteLattice (NonemptyIdeal M) :=
  completeLatticeOfLeast (SemigroupIdeal.closure ({(0 : M)} : Set M))
    ⟨0, SemigroupIdeal.mem_closure_of_mem (mem_singleton 0)⟩
    fun _ hI ↦ SemigroupIdeal.closure_singleton_zero_le_of_nonempty hI

/-- For a monoid with zero `M`, the complete lattice `NonemptyIdeal M` is compactly generated
(algebraic). -/
instance instIsCompactlyGeneratedOfMonoidWithZero : IsCompactlyGenerated (NonemptyIdeal M) :=
  isCompactlyGenerated_of_least (SemigroupIdeal.closure ({(0 : M)} : Set M))
    ⟨0, SemigroupIdeal.mem_closure_of_mem (mem_singleton 0)⟩
    fun _ hI ↦ SemigroupIdeal.closure_singleton_zero_le_of_nonempty hI

/-- In a monoid with zero, the top element `⊤ : NonemptyIdeal M` is compact. -/
theorem isCompactElement_top_of_monoidWithZero : IsCompactElement (⊤ : NonemptyIdeal M) :=
  isCompactElement_top_of_least (SemigroupIdeal.closure ({(0 : M)} : Set M))
    ⟨0, SemigroupIdeal.mem_closure_of_mem (mem_singleton 0)⟩
    fun _ hI ↦ SemigroupIdeal.closure_singleton_zero_le_of_nonempty hI

end MonoidWithZero

end NonemptyIdeal

/-! ### 3. Nonempty Proper Semigroup Ideals (`NonemptyProperIdeal`) -/

/-- Nonempty proper left semigroup ideals of `M`. -/
@[ext]
structure NonemptyProperIdeal (M : Type*) [Mul M] where
  /-- The underlying left semigroup ideal. -/
  toIdeal : SemigroupIdeal M
  /-- The ideal is nonempty. -/
  nonempty : (toIdeal : Set M).Nonempty
  /-- The ideal is proper (`toIdeal ≠ ⊤`). -/
  ne_top : toIdeal ≠ ⊤

namespace NonemptyProperIdeal

section Mul

variable {M : Type*} [Mul M]

/-- Set-like membership instance on `NonemptyProperIdeal M` via the underlying
`SemigroupIdeal M`. -/
instance instSetLike : SetLike (NonemptyProperIdeal M) M where
  coe I := (I.toIdeal : Set M)
  coe_injective := by
    intro I J h
    ext1
    exact SetLike.coe_injective h

/-- Inclusion partial order on `NonemptyProperIdeal M`. -/
instance instPartialOrder : PartialOrder (NonemptyProperIdeal M) :=
  .ofSetLike (NonemptyProperIdeal M)

/-- The coercion `NonemptyProperIdeal.toIdeal` is injective. -/
theorem toIdeal_injective :
    Function.Injective (toIdeal : NonemptyProperIdeal M → SemigroupIdeal M) :=
  fun _ _ h ↦ NonemptyProperIdeal.ext h

@[simp]
theorem le_iff {I J : NonemptyProperIdeal M} : I ≤ J ↔ I.toIdeal ≤ J.toIdeal :=
  Iff.rfl

@[simp]
theorem lt_iff {I J : NonemptyProperIdeal M} : I < J ↔ I.toIdeal < J.toIdeal :=
  Iff.rfl

/-- Forget properness to obtain a `NonemptyIdeal M`. -/
def toNonemptyIdeal (I : NonemptyProperIdeal M) : NonemptyIdeal M :=
  ⟨I.toIdeal, I.nonempty⟩

@[simp]
theorem toIdeal_toNonemptyIdeal (I : NonemptyProperIdeal M) :
    I.toNonemptyIdeal.toIdeal = I.toIdeal :=
  rfl

/-- The embedding `NonemptyProperIdeal.toNonemptyIdeal` is injective. -/
theorem toNonemptyIdeal_injective :
    Function.Injective (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) :=
  fun _ _ h ↦ NonemptyProperIdeal.ext (congrArg NonemptyIdeal.toIdeal h)

/-- `NonemptyProperIdeal.toNonemptyIdeal` reflects and preserves the partial order. -/
theorem toNonemptyIdeal_le_iff {I J : NonemptyProperIdeal M} :
    I.toNonemptyIdeal ≤ J.toNonemptyIdeal ↔ I ≤ J :=
  Iff.rfl

/-- Forget nonemptiness to obtain a `ProperIdeal M`. -/
def toProperIdeal (I : NonemptyProperIdeal M) : ProperIdeal M :=
  ⟨I.toIdeal, I.ne_top⟩

@[simp]
theorem toIdeal_toProperIdeal (I : NonemptyProperIdeal M) :
    I.toProperIdeal.toIdeal = I.toIdeal :=
  rfl

/-- The embedding `NonemptyProperIdeal.toProperIdeal` is injective. -/
theorem toProperIdeal_injective :
    Function.Injective (toProperIdeal : NonemptyProperIdeal M → ProperIdeal M) :=
  fun _ _ h ↦ NonemptyProperIdeal.ext (congrArg ProperIdeal.toIdeal h)

/-- `NonemptyProperIdeal.toProperIdeal` reflects and preserves the partial order. -/
theorem toProperIdeal_le_iff {I J : NonemptyProperIdeal M} :
    I.toProperIdeal ≤ J.toProperIdeal ↔ I ≤ J :=
  Iff.rfl

/-- Intersection meet-semilattice structure on `NonemptyProperIdeal N` for a commutative semigroup
`N`. -/
instance instSemilatticeInf {N : Type*} [CommSemigroup N] :
    SemilatticeInf (NonemptyProperIdeal N) where
  toPartialOrder := instPartialOrder
  inf I J :=
    ⟨I.toIdeal ⊓ J.toIdeal, SemigroupIdeal.nonempty_inf I.nonempty J.nonempty,
      fun h ↦ I.ne_top (top_unique (h ▸ inf_le_left))⟩
  inf_le_left I J := (inf_le_left : I.toIdeal ⊓ J.toIdeal ≤ I.toIdeal)
  inf_le_right I J := (inf_le_right : I.toIdeal ⊓ J.toIdeal ≤ J.toIdeal)
  le_inf I J K (h1 : I.toIdeal ≤ J.toIdeal) (h2 : I.toIdeal ≤ K.toIdeal) :=
    (_root_.le_inf h1 h2 : I.toIdeal ≤ J.toIdeal ⊓ K.toIdeal)

@[simp]
theorem toIdeal_inf {N : Type*} [CommSemigroup N] (I J : NonemptyProperIdeal N) :
    (I ⊓ J).toIdeal = I.toIdeal ⊓ J.toIdeal :=
  rfl

/-- For a nonempty left ideal `J : NonemptyIdeal M`, the subbasic closed set
`{I : NonemptyProperIdeal M | J.toIdeal ≤ I.toIdeal}` in the coarse lower topology. -/
def closedSubbasisSet (J : NonemptyIdeal M) : Set (NonemptyProperIdeal M) :=
  {I | J.toIdeal ≤ I.toIdeal}

/-- Unfolding equation for `NonemptyProperIdeal.closedSubbasisSet`. -/
theorem closedSubbasisSet_def (J : NonemptyIdeal M) :
    closedSubbasisSet J = {I : NonemptyProperIdeal M | J.toIdeal ≤ I.toIdeal} :=
  rfl

@[simp, grind =]
theorem mem_closedSubbasisSet_iff {J : NonemptyIdeal M} {I : NonemptyProperIdeal M} :
    I ∈ closedSubbasisSet J ↔ J.toIdeal ≤ I.toIdeal :=
  Iff.rfl

@[simp]
theorem closedSubbasisSet_top [Nonempty M] :
    closedSubbasisSet (⊤ : NonemptyIdeal M) = ∅ := by
  ext I
  simp only [mem_closedSubbasisSet_iff, NonemptyIdeal.toIdeal_top, top_le_iff,
    mem_empty_iff_false, iff_false]
  exact I.ne_top

/-- On a nonempty proper ideal `I`, `closedSubbasisSet I.toNonemptyIdeal` equals `Set.Ici I`. -/
theorem closedSubbasisSet_eq_Ici (I : NonemptyProperIdeal M) :
    closedSubbasisSet I.toNonemptyIdeal = Ici I :=
  rfl

end Mul

section Topology

/-- The coarse lower topology on `NonemptyProperIdeal M`, generated by the complements of the
subbasic closed sets `closedSubbasisSet J` for `J : NonemptyIdeal M`. -/
@[instance_reducible]
def coarseLowerTopology (M : Type*) [Mul M] : TopologicalSpace (NonemptyProperIdeal M) :=
  generateFrom {s : Set (NonemptyProperIdeal M) |
    ∃ J : NonemptyIdeal M, (closedSubbasisSet J)ᶜ = s}

/-- Unfolding equation for `NonemptyProperIdeal.coarseLowerTopology`. -/
theorem coarseLowerTopology_def (M : Type*) [Mul M] :
    coarseLowerTopology M =
      generateFrom {s : Set (NonemptyProperIdeal M) |
        ∃ J : NonemptyIdeal M, (closedSubbasisSet J)ᶜ = s} :=
  rfl

/-- `NonemptyProperIdeal M` is endowed with the coarse lower topology. -/
instance instTopologicalSpace {M : Type*} [Mul M] :
    TopologicalSpace (NonemptyProperIdeal M) :=
  coarseLowerTopology M

/-- The coarse lower topology on `NonemptyProperIdeal M` coincides with `Topology.lower`. -/
theorem coarseLowerTopology_eq_lower (M : Type*) [Mul M] :
    coarseLowerTopology M = lower (NonemptyProperIdeal M) := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro _ ⟨a, rfl⟩
    exact GenerateOpen.basic _ ⟨a.toNonemptyIdeal, by rw [closedSubbasisSet_eq_Ici]⟩
  · refine le_generateFrom ?_
    rintro _ ⟨J, rfl⟩
    by_cases hJ : J.toIdeal = ⊤
    · have hemp : closedSubbasisSet J = ∅ := by
        ext I
        simp only [mem_closedSubbasisSet_iff, hJ, top_le_iff, mem_empty_iff_false, iff_false]
        exact I.ne_top
      rw [hemp, compl_empty]
      exact @isOpen_univ _ (lower (NonemptyProperIdeal M))
    · exact GenerateOpen.basic _ ⟨⟨J.toIdeal, J.nonempty, hJ⟩, by ext I; simp⟩

/-- `NonemptyProperIdeal M` satisfies `Topology.IsLower` with respect to its coarse lower
topology. -/
instance instIsLower {M : Type*} [Mul M] : IsLower (NonemptyProperIdeal M) :=
  ⟨coarseLowerTopology_eq_lower M⟩

/-- The coarse lower topology on `NonemptyProperIdeal M` coincides with the subspace topology
induced from `NonemptyIdeal M`. -/
theorem coarseLowerTopology_eq_induced (M : Type*) [Mul M] :
    coarseLowerTopology M =
      induced (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) inferInstance := by
  have hlower : (inferInstance : TopologicalSpace (NonemptyIdeal M)) =
      generateFrom {s : Set (NonemptyIdeal M) | ∃ J : NonemptyIdeal M, (Ici J)ᶜ = s} :=
    rfl
  rw [hlower, induced_generateFrom_eq, coarseLowerTopology_def]
  congr 1
  ext s
  constructor
  · rintro ⟨J, rfl⟩
    refine ⟨(Ici J)ᶜ, ⟨J, rfl⟩, ?_⟩
    ext I
    simp only [mem_preimage, mem_compl_iff, mem_Ici, mem_closedSubbasisSet_iff]
    rfl
  · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
    refine ⟨J, ?_⟩
    ext I
    simp only [mem_compl_iff, mem_closedSubbasisSet_iff, mem_preimage, mem_Ici]
    rfl

/-- The coarse lower topology on `NonemptyProperIdeal M` coincides with the subspace topology
induced from `ProperIdeal M`. -/
theorem coarseLowerTopology_eq_induced_properIdeal (M : Type*) [Mul M] :
    coarseLowerTopology M =
      induced (toProperIdeal : NonemptyProperIdeal M → ProperIdeal M) inferInstance := by
  rw [coarseLowerTopology_eq_lower]
  have hP : (inferInstance : TopologicalSpace (ProperIdeal M)) =
      generateFrom {s : Set (ProperIdeal M) | ∃ J : ProperIdeal M, (Ici J)ᶜ = s} :=
    ProperIdeal.coarseLowerTopology_eq_lower M
  rw [hP, induced_generateFrom_eq]
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro _ ⟨_, ⟨J, rfl⟩, rfl⟩
    by_cases hJ : (J.toIdeal : Set M).Nonempty
    · let J' : NonemptyProperIdeal M := ⟨J.toIdeal, hJ, J.ne_top⟩
      have heq : (toProperIdeal ⁻¹' (Ici J)ᶜ : Set (NonemptyProperIdeal M)) = (Ici J')ᶜ := by
        ext I
        simp only [mem_preimage, mem_compl_iff, mem_Ici, ProperIdeal.le_iff, le_iff,
          toIdeal_toProperIdeal, J']
      rw [heq]
      exact GenerateOpen.basic _ ⟨J', rfl⟩
    · have hnotne : J.toIdeal = ⊥ := by
        ext x
        change x ∈ (J.toIdeal : Set M) ↔ x ∈ ((⊥ : SemigroupIdeal M) : Set M)
        simp only [SemigroupIdeal.coe_bot, mem_empty_iff_false, iff_false]
        exact fun hx ↦ hJ ⟨x, hx⟩
      have hemp : (toProperIdeal ⁻¹' (Ici J)ᶜ : Set (NonemptyProperIdeal M)) = ∅ := by
        ext I
        simp only [mem_preimage, mem_compl_iff, mem_Ici, ProperIdeal.le_iff,
          toIdeal_toProperIdeal, hnotne, bot_le, not_true_eq_false, mem_empty_iff_false]
      rw [hemp]
      exact @isOpen_empty _ (lower (NonemptyProperIdeal M))
  · refine le_generateFrom ?_
    rintro _ ⟨a, rfl⟩
    exact GenerateOpen.basic _ ⟨(Ici a.toProperIdeal)ᶜ, ⟨a.toProperIdeal, rfl⟩, by
      ext I
      simp only [mem_preimage, mem_compl_iff, mem_Ici, toProperIdeal_le_iff]⟩

end Topology

section Monoid

variable {M : Type*} [Monoid M]

/-- In any monoid `M`, the union of two nonempty proper left ideals is nonempty and proper, giving
a join-semilattice structure on `NonemptyProperIdeal M`. -/
instance instSemilatticeSup : SemilatticeSup (NonemptyProperIdeal M) where
  toPartialOrder := instPartialOrder
  sup I J :=
    ⟨I.toIdeal ⊔ J.toIdeal, I.nonempty.mono subset_union_left, fun h ↦ by
      have h1 : (1 : M) ∈ I.toIdeal ⊔ J.toIdeal := (SemigroupIdeal.eq_top_iff_one_mem _).mp h
      rcases SemigroupIdeal.mem_sSup.mp (by simpa only [← sSup_pair] using h1) with
        ⟨K, rfl | rfl, hK⟩
      · exact (SemigroupIdeal.ne_top_iff_one_notMem I.toIdeal).mp I.ne_top hK
      · exact (SemigroupIdeal.ne_top_iff_one_notMem J.toIdeal).mp J.ne_top hK⟩
  le_sup_left I J := (le_sup_left : I.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  le_sup_right I J := (le_sup_right : J.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  sup_le I J K (h1 : I.toIdeal ≤ K.toIdeal) (h2 : J.toIdeal ≤ K.toIdeal) :=
    (_root_.sup_le h1 h2 : I.toIdeal ⊔ J.toIdeal ≤ K.toIdeal)

@[simp]
theorem toIdeal_sup (I J : NonemptyProperIdeal M) :
    (I ⊔ J).toIdeal = I.toIdeal ⊔ J.toIdeal :=
  rfl

end Monoid

end NonemptyProperIdeal

end Papers.arxiv_2407_04644



module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, Martín Hötzel Escardó,
   Ayberk Tosun, "The Patch Topology in Univalent Foundations", arXiv:2402.03134,
   https://arxiv.org/abs/2402.03134, DOI: https://doi.org/10.1017/S0960129525000088. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Logic.Small.Basic
public import Mathlib.Order.Hom.CompleteLattice

import Mathlib.Tactic.TFAE

/-!
# Foundations, Spectral Locales, and Stone Locales via Small Bases

Formalization of Sections 2–4 of Igor Arrieta, Martín Hötzel Escardó, and Ayberk Tosun,
*The Patch Topology in Univalent Foundations*
(`patch-locale-full.tex`, `arXiv:2402.03134`). Covers size
foundations (subsingleton smallness, local smallness, propositional resizing, set replacement,
embedding families), local smallness equivalence, smallness of basis images, spectral maps,
intensional and extensional spectral bases and clopen bases, split support for spectral bases,
and the six-way characterizations of spectral and Stone locales.

## Main declarations

* `Papers.arxiv_2402_03134.subsingleton_small`,
  `Papers.arxiv_2402_03134.not_subsingleton_sigma_equiv`,
  `Papers.arxiv_2402_03134.not_forall_subsingleton_sigma_equiv`,
  `Papers.arxiv_2402_03134.IsLocallySmall`,
  `Papers.arxiv_2402_03134.PropResizing`, `Papers.arxiv_2402_03134.setReplacement`:
  smallness, untruncated copy-type refutation under UIP, local smallness, propositional
  resizing, and set replacement.
* `Papers.arxiv_2402_03134.EmbFam`, `Papers.arxiv_2402_03134.localSmallness_le_iff_eq`,
  `Papers.arxiv_2402_03134.small_basisRange`: embedding families, local smallness equivalence
  for frame order vs equality, and smallness of basis images.
* `Papers.arxiv_2402_03134.subsingleton_smallWayBelow`,
  `Papers.arxiv_2402_03134.subsingleton_isSmallSpectral`,
  `Papers.arxiv_2402_03134.IsSpectralMap`,
  `Papers.arxiv_2402_03134.IntensionalSpectralBasis`,
  `Papers.arxiv_2402_03134.ExtensionalSpectralBasis`: propositional nature of way-below and
  spectrality, spectral maps, and spectral bases.
* `Papers.arxiv_2402_03134.basisRangeEquivCompact`,
  `Papers.arxiv_2402_03134.isSmallSpectral_of_intensional`,
  `Papers.arxiv_2402_03134.extensionalSpectralBasisOfSpectral`,
  `Papers.arxiv_2402_03134.splitSupportSpectralBasis`,
  `Papers.arxiv_2402_03134.isSmallSpectral_tfae`,
  `Papers.arxiv_2402_03134.spectralBasisSpecifiedEquiv`: equivalence between spectrality,
  split-supported unspecified bases, the canonical compact-open basis, and specified bases.
* `Papers.arxiv_2402_03134.subsingleton_isSmallStone`,
  `Papers.arxiv_2402_03134.isSpectralMap_of_stone`,
  `Papers.arxiv_2402_03134.IntensionalClopenBasis`,
  `Papers.arxiv_2402_03134.ExtensionalClopenBasis`,
  `Papers.arxiv_2402_03134.isSmallStone_of_intensional`,
  `Papers.arxiv_2402_03134.isSmallStone_tfae`,
  `Papers.arxiv_2402_03134.stoneBasisSpecifiedEquiv`: Stone locale properties and six-way
  characterization via clopen bases.

## Source correspondence

* `patch-locale-full.tex`:
  * `lem:being-small-is-prop`: `subsingleton_small` (clause (1) on Mathlib's `Prop`-valued
    `Small`, proved unconditionally via proof irrelevance) together with
    `not_subsingleton_sigma_equiv` and `not_forall_subsingleton_sigma_equiv` (showing that the
    untruncated HoTT copy type `(B : Type w) × (A ≃ B)` is not a subsingleton under Lean 4's UIP;
    clause (2), Univalence, does not hold on `Type` in Lean 4 because `Eq` is `Prop`-valued and
    satisfies UIP rather than Univalence).
  * `defn:local-smallness`: `IsLocallySmall`, `isLocallySmall_of_type`.
  * Propositional resizing definition (`sec:foundations`): `PropResizing`, `propResizing_holds`.
  * `defn:sr` / `rmk:sr-special-case`: `setReplacement`.
  * `defn:emb-family`: `EmbFam`.
  * `prop:local-smallness-equiv`: `localSmallness_le_iff_eq`,
    `le_iff_inf_eq_and_eq_iff_le_and_le`.
  * `prop:img-small`: `small_basisRange`.
  * `prop:way-below-prop`: `subsingleton_smallWayBelow`.
  * `prop:spectral-is-prop`: `subsingleton_isSmallSpectral`.
  * `defn:spectral-map`: `IsSpectralMap`.
  * `defn:int-spec-basis`: `IntensionalSpectralBasis`, `ExtensionalSpectralBasis`.
  * `prop:basis-img-equiv`: `basisRangeEquivCompact`.
  * `lem:basis-to-spec`: `isSmallSpectral_of_intensional`.
  * `lem:spec-gives-basis`: `extensionalSpectralBasisOfSpectral`.
  * `def:extensionalization`: `IntensionalSpectralBasis.extensionalize`.
  * `lem:split-support`: `splitSupportSpectralBasis`.
  * `thm:answer`: `isSmallSpectral_tfae`, `spectralBasisSpecifiedEquiv`.
  * `lem:stone-prop`: `subsingleton_isSmallStone`.
  * Morphisms of Stone locales remark (`subsec:stone`): `isSpectralMap_of_stone`.
  * `lem:basis-to-stone`: `isSmallStone_of_intensional`.
  * `thm:answer-stone`: `isSmallStone_tfae`, `stoneBasisSpecifiedEquiv`.
-/

public section

universe u v v₁ v₂ v₃ w

namespace Order

/-- A `Type w`-indexed family in `A : Type v`. -/
abbrev Fam (A : Type v) : Type (max v (w + 1)) := (I : Type w) × (I → A)

/-- Embedding (injectivity) of a map between types. -/
@[expose]
def IsEmbedding {A : Type u} {B : Type v} (f : A → B) : Prop :=
  Function.Injective f

lemma isEmbedding_iff_injective {A : Type u} {B : Type v} {f : A → B} :
    IsEmbedding f ↔ Function.Injective f := Iff.rfl

lemma small_range_of_small_index {I : Type w} {A : Type v} (f : I → A) :
    Small.{w} (Set.range f) :=
  small_of_surjective Set.rangeFactorization_surjective

/-- Typeclass providing `Type w`-indexed joins `famSup`. -/
class FamSup (L : Type v) where
  famSup : ∀ {I : Type w}, (I → L) → L

export FamSup (famSup)

/-- A `Type w`-indexed family `d : I → L` is small-directed if `I` is nonempty and `d` is
upward-directed. -/
@[expose]
def IsSmallDirected {L : Type v} [Preorder L] {I : Type w} (d : I → L) : Prop :=
  Nonempty I ∧ Directed (· ≤ ·) d

lemma IsSmallDirected.comp_mono {L : Type v₁} {M : Type v₂} [Preorder L] [Preorder M]
    {I : Type w} {d : I → L} (hd : IsSmallDirected d) {f : L → M} (hf : Monotone f) :
    IsSmallDirected (fun i ↦ f (d i)) :=
  ⟨hd.1, fun i j ↦ let ⟨k, hi, hj⟩ := hd.2 i j; ⟨k, hf hi, hf hj⟩⟩

lemma isSmallDirected_punit {L : Type v} [Preorder L] (a : L) :
    IsSmallDirected (fun _ : PUnit.{w + 1} ↦ a) :=
  ⟨⟨PUnit.unit⟩, fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩

/-- A `Type w`-join-complete frame living in `Type v`. -/
class SmallJoinFrame (L : Type v) extends Lattice L, BoundedOrder L, FamSup.{v, w} L where
  le_famSup' : ∀ {I : Type w} (f : I → L) (i : I), f i ≤ famSup f
  famSup_le' : ∀ {I : Type w} (f : I → L) (a : L), (∀ i, f i ≤ a) → famSup f ≤ a
  inf_famSup_eq' : ∀ {I : Type w} (a : L) (f : I → L), a ⊓ famSup f = famSup (fun i ↦ a ⊓ f i)

namespace SmallJoinFrame

section Basic

variable {L : Type v} [SmallJoinFrame.{v, w} L]

lemma le_famSup {I : Type w} (f : I → L) (i : I) : f i ≤ famSup f :=
  SmallJoinFrame.le_famSup' f i

lemma famSup_le {I : Type w} (f : I → L) {a : L} (h : ∀ i, f i ≤ a) : famSup f ≤ a :=
  SmallJoinFrame.famSup_le' f a h

lemma le_famSup_of_le {I : Type w} (f : I → L) (i : I) {a : L} (h : a ≤ f i) : a ≤ famSup f :=
  h.trans (le_famSup f i)

lemma famSup_mono {I : Type w} {f g : I → L} (h : ∀ i, f i ≤ g i) : famSup f ≤ famSup g :=
  famSup_le f fun i ↦ le_famSup_of_le g i (h i)

lemma inf_famSup_eq {I : Type w} (a : L) (f : I → L) :
    a ⊓ famSup f = famSup (fun i ↦ a ⊓ f i) :=
  SmallJoinFrame.inf_famSup_eq' a f

lemma famSup_inf_eq {I : Type w} (f : I → L) (a : L) :
    famSup f ⊓ a = famSup (fun i ↦ f i ⊓ a) := by
  rw [inf_comm, inf_famSup_eq]
  congr 1; funext i; exact inf_comm a (f i)

lemma famSup_comm {I J : Type w} (f : I → J → L) :
    famSup (fun i ↦ famSup (fun j ↦ f i j)) = famSup (fun j ↦ famSup (fun i ↦ f i j)) := by
  refine le_antisymm ?_ ?_
  · exact famSup_le _ fun i ↦ famSup_le _ fun j ↦
      le_famSup_of_le _ j (le_famSup (fun i' ↦ f i' j) i)
  · exact famSup_le _ fun j ↦ famSup_le _ fun i ↦
      le_famSup_of_le _ i (le_famSup (fun j' ↦ f i j') j)

lemma famSup_const {I : Type w} [Nonempty I] (a : L) : famSup (fun _ : I ↦ a) = a :=
  le_antisymm (famSup_le _ fun _ ↦ le_rfl)
    (le_famSup (fun _ : I ↦ a) (Classical.arbitrary I))

lemma famSup_unique {I : Type w} [Unique I] (f : I → L) : famSup f = f default :=
  le_antisymm (famSup_le f fun i ↦ by rw [Unique.eq_default i]) (le_famSup f default)

lemma inf_sup_left (a b c : L) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  let g : ULift.{w} Bool → L := fun t ↦ if t.down then b else c
  have hbc : b ⊔ c = famSup g := le_antisymm
    (sup_le (le_famSup g ⟨true⟩) (le_famSup g ⟨false⟩))
    (famSup_le g fun ⟨t⟩ ↦ by cases t <;> simp [g])
  rw [hbc, inf_famSup_eq]
  refine le_antisymm (famSup_le _ fun ⟨t⟩ ↦ by cases t <;> simp [g])
    (sup_le (le_famSup (fun i ↦ a ⊓ g i) ⟨true⟩) (le_famSup (fun i ↦ a ⊓ g i) ⟨false⟩))

lemma inf_sup_right (a b c : L) : (a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c) := by
  rw [inf_comm, inf_sup_left, inf_comm c a, inf_comm c b]

lemma sup_inf_left (a b c : L) : a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  refine le_antisymm (le_inf (sup_le_sup_left inf_le_left a) (sup_le_sup_left inf_le_right a)) ?_
  exact le_of_eq <| calc
    (a ⊔ b) ⊓ (a ⊔ c)
      = ((a ⊔ b) ⊓ a) ⊔ ((a ⊔ b) ⊓ c) := inf_sup_left (a ⊔ b) a c
    _ = a ⊔ ((a ⊓ c) ⊔ (b ⊓ c)) := by
        rw [inf_eq_right.mpr le_sup_left, inf_sup_right]
    _ = (a ⊔ (a ⊓ c)) ⊔ (b ⊓ c) := (sup_assoc _ _ _).symm
    _ = a ⊔ (b ⊓ c) := by rw [sup_eq_left.mpr (inf_le_left : a ⊓ c ≤ a)]

lemma map_famSup_of_galoisConnection {K : Type v₁} {M : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} M]
    {f : K → M} {g : M → K} (hgc : GaloisConnection f g) {I : Type w} (d : I → K) :
    f (famSup d) = famSup (fun i ↦ f (d i)) := by
  refine le_antisymm ?_ (famSup_le _ fun i ↦ hgc.monotone_l (le_famSup d i))
  rw [hgc]
  exact famSup_le d fun i ↦ (hgc _ _).mp (le_famSup (fun j ↦ f (d j)) i)

end Basic

/-- Construct a `SmallJoinFrame.{v, w}` from a Mathlib `Order.Frame`. -/
@[expose, instance_reducible]
noncomputable def ofFrame (L : Type v) [Order.Frame L] : SmallJoinFrame.{v, w} L where
  famSup f := ⨆ i, f i
  le_famSup' f i := le_iSup f i
  famSup_le' _ _ h := iSup_le h
  inf_famSup_eq' a f := inf_iSup_eq a f

lemma famSup_of_frame {L : Type v} [Order.Frame L] {I : Type w} (f : I → L) :
    @famSup L (ofFrame.{v, w} L).toFamSup I f = ⨆ i, f i := rfl

/-- Lift a `SmallJoinFrame.{v, w} L` across `ULift.{u, v} L`. -/
instance instULift {L : Type v} [inst : SmallJoinFrame.{v, w} L] :
    SmallJoinFrame.{max u v, w} (ULift.{u, v} L) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ULift.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.down ⊔ b.down⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf a b := ⟨a.down ⊓ b.down⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  famSup f := ⟨famSup (fun i ↦ (f i).down)⟩
  le_famSup' f i := le_famSup (fun j ↦ (f j).down) i
  famSup_le' f _ h := famSup_le (fun j ↦ (f j).down) h
  inf_famSup_eq' a f := ULift.ext (inf_famSup_eq a.down (fun i ↦ (f i).down))

lemma ulift_down_le_iff {L : Type v} [SmallJoinFrame.{v, w} L]
    {a b : ULift.{u, v} L} :
    @LE.le (ULift.{u, v} L) (@SmallJoinFrame.instULift.{u, v, w} L _).toLE a b ↔
      a.down ≤ b.down := Iff.rfl

lemma ulift_famSup {L : Type v} [SmallJoinFrame.{v, w} L] {I : Type w}
    (f : I → ULift.{u, v} L) :
    (@famSup (ULift.{u, v} L) (@SmallJoinFrame.instULift.{u, v, w} L _).toFamSup I f).down =
      famSup (fun i ↦ (f i).down) := rfl

lemma ulift_inf {L : Type v} [SmallJoinFrame.{v, w} L] (a b : ULift.{u, v} L) :
    (@Min.min (ULift.{u, v} L) (@SmallJoinFrame.instULift.{u, v, w} L _).toMin a b).down =
      a.down ⊓ b.down := rfl

lemma ulift_sup {L : Type v} [SmallJoinFrame.{v, w} L] (a b : ULift.{u, v} L) :
    (@Max.max (ULift.{u, v} L) (@SmallJoinFrame.instULift.{u, v, w} L _).toMax a b).down =
      a.down ⊔ b.down := rfl

lemma ulift_bot {L : Type v} [SmallJoinFrame.{v, w} L] :
    (@Bot.bot (ULift.{u, v} L) (@SmallJoinFrame.instULift.{u, v, w} L _).toBot).down = ⊥ := rfl

lemma ulift_top {L : Type v} [SmallJoinFrame.{v, w} L] :
    (@Top.top (ULift.{u, v} L) (@SmallJoinFrame.instULift.{u, v, w} L _).toTop).down = ⊤ := rfl

end SmallJoinFrame

lemma eq_of_isCompl_of_isCompl {L : Type v} [SmallJoinFrame.{v, w} L]
    {c w₁ w₂ : L} (h₁ : IsCompl c w₁) (h₂ : IsCompl c w₂) : w₁ = w₂ := by
  have h12 : w₁ ≤ w₂ := calc
    w₁ = w₁ ⊓ ⊤ := (inf_top_eq w₁).symm
    _ = w₁ ⊓ (c ⊔ w₂) := by rw [codisjoint_iff.mp h₂.codisjoint]
    _ = (w₁ ⊓ c) ⊔ (w₁ ⊓ w₂) := SmallJoinFrame.inf_sup_left w₁ c w₂
    _ = ⊥ ⊔ (w₁ ⊓ w₂) := by rw [inf_comm, disjoint_iff.mp h₁.disjoint]
    _ = w₁ ⊓ w₂ := bot_sup_eq _
    _ ≤ w₂ := inf_le_right
  have h21 : w₂ ≤ w₁ := calc
    w₂ = w₂ ⊓ ⊤ := (inf_top_eq w₂).symm
    _ = w₂ ⊓ (c ⊔ w₁) := by rw [codisjoint_iff.mp h₁.codisjoint]
    _ = (w₂ ⊓ c) ⊔ (w₂ ⊓ w₁) := SmallJoinFrame.inf_sup_left w₂ c w₁
    _ = ⊥ ⊔ (w₂ ⊓ w₁) := by rw [inf_comm, disjoint_iff.mp h₂.disjoint]
    _ = w₂ ⊓ w₁ := bot_sup_eq _
    _ ≤ w₁ := inf_le_right
  exact le_antisymm h12 h21

/-- Finite join of elements indexed by a list. -/
@[expose]
def listSup {I : Type u} {L : Type v} [SemilatticeSup L] [OrderBot L] (f : I → L) : List I → L
  | [] => ⊥
  | i :: s => f i ⊔ listSup f s

@[simp]
lemma listSup_nil {I : Type u} {L : Type v} [SemilatticeSup L] [OrderBot L] (f : I → L) :
    listSup f [] = ⊥ := rfl

@[simp]
lemma listSup_cons {I : Type u} {L : Type v} [SemilatticeSup L] [OrderBot L]
    (f : I → L) (i : I) (s : List I) :
    listSup f (i :: s) = f i ⊔ listSup f s := rfl

lemma listSup_append {I : Type u} {L : Type v} [SemilatticeSup L] [OrderBot L]
    (f : I → L) (s t : List I) :
    listSup f (s ++ t) = listSup f s ⊔ listSup f t := by
  induction s with
  | nil => simp
  | cons i s ih => simp [ih, sup_assoc]

lemma listSup_le {I : Type u} {L : Type v} [SemilatticeSup L] [OrderBot L]
    {f : I → L} {s : List I} {a : L} (h : ∀ i ∈ s, f i ≤ a) :
    listSup f s ≤ a := by
  induction s with
  | nil => exact bot_le
  | cons i s ih =>
    exact sup_le (h i List.mem_cons_self) (ih fun j hj ↦ h j (List.mem_cons_of_mem i hj))

lemma isSmallDirected_listSup {I : Type w} {L : Type v} [SemilatticeSup L] [OrderBot L]
    (f : I → L) : IsSmallDirected (listSup f) :=
  ⟨⟨[]⟩, fun s t ↦ ⟨s ++ t, by rw [listSup_append]; exact le_sup_left,
    by rw [listSup_append]; exact le_sup_right⟩⟩

lemma famSup_listSup_eq {I : Type w} {L : Type v} [SmallJoinFrame.{v, w} L] (f : I → L) :
    famSup (listSup f) = famSup f := by
  refine le_antisymm ?_ ?_
  · exact SmallJoinFrame.famSup_le _ fun s ↦ listSup_le fun i _ ↦ SmallJoinFrame.le_famSup f i
  · exact SmallJoinFrame.famSup_le f fun i ↦
      SmallJoinFrame.le_famSup_of_le (listSup f) [i] (by simp)

/-- Homomorphism of `SmallJoinFrame`s preserving `⊤`, binary `⊓`, and `Type w`-indexed `famSup`. -/
structure SmallFrameHom (K : Type v₁) (L : Type v₂)
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L] where
  toFun : K → L
  map_top' : toFun ⊤ = ⊤
  map_inf' : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_famSup' : ∀ {I : Type w} (f : I → K), toFun (famSup f) = famSup (fun i ↦ toFun (f i))

namespace SmallFrameHom

section Ops

variable {K : Type v₁} {L : Type v₂} {M : Type v₃}
  [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L] [SmallJoinFrame.{v₃, w} M]

instance instFunLike : FunLike (SmallFrameHom.{v₁, v₂, w} K L) K L where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr

@[ext]
theorem ext {f g : SmallFrameHom.{v₁, v₂, w} K L} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma map_top (f : SmallFrameHom.{v₁, v₂, w} K L) : f ⊤ = ⊤ := f.map_top'

lemma map_inf (f : SmallFrameHom.{v₁, v₂, w} K L) (a b : K) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b

lemma map_famSup (f : SmallFrameHom.{v₁, v₂, w} K L) {I : Type w} (g : I → K) :
    f (famSup g) = famSup (fun i ↦ f (g i)) := f.map_famSup' g

lemma monotone (f : SmallFrameHom.{v₁, v₂, w} K L) : Monotone f := by
  intro a b hab
  have h : f (a ⊓ b) = f a := by rw [inf_eq_left.mpr hab]
  rw [f.map_inf] at h
  exact h ▸ inf_le_right

@[simp]
lemma map_bot (f : SmallFrameHom.{v₁, v₂, w} K L) : f ⊥ = ⊥ := by
  have hbot : (⊥ : K) = famSup (fun e : PEmpty.{w + 1} ↦ e.elim) :=
    le_antisymm bot_le (SmallJoinFrame.famSup_le _ fun e ↦ e.elim)
  rw [hbot, f.map_famSup]
  exact le_antisymm (SmallJoinFrame.famSup_le _ fun e ↦ e.elim) bot_le

lemma map_sup (f : SmallFrameHom.{v₁, v₂, w} K L) (a b : K) : f (a ⊔ b) = f a ⊔ f b := by
  let g : ULift.{w} Bool → K := fun t ↦ if t.down then a else b
  have hab : a ⊔ b = famSup g := le_antisymm
    (sup_le (SmallJoinFrame.le_famSup g ⟨true⟩) (SmallJoinFrame.le_famSup g ⟨false⟩))
    (SmallJoinFrame.famSup_le g fun ⟨t⟩ ↦ by cases t <;> simp [g])
  rw [hab, f.map_famSup]
  refine le_antisymm (SmallJoinFrame.famSup_le _ fun ⟨t⟩ ↦ by cases t <;> simp [g])
    (sup_le (SmallJoinFrame.le_famSup (fun i ↦ f (g i)) ⟨true⟩)
      (SmallJoinFrame.le_famSup (fun i ↦ f (g i)) ⟨false⟩))

/-- Identity `SmallFrameHom`. -/
@[expose]
protected def id (A : Type v₁) [SmallJoinFrame.{v₁, w} A] : SmallFrameHom.{v₁, v₁, w} A A where
  toFun := id
  map_top' := rfl
  map_inf' _ _ := rfl
  map_famSup' _ := rfl

/-- Composition of `SmallFrameHom`s. -/
@[expose]
def comp (g : SmallFrameHom.{v₂, v₃, w} L M) (f : SmallFrameHom.{v₁, v₂, w} K L) :
    SmallFrameHom.{v₁, v₃, w} K M where
  toFun x := g (f x)
  map_top' := by simp
  map_inf' a b := by rw [f.map_inf, g.map_inf]
  map_famSup' h := by rw [f.map_famSup, g.map_famSup]

@[simp]
lemma comp_apply (g : SmallFrameHom.{v₂, v₃, w} L M) (f : SmallFrameHom.{v₁, v₂, w} K L) (x : K) :
    g.comp f x = g (f x) := rfl

lemma id_comp (f : SmallFrameHom.{v₁, v₂, w} K L) : (SmallFrameHom.id L).comp f = f := rfl

lemma comp_id (f : SmallFrameHom.{v₁, v₂, w} K L) : f.comp (SmallFrameHom.id K) = f := rfl

lemma comp_assoc {N : Type u} [SmallJoinFrame.{u, w} N]
    (h : SmallFrameHom.{v₃, u, w} M N) (g : SmallFrameHom.{v₂, v₃, w} L M)
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Lift a `SmallFrameHom` across `ULift`. -/
@[expose]
def uliftMap (f : SmallFrameHom.{v₁, v₂, w} K L) :
    @SmallFrameHom.{max u v₁, max u v₂, w} (ULift.{u, v₁} K) (ULift.{u, v₂} L)
      (@SmallJoinFrame.instULift.{u, v₁, w} K _) (@SmallJoinFrame.instULift.{u, v₂, w} L _) :=
  @SmallFrameHom.mk (ULift.{u, v₁} K) (ULift.{u, v₂} L)
    (@SmallJoinFrame.instULift.{u, v₁, w} K _) (@SmallJoinFrame.instULift.{u, v₂, w} L _)
    (fun x ↦ ⟨f x.down⟩)
    (ULift.ext f.map_top)
    (fun a b ↦ ULift.ext (f.map_inf a.down b.down))
    (fun {_} g ↦ ULift.ext (f.map_famSup (fun i ↦ (g i).down)))

end Ops

end SmallFrameHom

/-- Small way-below relation `u ≪ v'` in a `SmallJoinFrame`. -/
@[expose]
def SmallWayBelow {L : Type v} [SmallJoinFrame.{v, w} L] (u v' : L) : Prop :=
  ∀ ⦃I : Type w⦄ (d : I → L), IsSmallDirected d → v' ≤ famSup d → ∃ i : I, u ≤ d i

/-- Small compactness of an element `k` of a `SmallJoinFrame`. -/
@[expose]
def IsSmallCompact {L : Type v} [SmallJoinFrame.{v, w} L] (k : L) : Prop :=
  SmallWayBelow.{v, w} k k

@[simp]
lemma isSmallCompact_bot {L : Type v} [SmallJoinFrame.{v, w} L] :
    IsSmallCompact.{v, w} (⊥ : L) :=
  fun _ _ hd _ ↦ let ⟨i⟩ := hd.1; ⟨i, bot_le⟩

lemma IsSmallCompact.sup {L : Type v} [SmallJoinFrame.{v, w} L] {k₁ k₂ : L}
    (h₁ : IsSmallCompact.{v, w} k₁) (h₂ : IsSmallCompact.{v, w} k₂) :
    IsSmallCompact.{v, w} (k₁ ⊔ k₂) := by
  intro I d hd hle
  obtain ⟨i₁, hi₁⟩ := h₁ d hd (le_sup_left.trans hle)
  obtain ⟨i₂, hi₂⟩ := h₂ d hd (le_sup_right.trans hle)
  obtain ⟨i, h1i, h2i⟩ := hd.2 i₁ i₂
  exact ⟨i, sup_le (hi₁.trans h1i) (hi₂.trans h2i)⟩

/-- Subtype of small-compact opens of `L`. -/
abbrev SmallCompactOpens (L : Type v) [SmallJoinFrame.{v, w} L] : Type v :=
  {k : L // IsSmallCompact.{v, w} k}

/-- Compactness of a `SmallJoinFrame` (`⊤` is small-compact). -/
@[expose]
def IsSmallCompactFrame (L : Type v) [SmallJoinFrame.{v, w} L] : Prop :=
  IsSmallCompact.{v, w} (⊤ : L)

lemma isSmallCompactFrame_iff {L : Type v} [SmallJoinFrame.{v, w} L] :
    IsSmallCompactFrame.{v, w} L ↔ IsSmallCompact.{v, w} (⊤ : L) := Iff.rfl

/-- Clopenness (existence of a Boolean complement) in a bounded lattice. -/
@[expose]
def IsSmallClopen {L : Type v} [Lattice L] [BoundedOrder L] (c : L) : Prop :=
  ∃ w : L, c ⊓ w = ⊥ ∧ c ⊔ w = ⊤

lemma isSmallClopen_iff {L : Type v} [Lattice L] [BoundedOrder L] {c : L} :
    IsSmallClopen c ↔ ∃ w : L, c ⊓ w = ⊥ ∧ c ⊔ w = ⊤ := Iff.rfl

lemma isSmallClopen_iff_exists_isCompl {L : Type v} [Lattice L] [BoundedOrder L] {c : L} :
    IsSmallClopen c ↔ ∃ w : L, IsCompl c w :=
  ⟨fun ⟨w, h1, h2⟩ ↦ ⟨w, disjoint_iff.mpr h1, codisjoint_iff.mpr h2⟩,
   fun ⟨w, h⟩ ↦ ⟨w, disjoint_iff.mp h.disjoint, codisjoint_iff.mp h.codisjoint⟩⟩

lemma isSmallClopen_bot {L : Type v} [Lattice L] [BoundedOrder L] : IsSmallClopen (⊥ : L) :=
  ⟨⊤, bot_inf_eq _, bot_sup_eq _⟩

lemma IsSmallClopen.sup {L : Type v} [SmallJoinFrame.{v, w} L] {c₁ c₂ : L}
    (h₁ : IsSmallClopen c₁) (h₂ : IsSmallClopen c₂) : IsSmallClopen (c₁ ⊔ c₂) := by
  obtain ⟨w₁, hi₁, hs₁⟩ := h₁
  obtain ⟨w₂, hi₂, hs₂⟩ := h₂
  refine ⟨w₁ ⊓ w₂, ?_, ?_⟩
  · rw [SmallJoinFrame.inf_sup_right, ← inf_assoc, hi₁, bot_inf_eq, bot_sup_eq,
      inf_left_comm, hi₂, inf_bot_eq]
  · rw [SmallJoinFrame.sup_inf_left, sup_right_comm, hs₁, top_sup_eq,
      sup_assoc, hs₂, sup_top_eq, inf_top_eq]

lemma IsSmallClopen.inf {L : Type v} [SmallJoinFrame.{v, w} L] {c₁ c₂ : L}
    (h₁ : IsSmallClopen c₁) (h₂ : IsSmallClopen c₂) : IsSmallClopen (c₁ ⊓ c₂) := by
  obtain ⟨w₁, hi₁, hs₁⟩ := h₁
  obtain ⟨w₂, hi₂, hs₂⟩ := h₂
  refine ⟨w₁ ⊔ w₂, ?_, ?_⟩
  · rw [SmallJoinFrame.inf_sup_left, inf_right_comm, hi₁, bot_inf_eq, bot_sup_eq,
      inf_assoc, hi₂, inf_bot_eq]
  · rw [sup_comm, SmallJoinFrame.sup_inf_left, sup_right_comm w₁ w₂ c₁, sup_comm w₁ c₁, hs₁,
      top_sup_eq, top_inf_eq, sup_assoc, sup_comm w₂ c₂, hs₂, sup_top_eq]

lemma IsSmallClopen.map {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    {c : K} (hc : IsSmallClopen c) (f : SmallFrameHom.{v₁, v₂, w} K L) :
    IsSmallClopen (f c) := by
  obtain ⟨w, hi, hs⟩ := hc
  exact ⟨f w, by rw [← f.map_inf, hi, f.map_bot], by rw [← f.map_sup, hs, f.map_top]⟩

lemma IsSmallClopen.isSmallCompact {L : Type v} [SmallJoinFrame.{v, w} L] {c : L}
    (hc : IsSmallClopen c) (hcomp : IsSmallCompactFrame.{v, w} L) :
    IsSmallCompact.{v, w} c := by
  obtain ⟨w, hi, hs⟩ := hc
  intro I d hd hle
  have hdir : IsSmallDirected (fun i ↦ d i ⊔ w) :=
    hd.comp_mono (fun _ _ h ↦ sup_le_sup_right h w)
  have htop : (⊤ : L) ≤ famSup (fun i ↦ d i ⊔ w) := by
    rw [← hs]
    obtain ⟨i₀⟩ := hd.1
    exact sup_le (hle.trans (SmallJoinFrame.famSup_mono fun _ ↦ le_sup_left))
      (le_sup_right.trans (SmallJoinFrame.le_famSup (fun i ↦ d i ⊔ w) i₀))
  obtain ⟨i, hiw⟩ := hcomp (fun i ↦ d i ⊔ w) hdir htop
  refine ⟨i, ?_⟩
  calc c = c ⊓ ⊤ := (inf_top_eq c).symm
    _ ≤ c ⊓ (d i ⊔ w) := inf_le_inf_left c hiw
    _ = (c ⊓ d i) ⊔ (c ⊓ w) := SmallJoinFrame.inf_sup_left c (d i) w
    _ = c ⊓ d i := by rw [hi, sup_bot_eq]
    _ ≤ d i := inf_le_right

lemma isSmallClopen_listSup {I : Type u} {L : Type v} [SmallJoinFrame.{v, w} L]
    {f : I → L} (hf : ∀ i, IsSmallClopen (f i)) (s : List I) :
    IsSmallClopen (listSup f s) := by
  induction s with
  | nil => exact isSmallClopen_bot
  | cons i s ih => exact (hf i).sup ih

/-- Subtype of clopen elements of a bounded lattice. -/
abbrev SmallClopens (L : Type v) [Lattice L] [BoundedOrder L] : Type v :=
  {c : L // IsSmallClopen c}

/-- Intensional small directed basis of a `SmallJoinFrame`. -/
structure SmallIntensionalBasis (L : Type v) [SmallJoinFrame.{v, w} L] where
  index : Type w
  elem : index → L
  coverIndex : L → Type w
  coverMap : ∀ a : L, coverIndex a → index
  cover_directed : ∀ a : L, IsSmallDirected (fun j ↦ elem (coverMap a j))
  cover_eq : ∀ a : L, a = famSup (fun j ↦ elem (coverMap a j))

lemma SmallIntensionalBasis.exists_eq_of_isSmallCompact {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : SmallIntensionalBasis.{v, w} L) {k : L} (hk : IsSmallCompact.{v, w} k) :
    ∃ i : B.index, B.elem i = k := by
  obtain ⟨j, hj⟩ := hk (fun j ↦ B.elem (B.coverMap k j)) (B.cover_directed k) (B.cover_eq k).le
  refine ⟨B.coverMap k j, le_antisymm ?_ hj⟩
  exact (SmallJoinFrame.le_famSup (fun j' ↦ B.elem (B.coverMap k j')) j).trans (B.cover_eq k).ge

/-- Close an undirected generating family under finite joins to obtain a directed
`SmallIntensionalBasis`. -/
@[expose]
def SmallIntensionalBasis.ofUndirected {L : Type v} [SmallJoinFrame.{v, w} L]
    (I : Type w) (elem : I → L)
    (covIdx : L → Type w) (covMap : ∀ a : L, covIdx a → I)
    (hcov : ∀ a : L, a = famSup (fun j ↦ elem (covMap a j))) :
    SmallIntensionalBasis.{v, w} L where
  index := List I
  elem := listSup elem
  coverIndex a := List (covIdx a)
  coverMap a s := s.map (covMap a)
  cover_directed a := by
    have heq : (fun s : List (covIdx a) ↦ listSup elem (s.map (covMap a))) =
        listSup (fun j ↦ elem (covMap a j)) := by
      funext s
      induction s with
      | nil => rfl
      | cons j s ih => simp [ih]
    rw [heq]
    exact isSmallDirected_listSup (fun j ↦ elem (covMap a j))
  cover_eq a := by
    have heq : (fun s : List (covIdx a) ↦ listSup elem (s.map (covMap a))) =
        listSup (fun j ↦ elem (covMap a j)) := by
      funext s
      induction s with
      | nil => rfl
      | cons j s ih => simp [ih]
    rw [heq, famSup_listSup_eq]
    exact hcov a

/-- Extensional small basis of a `SmallJoinFrame`. -/
structure SmallBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    SmallIntensionalBasis.{v, w} L where
  embedding : IsEmbedding elem

/-- A `SmallJoinFrame` is spectral if `⊤` is compact, binary meets of compacts are compact,
every open is a small-directed join of compacts, and `SmallCompactOpens L` is `Type w`-small. -/
class IsSmallSpectral (L : Type v) [SmallJoinFrame.{v, w} L] : Prop where
  compact_top : IsSmallCompact.{v, w} (⊤ : L)
  compact_inf : ∀ {k₁ k₂ : L}, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
    IsSmallCompact.{v, w} (k₁ ⊓ k₂)
  eq_famSup_compact : ∀ a : L, ∃ (I : Type w) (f : I → L),
    (∀ i, IsSmallCompact.{v, w} (f i)) ∧ IsSmallDirected f ∧ a = famSup f
  small_compactOpens : Small.{w} (SmallCompactOpens.{v, w} L)

lemma IsSmallSpectral.le_iff_forall_compact {L : Type v} [SmallJoinFrame.{v, w} L]
    [IsSmallSpectral.{v, w} L] {a b : L} :
    a ≤ b ↔ ∀ k : L, IsSmallCompact.{v, w} k → k ≤ a → k ≤ b := by
  refine ⟨fun hab _ _ hka ↦ hka.trans hab, fun h ↦ ?_⟩
  obtain ⟨I, f, hcmp, _, heq⟩ := IsSmallSpectral.eq_famSup_compact a
  rw [heq]
  exact SmallJoinFrame.famSup_le f fun i ↦
    h (f i) (hcmp i) (heq ▸ SmallJoinFrame.le_famSup f i)

/-- Canonical extensional `SmallBasis` of a spectral `SmallJoinFrame`. -/
@[expose]
noncomputable def IsSmallSpectral.toSmallBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    [IsSmallSpectral.{v, w} L] : SmallBasis.{v, w} L :=
  let hsm : Small.{w} (SmallCompactOpens.{v, w} L) := IsSmallSpectral.small_compactOpens
  let e := @equivShrink.{w} (SmallCompactOpens.{v, w} L) hsm
  let hsmSub : ∀ a : L, Small.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} :=
    fun _ ↦ @small_subtype _ hsm _
  { index := @Shrink.{w} (SmallCompactOpens.{v, w} L) hsm
    elem := fun i ↦ (e.symm i).1
    coverIndex := fun a ↦ @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a)
    coverMap := fun a j ↦
      e ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a)).symm j).1
    cover_directed := fun a ↦ by
      let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a)
      have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).1)).1) = fun j ↦ (eSub.symm j).1.1 := by
        ext j; simp [eSub]
      rw [hsimp]
      refine ⟨⟨eSub ⟨⟨⊥, isSmallCompact_bot⟩, bot_le⟩⟩, fun j₁ j₂ ↦ ?_⟩
      let k₁ := (eSub.symm j₁).1
      let k₂ := (eSub.symm j₂).1
      let k₁₂ : SmallCompactOpens.{v, w} L := ⟨k₁.1 ⊔ k₂.1, k₁.2.sup k₂.2⟩
      refine ⟨eSub ⟨k₁₂, sup_le (eSub.symm j₁).2 (eSub.symm j₂).2⟩, ?_, ?_⟩
      · simp [k₁₂, k₁]
      · simp [k₁₂, k₂]
    cover_eq := fun a ↦ by
      let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a)
      have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).1)).1) = fun j ↦ (eSub.symm j).1.1 := by
        ext j; simp [eSub]
      rw [hsimp]
      refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun j ↦ (eSub.symm j).2)
      rw [IsSmallSpectral.le_iff_forall_compact]
      intro k hk hka
      exact SmallJoinFrame.le_famSup_of_le _ (eSub ⟨⟨k, hk⟩, hka⟩) (by simp [eSub])
    embedding := isEmbedding_iff_injective.mpr fun _ _ h ↦ e.symm.injective (Subtype.ext h) }

/-- A `SmallJoinFrame` is Stone if it is compact, every open is a small-directed join of clopens,
and `SmallClopens L` is `Type w`-small. -/
class IsSmallStone (L : Type v) [SmallJoinFrame.{v, w} L] : Prop where
  compact_top : IsSmallCompactFrame.{v, w} L
  eq_famSup_clopen : ∀ a : L, ∃ (I : Type w) (f : I → L),
    (∀ i, IsSmallClopen (f i)) ∧ IsSmallDirected f ∧ a = famSup f
  small_clopens : Small.{w} (SmallClopens L)

lemma IsSmallStone.isSmallCompact_iff_isSmallClopen {L : Type v} [SmallJoinFrame.{v, w} L]
    [hStone : IsSmallStone.{v, w} L] {k : L} :
    IsSmallCompact.{v, w} k ↔ IsSmallClopen k := by
  refine ⟨fun hk ↦ ?_, fun hcl ↦ hcl.isSmallCompact hStone.compact_top⟩
  obtain ⟨I, f, hcl, hdir, heq⟩ := hStone.eq_famSup_clopen k
  obtain ⟨i, hi⟩ := hk f hdir heq.le
  have hfeq : f i = k := le_antisymm (heq ▸ SmallJoinFrame.le_famSup f i) hi
  exact hfeq ▸ hcl i

instance IsSmallStone.toIsSmallSpectral {L : Type v} [SmallJoinFrame.{v, w} L]
    [hStone : IsSmallStone.{v, w} L] : IsSmallSpectral.{v, w} L where
  compact_top := hStone.compact_top
  compact_inf hk₁ hk₂ := by
    rw [IsSmallStone.isSmallCompact_iff_isSmallClopen] at hk₁ hk₂ ⊢
    exact hk₁.inf hk₂
  eq_famSup_compact a := by
    obtain ⟨I, f, hcl, hdir, heq⟩ := hStone.eq_famSup_clopen a
    exact ⟨I, f, fun i ↦ (hcl i).isSmallCompact hStone.compact_top, hdir, heq⟩
  small_compactOpens := by
    let e : SmallClopens L ≃ SmallCompactOpens.{v, w} L :=
      { toFun := fun c ↦ ⟨c.1, IsSmallStone.isSmallCompact_iff_isSmallClopen.mpr c.2⟩
        invFun := fun k ↦ ⟨k.1, IsSmallStone.isSmallCompact_iff_isSmallClopen.mp k.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact @small_map _ _ hStone.small_clopens e.symm

end Order

namespace Papers.arxiv_2402_03134

open Order

section Foundations

/-- Being `Type w`-small is a proposition (`lem:being-small-is-prop`, clause (1)): because
Mathlib's `Small.{w} A` is `Prop`-valued, `Subsingleton (Small.{w} A)` holds unconditionally via
proof irrelevance without Univalence. The equivalence with Univalence (clause (2)) does not
hold on `Type` in Lean 4 because `Eq` is `Prop`-valued and satisfies UIP rather than
Univalence. -/
theorem subsingleton_small (A : Type u) : Subsingleton (Small.{w} A) :=
  inferInstance

/-- Under Lean 4's `Prop`-valued equality (UIP) rather than HoTT Univalence, the untruncated
smallness witness type `(B : Type w) × (A ≃ B)` is not a `Subsingleton` (witnessed on
`ULift.{u, 0} Bool`). -/
theorem not_subsingleton_sigma_equiv :
    ¬ Subsingleton ((B : Type w) × (ULift.{u, 0} Bool ≃ B)) := by
  intro h
  let flip : Bool ≃ Bool :=
    { toFun := (!·)
      invFun := (!·)
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  let e₁ : ULift.{u, 0} Bool ≃ ULift.{w, 0} Bool :=
    Equiv.ulift.{u, 0}.trans Equiv.ulift.{w, 0}.symm
  let e₂ : ULift.{u, 0} Bool ≃ ULift.{w, 0} Bool :=
    Equiv.ulift.{u, 0}.trans (flip.trans Equiv.ulift.{w, 0}.symm)
  have heq : (⟨ULift.{w, 0} Bool, e₁⟩ : (B : Type w) × (ULift.{u, 0} Bool ≃ B)) =
      ⟨ULift.{w, 0} Bool, e₂⟩ := @Subsingleton.elim _ h _ _
  have he : e₁ = e₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
  have hval := congrArg (fun e ↦ (e ⟨true⟩).down) he
  simp [e₁, e₂, flip] at hval

/-- Lean 4 counterpart of the negative direction of `lem:being-small-is-prop` without Univalence:
the universal assertion that `(B : Type w) × (A ≃ B)` is always a `Subsingleton` is false in
Lean 4's type theory. -/
theorem not_forall_subsingleton_sigma_equiv :
    ¬ ∀ A : Type u, Subsingleton ((B : Type w) × (A ≃ B)) :=
  fun h ↦ not_subsingleton_sigma_equiv.{u, w} (h (ULift.{u, 0} Bool))

/-- A type `X` is locally `Type w`-small if every equality type `PLift (x = y)` is
`Type w`-small. -/
def IsLocallySmall (X : Type u) : Prop :=
  ∀ x y : X, Small.{w} (PLift (x = y))

/-- Definitional formula for `IsLocallySmall`. -/
lemma isLocallySmall_def (X : Type u) :
    IsLocallySmall.{u, w} X = (∀ x y : X, Small.{w} (PLift (x = y))) := by
  rw [IsLocallySmall]

/-- Characterization of local `Type w`-smallness. -/
lemma isLocallySmall_iff {X : Type u} :
    IsLocallySmall.{u, w} X ↔ ∀ x y : X, Small.{w} (PLift (x = y)) := by
  rw [isLocallySmall_def]

/-- Every type in Lean is locally `Type w`-small since equality lies in `Prop`. -/
theorem isLocallySmall_of_type (X : Type u) : IsLocallySmall.{u, w} X :=
  fun _ _ ↦ inferInstance

/-- Propositional resizing from `Type u` to `Type v`: every subsingleton type in `Type u` is
`Type v`-small. -/
def PropResizing : Prop :=
  ∀ P : Type u, Subsingleton P → Small.{v} P

/-- Definitional formula for `PropResizing`. -/
lemma propResizing_def :
    PropResizing.{u, v} = (∀ P : Type u, Subsingleton P → Small.{v} P) := by
  rw [PropResizing]

/-- Characterization of `PropResizing`. -/
lemma propResizing_iff :
    PropResizing.{u, v} ↔ ∀ P : Type u, Subsingleton P → Small.{v} P := by
  rw [propResizing_def]

/-- Propositional resizing holds in Lean's type theory. -/
theorem propResizing_holds : PropResizing.{u, v} :=
  fun _ _ ↦ inferInstance

/-- Set replacement: the image `Set.range f` of a function out of a `Type w`-small domain is
`Type w`-small. -/
theorem setReplacement {I : Type u} {Y : Type v} (f : I → Y) (hI : Small.{w} I) :
    Small.{w} (Set.range f) := by
  let _ : Small.{w} I := hI
  exact small_of_surjective Set.rangeFactorization_surjective

/-- Type of `Type w`-indexed embedding families on `A : Type v`. -/
abbrev EmbFam (A : Type v) : Type (max v (w + 1)) :=
  {f : Fam.{v, w} A // IsEmbedding f.2}

/-- Equivalence between local smallness of the frame order and local smallness of equality. -/
theorem localSmallness_le_iff_eq {L : Type v} [SmallJoinFrame.{v, w} L] :
    (∀ x y : L, Small.{w} (PLift (x ≤ y))) ↔ (∀ x y : L, Small.{w} (PLift (x = y))) := by
  refine ⟨fun _ x y ↦ small_of_injective (f := fun _ : PLift (x = y) ↦ ()) ?_,
    fun _ x y ↦ small_of_injective (f := fun _ : PLift (x ≤ y) ↦ ()) ?_⟩
  · intro ⟨h₁⟩ ⟨h₂⟩ _; rfl
  · intro ⟨h₁⟩ ⟨h₂⟩ _; rfl

/-- Order characterization `x ≤ y ↔ x ⊓ y = x` and `x = y ↔ x ≤ y ∧ y ≤ x` in any
`SmallJoinFrame`. -/
theorem le_iff_inf_eq_and_eq_iff_le_and_le {L : Type v} [SmallJoinFrame.{v, w} L] (x y : L) :
    (x ≤ y ↔ x ⊓ y = x) ∧ (x = y ↔ x ≤ y ∧ y ≤ x) :=
  ⟨inf_eq_left.symm, le_antisymm_iff⟩

/-- The image `Set.range B.elem` of any small intensional basis is `Type w`-small. -/
theorem small_basisRange {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : SmallIntensionalBasis.{v, w} L) : Small.{w} (Set.range B.elem) :=
  small_range_of_small_index B.elem

end Foundations

section Spectral

/-- The small way-below relation is a proposition. -/
theorem subsingleton_smallWayBelow {L : Type v} [SmallJoinFrame.{v, w} L] (u v' : L) :
    Subsingleton (SmallWayBelow.{v, w} u v') :=
  inferInstance

/-- Being a spectral `SmallJoinFrame` is a proposition. -/
theorem subsingleton_isSmallSpectral (L : Type v) [SmallJoinFrame.{v, w} L] :
    Subsingleton (IsSmallSpectral.{v, w} L) :=
  inferInstance

/-- A `SmallFrameHom f : K → L` is spectral if it preserves small-compact opens. -/
def IsSpectralMap {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    (f : SmallFrameHom.{v₁, v₂, w} K L) : Prop :=
  ∀ ⦃k : K⦄, IsSmallCompact.{v₁, w} k → IsSmallCompact.{v₂, w} (f k)

/-- Definitional formula for `IsSpectralMap`. -/
lemma isSpectralMap_def {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    IsSpectralMap.{v₁, v₂, w} f =
      (∀ ⦃k : K⦄, IsSmallCompact.{v₁, w} k → IsSmallCompact.{v₂, w} (f k)) := by
  rw [IsSpectralMap]

/-- Characterization of spectral `SmallFrameHom`s. -/
lemma isSpectralMap_iff {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    {f : SmallFrameHom.{v₁, v₂, w} K L} :
    IsSpectralMap.{v₁, v₂, w} f ↔
      ∀ ⦃k : K⦄, IsSmallCompact.{v₁, w} k → IsSmallCompact.{v₂, w} (f k) := by
  rw [isSpectralMap_def]

/-- An intensional small spectral basis on `L`: a `SmallIntensionalBasis.{v, w} L` whose basic
opens are small compact, contain `⊤`, and are closed under binary meets. -/
structure IntensionalSpectralBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    SmallIntensionalBasis.{v, w} L where
  /-- Every basic open is small compact. -/
  compact_elem : ∀ i : index, IsSmallCompact.{v, w} (elem i)
  /-- `⊤` is in the basis. -/
  exists_top : ∃ t : index, elem t = ⊤
  /-- The basis is closed under binary meets. -/
  exists_inf : ∀ i j : index, ∃ k : index, elem k = elem i ⊓ elem j

/-- An extensional small spectral basis on `L`: an `IntensionalSpectralBasis` whose underlying
map `elem : index → L` is an embedding (`IsEmbedding elem`). -/
structure ExtensionalSpectralBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    IntensionalSpectralBasis.{v, w} L where
  /-- Extensionality (embedding / injectivity) of `elem`. -/
  embedding : IsEmbedding elem

/-- Forget the spectral conditions of an `ExtensionalSpectralBasis` to obtain a `SmallBasis`. -/
def ExtensionalSpectralBasis.toSmallBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : ExtensionalSpectralBasis.{v, w} L) : SmallBasis.{v, w} L where
  __ := B.toSmallIntensionalBasis
  embedding := B.embedding

/-- Extensionalize an `IntensionalSpectralBasis` to an `ExtensionalSpectralBasis`. -/
noncomputable def IntensionalSpectralBasis.extensionalize {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : IntensionalSpectralBasis.{v, w} L) : ExtensionalSpectralBasis.{v, w} L :=
  let img := Set.range B.elem
  have hsm : Small.{w} img := small_basisRange B.toSmallIntensionalBasis
  let e : @Shrink.{w} img hsm ≃ img := (@equivShrink.{w} img hsm).symm
  { index := @Shrink.{w} img hsm
    elem := fun x ↦ (e x).1
    coverIndex := B.coverIndex
    coverMap := fun a j ↦ e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩
    cover_directed := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_directed a
    cover_eq := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_eq a
    compact_elem := fun x ↦ by
      obtain ⟨i, hi⟩ := (e x).2
      rw [← hi]
      exact B.compact_elem i
    exists_top := by
      obtain ⟨t, ht⟩ := B.exists_top
      refine ⟨e.symm ⟨⊤, t, ht⟩, ?_⟩
      simp [e]
    exists_inf := fun x y ↦ by
      obtain ⟨i, hi⟩ := (e x).2
      obtain ⟨j, hj⟩ := (e y).2
      obtain ⟨k, hk⟩ := B.exists_inf i j
      refine ⟨e.symm ⟨(e x).1 ⊓ (e y).1, k, ?_⟩, ?_⟩
      · rw [hk, hi, hj]
      · simp [e]
    embedding := isEmbedding_iff_injective.mpr fun x₁ x₂ hx ↦ e.injective (Subtype.ext hx) }

/-- Equivalence between `Set.range B.elem` and `SmallCompactOpens.{v, w} L` for any small
intensional basis `B` consisting of small-compact opens. -/
noncomputable def basisRangeEquivCompact {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : SmallIntensionalBasis.{v, w} L)
    (hcmp : ∀ i : B.index, IsSmallCompact.{v, w} (B.elem i)) :
    Set.range B.elem ≃ SmallCompactOpens.{v, w} L where
  toFun x := ⟨x.1, by obtain ⟨i, hi⟩ := x.2; rw [← hi]; exact hcmp i⟩
  invFun k := ⟨k.1, by
    obtain ⟨i, hi⟩ := B.exists_eq_of_isSmallCompact k.2
    exact ⟨i, hi⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- A `SmallJoinFrame` admitting an unspecified intensional small spectral basis is spectral. -/
theorem isSmallSpectral_of_intensional {L : Type v} [SmallJoinFrame.{v, w} L]
    (h : Nonempty (IntensionalSpectralBasis.{v, w} L)) : IsSmallSpectral.{v, w} L := by
  obtain ⟨B⟩ := h
  have hsm_img : Small.{w} (Set.range B.elem) := small_basisRange B.toSmallIntensionalBasis
  have hsm_cmp : Small.{w} (SmallCompactOpens.{v, w} L) :=
    @small_map _ _ hsm_img (basisRangeEquivCompact B.toSmallIntensionalBasis B.compact_elem).symm
  refine ⟨?_, ?_, ?_, hsm_cmp⟩
  · obtain ⟨t, ht⟩ := B.exists_top
    rw [← ht]
    exact B.compact_elem t
  · intro k₁ k₂ hk₁ hk₂
    obtain ⟨i₁, rfl⟩ := B.exists_eq_of_isSmallCompact hk₁
    obtain ⟨i₂, rfl⟩ := B.exists_eq_of_isSmallCompact hk₂
    obtain ⟨k, hk⟩ := B.exists_inf i₁ i₂
    rw [← hk]
    exact B.compact_elem k
  · intro a
    exact ⟨B.coverIndex a, fun j ↦ B.elem (B.coverMap a j),
      fun j ↦ B.compact_elem (B.coverMap a j), B.cover_directed a, B.cover_eq a⟩

/-- Any spectral `SmallJoinFrame` carries a specified extensional small spectral basis whose
index type is `Shrink.{w} (SmallCompactOpens.{v, w} L)`. -/
noncomputable def extensionalSpectralBasisOfSpectral (L : Type v) [SmallJoinFrame.{v, w} L]
    [IsSmallSpectral.{v, w} L] : ExtensionalSpectralBasis.{v, w} L :=
  let sb := IsSmallSpectral.toSmallBasis (L := L)
  have hsm : Small.{w} (SmallCompactOpens.{v, w} L) := IsSmallSpectral.small_compactOpens
  let e := @equivShrink.{w} (SmallCompactOpens.{v, w} L) hsm
  { __ := sb.toSmallIntensionalBasis
    compact_elem := fun i ↦ (e.symm i).2
    exists_top := ⟨e ⟨⊤, IsSmallSpectral.compact_top⟩, by
      change ((e.symm (e ⟨⊤, IsSmallSpectral.compact_top⟩)).1) = ⊤
      simp [e]⟩
    exists_inf := fun i j ↦ by
      let k₁ := e.symm i
      let k₂ := e.symm j
      let k₁₂ : SmallCompactOpens.{v, w} L :=
        ⟨k₁.1 ⊓ k₂.1, IsSmallSpectral.compact_inf k₁.2 k₂.2⟩
      refine ⟨e k₁₂, ?_⟩
      change (e.symm (e k₁₂)).1 = (e.symm i).1 ⊓ (e.symm j).1
      simp [e, k₁₂, k₁, k₂]
    embedding := sb.embedding }

/-- Split support for intensional spectral bases: from `Nonempty (IntensionalSpectralBasis L)`,
we canonically construct a specified `ExtensionalSpectralBasis L` without applying choice to the
input witness. -/
noncomputable def splitSupportSpectralBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (h : Nonempty (IntensionalSpectralBasis.{v, w} L)) :
    ExtensionalSpectralBasis.{v, w} L :=
  let _ : IsSmallSpectral.{v, w} L := isSmallSpectral_of_intensional h
  extensionalSpectralBasisOfSpectral L

/-- Predicate asserting that `SmallCompactOpens L` is `Type w`-small and the canonical inclusion
`SmallCompactOpens L → L` with the `≤ a` covering family forms an extensional spectral basis. -/
def IsCanonicalCompactBasis (L : Type v) [SmallJoinFrame.{v, w} L] : Prop :=
  ∃ hsm : Small.{w} (SmallCompactOpens.{v, w} L),
    IsSmallCompact.{v, w} (⊤ : L) ∧
      (∀ k₁ k₂ : L, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
        IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
      (∀ a : L, a = famSup (fun j : @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
          (@small_subtype _ hsm _) ↦
        ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
          (@small_subtype _ hsm _)).symm j).1.1))

/-- Definitional formula for `IsCanonicalCompactBasis`. -/
lemma isCanonicalCompactBasis_def (L : Type v) [SmallJoinFrame.{v, w} L] :
    IsCanonicalCompactBasis.{v, w} L =
      (∃ hsm : Small.{w} (SmallCompactOpens.{v, w} L),
        IsSmallCompact.{v, w} (⊤ : L) ∧
          (∀ k₁ k₂ : L, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
            IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1))) := by
  rw [IsCanonicalCompactBasis]

/-- Characterization of `IsCanonicalCompactBasis`. -/
lemma isCanonicalCompactBasis_iff {L : Type v} [SmallJoinFrame.{v, w} L] :
    IsCanonicalCompactBasis.{v, w} L ↔
      ∃ hsm : Small.{w} (SmallCompactOpens.{v, w} L),
        IsSmallCompact.{v, w} (⊤ : L) ∧
          (∀ k₁ k₂ : L, IsSmallCompact.{v, w} k₁ → IsSmallCompact.{v, w} k₂ →
            IsSmallCompact.{v, w} (k₁ ⊓ k₂)) ∧
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1)) := by
  rw [isCanonicalCompactBasis_def]

/-- Helper extracting `IsSmallSpectral` from `IsCanonicalCompactBasis`. -/
lemma isSmallSpectral_of_isCanonicalCompactBasis {L : Type v} [SmallJoinFrame.{v, w} L]
    (h : IsCanonicalCompactBasis.{v, w} L) : IsSmallSpectral.{v, w} L := by
  obtain ⟨hsm, htop, hinf, hcov⟩ := isCanonicalCompactBasis_iff.mp h
  have hsmSub : ∀ a : L, Small.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} :=
    fun a ↦ @small_subtype _ hsm _
  refine ⟨htop, fun hk₁ hk₂ ↦ hinf _ _ hk₁ hk₂, fun a ↦ ?_, hsm⟩
  let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a)
  refine ⟨@Shrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a} (hsmSub a),
    fun j ↦ (eSub.symm j).1.1, fun j ↦ (eSub.symm j).1.2, ?_, ?_⟩
  · refine ⟨⟨eSub ⟨⟨⊥, isSmallCompact_bot⟩, bot_le⟩⟩, fun j₁ j₂ ↦ ?_⟩
    let k₁ := (eSub.symm j₁).1
    let k₂ := (eSub.symm j₂).1
    let k₁₂ : SmallCompactOpens.{v, w} L := ⟨k₁.1 ⊔ k₂.1, k₁.2.sup k₂.2⟩
    refine ⟨eSub ⟨k₁₂, sup_le (eSub.symm j₁).2 (eSub.symm j₂).2⟩, ?_, ?_⟩
    · simp [k₁₂, k₁]
    · simp [k₁₂, k₂]
  · exact hcov a

/-- Propositional equivalence between spectrality, unspecified intensional and extensional
spectral bases, and the canonical compact-open basis. -/
theorem isSmallSpectral_tfae (L : Type v) [SmallJoinFrame.{v, w} L] :
    List.TFAE
      [IsSmallSpectral.{v, w} L,
       Nonempty (IntensionalSpectralBasis.{v, w} L),
       Nonempty (ExtensionalSpectralBasis.{v, w} L),
       IsCanonicalCompactBasis.{v, w} L] := by
  tfae_have 1 → 3 := fun h ↦ ⟨@extensionalSpectralBasisOfSpectral L _ h⟩
  tfae_have 3 → 2 := fun ⟨B⟩ ↦ ⟨B.toIntensionalSpectralBasis⟩
  tfae_have 2 → 1 := isSmallSpectral_of_intensional
  tfae_have 1 → 4 := fun h ↦ by
    rw [isCanonicalCompactBasis_iff]
    refine ⟨h.small_compactOpens, h.compact_top, fun _ _ hk₁ hk₂ ↦ h.compact_inf hk₁ hk₂, ?_⟩
    intro a
    let eSub := @equivShrink.{w} {k : SmallCompactOpens.{v, w} L // k.1 ≤ a}
      (@small_subtype _ h.small_compactOpens _)
    refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun j ↦ (eSub.symm j).2)
    rw [IsSmallSpectral.le_iff_forall_compact]
    intro k hk hka
    exact SmallJoinFrame.le_famSup_of_le _ (eSub ⟨⟨k, hk⟩, hka⟩) (by simp [eSub])
  tfae_have 4 → 1 := isSmallSpectral_of_isCanonicalCompactBasis
  tfae_finish

/-- Specified basis maps connecting `IsSmallSpectral L`, `IntensionalSpectralBasis`, and
`ExtensionalSpectralBasis`. -/
noncomputable def spectralBasisSpecifiedEquiv (L : Type v) [SmallJoinFrame.{v, w} L] :
    (IsSmallSpectral.{v, w} L → ExtensionalSpectralBasis.{v, w} L) ×
      (ExtensionalSpectralBasis.{v, w} L → IntensionalSpectralBasis.{v, w} L) ×
      (Nonempty (IntensionalSpectralBasis.{v, w} L) → ExtensionalSpectralBasis.{v, w} L) ×
      PLift (IntensionalSpectralBasis.{v, w} L → IsSmallSpectral.{v, w} L) :=
  ⟨fun h ↦ @extensionalSpectralBasisOfSpectral L _ h,
   fun B ↦ B.toIntensionalSpectralBasis,
   splitSupportSpectralBasis,
   ⟨fun B ↦ isSmallSpectral_of_intensional ⟨B⟩⟩⟩

end Spectral

section Stone

/-- Being a Stone `SmallJoinFrame` is a proposition. -/
theorem subsingleton_isSmallStone (L : Type v) [SmallJoinFrame.{v, w} L] :
    Subsingleton (IsSmallStone.{v, w} L) :=
  inferInstance

/-- Every `SmallFrameHom` between Stone `SmallJoinFrame`s preserves clopens and is spectral. -/
theorem isSpectralMap_of_stone {K : Type v₁} {L : Type v₂}
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]
    [IsSmallStone.{v₁, w} K] [IsSmallStone.{v₂, w} L]
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    IsSpectralMap.{v₁, v₂, w} f := by
  rw [isSpectralMap_iff]
  intro k hk
  rw [IsSmallStone.isSmallCompact_iff_isSmallClopen] at hk ⊢
  exact hk.map f

/-- An intensional small basis of clopens on `L`: a `SmallIntensionalBasis.{v, w} L` whose
basic opens are all clopen (`IsSmallClopen`). -/
structure IntensionalClopenBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    SmallIntensionalBasis.{v, w} L where
  /-- Every basic open is clopen. -/
  clopen_elem : ∀ i : index, IsSmallClopen (elem i)

/-- An extensional small basis of clopens on `L`. -/
structure ExtensionalClopenBasis (L : Type v) [SmallJoinFrame.{v, w} L] extends
    IntensionalClopenBasis.{v, w} L where
  /-- Extensionality (embedding / injectivity) of `elem`. -/
  embedding : IsEmbedding elem

/-- Extensionalization of an `IntensionalClopenBasis` is an `ExtensionalClopenBasis`. -/
noncomputable def IntensionalClopenBasis.extensionalize {L : Type v} [SmallJoinFrame.{v, w} L]
    (B : IntensionalClopenBasis.{v, w} L) : ExtensionalClopenBasis.{v, w} L :=
  let img := Set.range B.elem
  have hsm : Small.{w} img := small_basisRange B.toSmallIntensionalBasis
  let e : @Shrink.{w} img hsm ≃ img := (@equivShrink.{w} img hsm).symm
  { index := @Shrink.{w} img hsm
    elem := fun x ↦ (e x).1
    coverIndex := B.coverIndex
    coverMap := fun a j ↦ e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩
    cover_directed := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_directed a
    cover_eq := fun a ↦ by
      have h : (fun j ↦ (e (e.symm ⟨B.elem (B.coverMap a j), ⟨B.coverMap a j, rfl⟩⟩)).1) =
          (fun j ↦ B.elem (B.coverMap a j)) := by
        ext j; simp [e]
      rw [h]
      exact B.cover_eq a
    clopen_elem := fun x ↦ by
      obtain ⟨i, hi⟩ := (e x).2
      rw [← hi]
      exact B.clopen_elem i
    embedding := isEmbedding_iff_injective.mpr fun x₁ x₂ hx ↦ e.injective (Subtype.ext hx) }

/-- If `L` is compact (`IsSmallCompactFrame L`) and has an unspecified small intensional basis of
clopens, then `L` is Stone (`IsSmallStone L`). -/
theorem isSmallStone_of_intensional {L : Type v} [SmallJoinFrame.{v, w} L]
    (hcomp : IsSmallCompactFrame.{v, w} L)
    (h : Nonempty (IntensionalClopenBasis.{v, w} L)) : IsSmallStone.{v, w} L := by
  obtain ⟨B⟩ := h
  have hsm_img : Small.{w} (Set.range B.elem) := small_basisRange B.toSmallIntensionalBasis
  let e : Set.range B.elem ≃ SmallClopens L :=
    { toFun := fun x ↦ ⟨x.1, by obtain ⟨i, hi⟩ := x.2; rw [← hi]; exact B.clopen_elem i⟩
      invFun := fun c ↦ ⟨c.1, by
        obtain ⟨i, hi⟩ := B.exists_eq_of_isSmallCompact (c.2.isSmallCompact hcomp)
        exact ⟨i, hi⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine ⟨hcomp, fun a ↦ ⟨B.coverIndex a, fun j ↦ B.elem (B.coverMap a j),
    fun j ↦ B.clopen_elem (B.coverMap a j), B.cover_directed a, B.cover_eq a⟩, ?_⟩
  exact @small_map _ _ hsm_img e.symm

/-- Construct a specified extensional small basis of clopens on any Stone `SmallJoinFrame`. -/
noncomputable def extensionalClopenBasisOfStone (L : Type v) [SmallJoinFrame.{v, w} L]
    [IsSmallStone.{v, w} L] : ExtensionalClopenBasis.{v, w} L :=
  let sb := @extensionalSpectralBasisOfSpectral L _ IsSmallStone.toIsSmallSpectral
  { __ := sb.toSmallIntensionalBasis
    clopen_elem := fun i ↦
      IsSmallStone.isSmallCompact_iff_isSmallClopen.mp (sb.compact_elem i)
    embedding := sb.embedding }

/-- Canonical clopen basis predicate: `L` is compact, `SmallClopens L` is `Type w`-small, and
every `a : L` is the join of the `Small.{w}` copy of clopens below `a`. -/
def IsCanonicalClopenBasis (L : Type v) [SmallJoinFrame.{v, w} L] : Prop :=
  IsSmallCompactFrame.{v, w} L ∧
    ∃ hsm : Small.{w} (SmallClopens L),
      (∀ a : L, a = famSup (fun j : @Shrink.{w} {c : SmallClopens L // c.1 ≤ a}
          (@small_subtype _ hsm _) ↦
        ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
          (@small_subtype _ hsm _)).symm j).1.1))

/-- Definitional formula for `IsCanonicalClopenBasis`. -/
lemma isCanonicalClopenBasis_def (L : Type v) [SmallJoinFrame.{v, w} L] :
    IsCanonicalClopenBasis.{v, w} L =
      (IsSmallCompactFrame.{v, w} L ∧
        ∃ hsm : Small.{w} (SmallClopens L),
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1))) := by
  rw [IsCanonicalClopenBasis]

/-- Characterization of `IsCanonicalClopenBasis`. -/
lemma isCanonicalClopenBasis_iff {L : Type v} [SmallJoinFrame.{v, w} L] :
    IsCanonicalClopenBasis.{v, w} L ↔
      IsSmallCompactFrame.{v, w} L ∧
        ∃ hsm : Small.{w} (SmallClopens L),
          (∀ a : L, a = famSup (fun j : @Shrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _) ↦
            ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
              (@small_subtype _ hsm _)).symm j).1.1)) := by
  rw [isCanonicalClopenBasis_def]

/-- Propositional equivalence between Stone locales, compact locales with unspecified intensional
or extensional clopen bases, and the canonical clopen basis. -/
theorem isSmallStone_tfae (L : Type v) [SmallJoinFrame.{v, w} L] :
    List.TFAE
      [IsSmallStone.{v, w} L,
       IsSmallCompactFrame.{v, w} L ∧ Nonempty (IntensionalClopenBasis.{v, w} L),
       IsSmallCompactFrame.{v, w} L ∧ Nonempty (ExtensionalClopenBasis.{v, w} L),
       IsCanonicalClopenBasis.{v, w} L] := by
  tfae_have 1 → 4 := fun h ↦ by
    rw [isCanonicalClopenBasis_iff]
    refine ⟨h.compact_top, h.small_clopens, fun a ↦ ?_⟩
    let eSub := @equivShrink.{w} {c : SmallClopens L // c.1 ≤ a}
      (@small_subtype _ h.small_clopens _)
    refine le_antisymm ?_ (SmallJoinFrame.famSup_le _ fun j ↦ (eSub.symm j).2)
    rw [IsSmallSpectral.le_iff_forall_compact (L := L)]
    intro k hk hka
    have hcl : IsSmallClopen k := IsSmallStone.isSmallCompact_iff_isSmallClopen.mp hk
    exact SmallJoinFrame.le_famSup_of_le _ (eSub ⟨⟨k, hcl⟩, hka⟩) (by simp [eSub])
  tfae_have 4 → 3 := fun h ↦ by
    obtain ⟨hcomp, hsm, hcov⟩ := isCanonicalClopenBasis_iff.mp h
    refine ⟨hcomp, ⟨?_⟩⟩
    have hsmSub : ∀ a : L, Small.{w} {c : SmallClopens L // c.1 ≤ a} :=
      fun a ↦ @small_subtype _ hsm _
    let e := @equivShrink.{w} (SmallClopens L) hsm
    exact {
      index := @Shrink.{w} (SmallClopens L) hsm
      elem := fun i ↦ (e.symm i).1
      coverIndex := fun a ↦ @Shrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)
      coverMap := fun a j ↦
        e ((@equivShrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)).symm j).1
      cover_directed := fun a ↦ by
        let eSub := @equivShrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)
        have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).1)).1) = fun j ↦ (eSub.symm j).1.1 := by
          ext j; simp [eSub]
        rw [hsimp]
        refine ⟨⟨eSub ⟨⟨⊥, isSmallClopen_bot⟩, bot_le⟩⟩, fun j₁ j₂ ↦ ?_⟩
        let c₁ := (eSub.symm j₁).1
        let c₂ := (eSub.symm j₂).1
        let c₁₂ : SmallClopens L := ⟨c₁.1 ⊔ c₂.1, c₁.2.sup c₂.2⟩
        refine ⟨eSub ⟨c₁₂, sup_le (eSub.symm j₁).2 (eSub.symm j₂).2⟩, ?_, ?_⟩
        · simp [c₁₂, c₁]
        · simp [c₁₂, c₂]
      cover_eq := fun a ↦ by
        let eSub := @equivShrink.{w} {c : SmallClopens L // c.1 ≤ a} (hsmSub a)
        have hsimp : (fun j ↦ (e.symm (e (eSub.symm j).1)).1) = fun j ↦ (eSub.symm j).1.1 := by
          ext j; simp [eSub]
        rw [hsimp]
        exact hcov a
      clopen_elem := fun i ↦ (e.symm i).2
      embedding := isEmbedding_iff_injective.mpr fun i₁ i₂ heq ↦
        e.symm.injective (Subtype.ext heq) }
  tfae_have 3 → 2 := fun ⟨hcomp, ⟨B⟩⟩ ↦ ⟨hcomp, ⟨B.toIntensionalClopenBasis⟩⟩
  tfae_have 2 → 1 := fun ⟨hcomp, hB⟩ ↦ isSmallStone_of_intensional hcomp hB
  tfae_finish

/-- Specified basis maps for Stone locales connecting `IsSmallStone L`,
`IntensionalClopenBasis`, and `ExtensionalClopenBasis`. -/
noncomputable def stoneBasisSpecifiedEquiv (L : Type v) [SmallJoinFrame.{v, w} L] :
    (IsSmallStone.{v, w} L → ExtensionalClopenBasis.{v, w} L) ×
      (ExtensionalClopenBasis.{v, w} L → IntensionalClopenBasis.{v, w} L) ×
      (IsSmallCompactFrame.{v, w} L → Nonempty (IntensionalClopenBasis.{v, w} L) →
        ExtensionalClopenBasis.{v, w} L) ×
      PLift (IsSmallCompactFrame.{v, w} L → IntensionalClopenBasis.{v, w} L →
        IsSmallStone.{v, w} L) :=
  ⟨fun h ↦ @extensionalClopenBasisOfStone L _ h,
   fun B ↦ B.toIntensionalClopenBasis,
   fun hcomp hB ↦ @extensionalClopenBasisOfStone L _
     (isSmallStone_of_intensional hcomp hB),
   ⟨fun hcomp B ↦ isSmallStone_of_intensional hcomp ⟨B⟩⟩⟩

end Stone

end Papers.arxiv_2402_03134

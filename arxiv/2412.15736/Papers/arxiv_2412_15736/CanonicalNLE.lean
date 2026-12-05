module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "Distribution-Free
   Normal Modal Logics", arXiv:2412.15736 (v1), https://arxiv.org/abs/2412.15736v1, DOI:
   https://doi.org/10.3390/logics3020003. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15736.Frames
public import Mathlib.Order.PFilter
public import Mathlib.Order.Ideal
public import Mathlib.Order.PrimeIdeal

import Mathlib.Order.PrimeSeparator

/-!
# Canonical Polarity Frames and Normal Lattice Expansion Canonical Extensions

Canonical polarity frames of bounded lattices, the representation embedding `ζ₁`, density and
compactness of the canonical extension, canonical sorted relations and point operators,
smoothness, and canonical extensions of normal lattice expansions from Chrysafis Hartonas,
*Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`), together with prime-filter
separation for distributive lattices.

## Main definitions and results

* `canonicalPolarityFrame`: the canonical polarity frame `(Filt(L), Idl(L), I)` of a bounded
  lattice `L`, its Galois relation, preorders, and separation.
* `memSortCarrier`, `principalSort`: uniform sorted membership and principal filters/ideals.
* `zeta₁`, `zetaDual`: bounded lattice representation embeddings into stable and co-stable sets,
  clopenness, closed/open characterizations, and `canonicalPolarityFrame_isCanonicalExtension`.
* `canonicalRel`, `canonicalPtOp`, `canonicalRel_isSmooth`, `canonicalNLEFrame`: canonical sorted
  frame relations and point operators of a normal lattice expansion `L`.
* `singleSortedOp_canonicalRel_eq_naryCanonicalExt`, `realizing_distribution_types`: the full
  complex algebra of the canonical frame is a canonical extension of the normal lattice expansion
  whose operators are the `σ`/`π`-extensions according to output polarity.
* `exists_prime_pfilter_disjoint`: Birkhoff–Stone prime-filter separation for distributive
  lattices.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u w

/-! ### Canonical polarity frame and sorted membership -/

section CanonicalPolarity
variable (L : Type u) [Lattice L] [BoundedOrder L]

/-- The canonical polarity frame `(Filt(L), Idl(L), I)` of a bounded lattice `L`, where `x I y`
holds iff the filter `x` and ideal `y` are disjoint. -/
abbrev canonicalPolarityFrame : PolarityFrame.{u} where
  Z₁ := Order.PFilter L
  ZDual := Order.Ideal L
  nonempty₁ := ⟨Order.PFilter.principal ⊤⟩
  nonemptyDual := ⟨Order.Ideal.principal ⊥⟩
  I x y := Disjoint (x : Set L) (y : Set L)

/-- In the canonical polarity frame, `x ⊥ y` holds iff `x` and `y` have nonempty intersection. -/
theorem canonicalPolarityFrame_upv_iff (x : Order.PFilter L) (y : Order.Ideal L) :
    (canonicalPolarityFrame L).upv x y ↔ ∃ a : L, a ∈ x ∧ a ∈ y := by
  rw [PolarityFrame.upv_iff]
  exact Set.not_disjoint_iff

/-- On filters, the canonical polarity frame preorder coincides with filter inclusion. -/
@[simp] theorem canonicalPolarityFrame_le₁_iff (x z : Order.PFilter L) :
    (canonicalPolarityFrame L).le₁ x z ↔ x ≤ z := by
  rw [PolarityFrame.le₁_iff]
  refine ⟨fun h a ha => ?_, fun h y hy => ?_⟩
  · have hx : (canonicalPolarityFrame L).upv x (Order.Ideal.principal a) :=
      (canonicalPolarityFrame_upv_iff L x _).mpr ⟨a, ha, Order.Ideal.mem_principal_self⟩
    obtain ⟨b, hbz, hba⟩ := (canonicalPolarityFrame_upv_iff L z _).mp (h _ hx)
    exact Order.PFilter.mem_of_le hba hbz
  · obtain ⟨a, hax, hay⟩ := (canonicalPolarityFrame_upv_iff L x y).mp hy
    exact (canonicalPolarityFrame_upv_iff L z y).mpr ⟨a, h hax, hay⟩

/-- On ideals, the canonical polarity frame preorder coincides with ideal inclusion. -/
@[simp] theorem canonicalPolarityFrame_leDual_iff (y v : Order.Ideal L) :
    (canonicalPolarityFrame L).leDual y v ↔ y ≤ v := by
  rw [PolarityFrame.leDual_iff]
  refine ⟨fun h a ha => ?_, fun h x hx => ?_⟩
  · have hy : (canonicalPolarityFrame L).upv (Order.PFilter.principal a) y :=
      (canonicalPolarityFrame_upv_iff L _ y).mpr ⟨a, Order.PFilter.mem_principal.mpr le_rfl, ha⟩
    obtain ⟨b, hab, hbv⟩ := (canonicalPolarityFrame_upv_iff L _ v).mp (h _ hy)
    exact v.lower hab hbv
  · obtain ⟨a, hax, hay⟩ := (canonicalPolarityFrame_upv_iff L x y).mp hx
    exact (canonicalPolarityFrame_upv_iff L x v).mpr ⟨a, hax, h hay⟩

/-- The canonical polarity frame of any bounded lattice is separated. -/
theorem canonicalPolarityFrame_isSeparated : (canonicalPolarityFrame L).IsSeparated := by
  rw [PolarityFrame.isSeparated_iff]
  exact ⟨fun x z h₁ h₂ => le_antisymm ((canonicalPolarityFrame_le₁_iff L x z).mp h₁)
      ((canonicalPolarityFrame_le₁_iff L z x).mp h₂),
    fun y v h₁ h₂ => le_antisymm ((canonicalPolarityFrame_leDual_iff L y v).mp h₁)
      ((canonicalPolarityFrame_leDual_iff L v y).mp h₂)⟩

end CanonicalPolarity

section SortedMembership
variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- Uniform sorted membership: `a ∈ x` for a filter `x` (`.one`) and `a ∈ y` for an ideal `y`
(`.dual`). -/
def memSortCarrier : (s : SortSign) → L → (canonicalPolarityFrame L).SortCarrier s → Prop
  | .one, a, x => a ∈ x
  | .dual, a, y => a ∈ y

theorem memSortCarrier_def (s : SortSign) :
    memSortCarrier (L := L) s = match s with
      | .one => fun a x => a ∈ x
      | .dual => fun a y => a ∈ y := by
  cases s <;> funext a u <;> simp only [memSortCarrier]

@[simp] theorem memSortCarrier_one (a : L) (x : Order.PFilter L) :
    memSortCarrier .one a x ↔ a ∈ x := by
  simp only [memSortCarrier]

@[simp] theorem memSortCarrier_dual (a : L) (y : Order.Ideal L) :
    memSortCarrier .dual a y ↔ a ∈ y := by
  simp only [memSortCarrier]

/-- Filters are upward closed and ideals are downward closed: `memSortCarrier s` is monotone in
the signed order `s.le`. -/
theorem memSortCarrier_of_le {s : SortSign} {a b : L}
    {u : (canonicalPolarityFrame L).SortCarrier s}
    (hab : s.le a b) (ha : memSortCarrier s a u) : memSortCarrier s b u := by
  cases s
  · exact Order.PFilter.mem_of_le hab ((memSortCarrier_one a u).mp ha)
  · exact u.lower hab ((memSortCarrier_dual a u).mp ha)

/-- Filters are closed under meets and ideals under joins (`s.flip.join`). -/
@[simp] theorem memSortCarrier_flip_join_iff (s : SortSign) (a b : L)
    (u : (canonicalPolarityFrame L).SortCarrier s) :
    memSortCarrier s (s.flip.join a b) u ↔ memSortCarrier s a u ∧ memSortCarrier s b u := by
  cases s
  · simpa only [SortSign.flip_one, SortSign.join_dual, memSortCarrier_one] using
      (Order.PFilter.inf_mem_iff (F := u) (x := a) (y := b))
  · simpa only [SortSign.flip_dual, SortSign.join_one, memSortCarrier_dual] using
      (Order.Ideal.sup_mem_iff (I := u) (x := a) (y := b))

/-- Every filter contains `⊤` and every ideal contains `⊥` (`s.flip.zero`). -/
@[simp] theorem memSortCarrier_flip_zero (s : SortSign)
    (u : (canonicalPolarityFrame L).SortCarrier s) :
    memSortCarrier s s.flip.zero u := by
  cases s
  · exact (memSortCarrier_one ⊤ u).mpr Order.PFilter.top_mem
  · exact (memSortCarrier_dual ⊥ u).mpr (Order.Ideal.bot_mem u)

theorem exists_memSortCarrier (s : SortSign) (u : (canonicalPolarityFrame L).SortCarrier s) :
    ∃ a : L, memSortCarrier s a u :=
  ⟨s.flip.zero, memSortCarrier_flip_zero s u⟩

/-- Sorted principal filter or ideal generated by `a : L`. -/
def principalSort : (s : SortSign) → L → (canonicalPolarityFrame L).SortCarrier s
  | .one, a => Order.PFilter.principal a
  | .dual, a => Order.Ideal.principal a

@[simp] theorem principalSort_one (a : L) :
    principalSort .one a = Order.PFilter.principal a := by
  simp only [principalSort]

@[simp] theorem principalSort_dual (a : L) :
    principalSort .dual a = Order.Ideal.principal a := by
  simp only [principalSort]

@[simp] theorem memSortCarrier_principalSort_iff (s : SortSign) (a b : L) :
    memSortCarrier s b (principalSort s a) ↔ s.le a b := by
  cases s
  · simp [Order.PFilter.mem_principal]
  · simp [Order.Ideal.mem_principal]

/-- The sorted frame preorder in `canonicalPolarityFrame L` is pointwise inclusion. -/
theorem canonicalPolarityFrame_sortLe_iff (s : SortSign)
    (u w : (canonicalPolarityFrame L).SortCarrier s) :
    (canonicalPolarityFrame L).sortLe s u w ↔
      ∀ a : L, memSortCarrier s a u → memSortCarrier s a w := by
  cases s
  · simp only [PolarityFrame.sortLe_one, canonicalPolarityFrame_le₁_iff, memSortCarrier_one]
    rfl
  · simp only [PolarityFrame.sortLe_dual, canonicalPolarityFrame_leDual_iff, memSortCarrier_dual]
    rfl

@[simp] theorem canonicalPolarityFrame_principalSort_sortLe_iff (s : SortSign) (a : L)
    (u : (canonicalPolarityFrame L).SortCarrier s) :
    (canonicalPolarityFrame L).sortLe s (principalSort s a) u ↔ memSortCarrier s a u := by
  cases s
  · simp [Order.PFilter.principal_le_iff]
  · simp [Order.Ideal.principal_le_iff]

/-- The sorted Galois relation in `canonicalPolarityFrame L` is nonempty intersection. -/
theorem canonicalPolarityFrame_sortRel_iff (s : SortSign)
    (u : (canonicalPolarityFrame L).SortCarrier s)
    (v : (canonicalPolarityFrame L).SortCarrier s.flip) :
    (canonicalPolarityFrame L).sortRel s u v ↔
      ∃ a : L, memSortCarrier s a u ∧ memSortCarrier s.flip a v := by
  cases s
  · exact (canonicalPolarityFrame_upv_iff L u v).trans
      (exists_congr fun a => and_congr (memSortCarrier_one a u).symm
        (memSortCarrier_dual a v).symm)
  · exact (canonicalPolarityFrame_upv_iff L v u).trans
      (exists_congr fun a => and_comm.trans
        (and_congr (memSortCarrier_dual a u).symm (memSortCarrier_one a v).symm))

/-- Sorted membership as Galois relation with the dual principal point. -/
theorem memSortCarrier_iff_sortRel_principalSort (s : SortSign) (a : L)
    (u : (canonicalPolarityFrame L).SortCarrier s) :
    memSortCarrier s a u ↔
      (canonicalPolarityFrame L).sortRel s u (principalSort s.flip a) := by
  rw [canonicalPolarityFrame_sortRel_iff]
  refine ⟨fun ha => ⟨a, ha, (memSortCarrier_principalSort_iff s.flip a a).mpr (s.flip.le_refl a)⟩,
    fun ⟨b, hbu, hba⟩ => ?_⟩
  have hle : s.le b a := (SortSign.le_flip s a b).mp
    ((memSortCarrier_principalSort_iff s.flip a b).mp hba)
  exact memSortCarrier_of_le hle hbu

private structure IsSortCarrier (s : SortSign) (S : Set L) : Prop where
  zero_mem : s.flip.zero ∈ S
  closed : ∀ {a b : L}, s.le a b → a ∈ S → b ∈ S
  join_mem : ∀ {a b : L}, a ∈ S → b ∈ S → s.flip.join a b ∈ S

/-- Build a filter (`.one`) or ideal (`.dual`) from a carrier set satisfying `IsSortCarrier`. -/
private def mkSortCarrier :
    (s : SortSign) → (S : Set L) → IsSortCarrier s S →
    (canonicalPolarityFrame L).SortCarrier s
  | .one, S, h =>
      Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := S) ⟨⊤, h.zero_mem⟩
          (fun a ha b hb => ⟨a ⊓ b, h.join_mem ha hb, inf_le_left, inf_le_right⟩)
          (fun hab ha => h.closed hab ha)
  | .dual, S, h =>
      Order.IsIdeal.toIdeal (I := S)
        { IsLowerSet := fun _ _ hab ha => h.closed hab ha
          Nonempty := ⟨⊥, h.zero_mem⟩
          Directed := fun a ha b hb => ⟨a ⊔ b, h.join_mem ha hb, le_sup_left, le_sup_right⟩ }

private theorem mem_mkSortCarrier_iff (s : SortSign) (S : Set L) (h : IsSortCarrier s S) (e : L) :
    memSortCarrier s e (mkSortCarrier s S h) ↔ e ∈ S := by
  cases s <;> simp only [mkSortCarrier, memSortCarrier] <;> rfl

end SortedMembership

/-! ### Representation embeddings and bounded-lattice canonical extension -/

section Representation
variable (L : Type u) [Lattice L] [BoundedOrder L]

private theorem mem_extent_gamma₁_principal_iff (a : L) (x : Order.PFilter L) :
    x ∈ ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a)).extent ↔ a ∈ x := by
  rw [PolarityFrame.mem_gamma₁_iff, canonicalPolarityFrame_le₁_iff,
    Order.PFilter.principal_le_iff]

private theorem mem_intent_gamma₁_principal_iff (a : L) (y : Order.Ideal L) :
    y ∈ ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a)).intent ↔ a ∈ y := by
  rw [PolarityFrame.mem_intent_gamma₁_iff, canonicalPolarityFrame_upv_iff]
  refine ⟨fun ⟨b, hab, hby⟩ => y.lower hab hby,
    fun hay => ⟨a, Order.PFilter.mem_principal.mpr le_rfl, hay⟩⟩

/-- Representation embedding `ζ₁ : L ↪ 𝒢(Filt(L))` sending `a` to the clopen stable set
`X_a = Γ(x_a) = {x ∈ Filt(L) | a ∈ x}`. -/
def zeta₁ : BoundedLatticeEmb L (StableSet (canonicalPolarityFrame L)) where
  toFun a := (canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a)
  inj' a b h := by
    have h1 := (PolarityFrame.gamma₁_le_gamma₁_iff _ _ _).mp h.le
    have h2 := (PolarityFrame.gamma₁_le_gamma₁_iff _ _ _).mp h.ge
    rw [canonicalPolarityFrame_le₁_iff, Order.PFilter.principal_le_principal_iff] at h1 h2
    exact le_antisymm h1 h2
  map_rel_iff' := by
    intro a b
    change (canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a) ≤
      (canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal b) ↔ a ≤ b
    rw [PolarityFrame.gamma₁_le_gamma₁_iff, canonicalPolarityFrame_le₁_iff,
      Order.PFilter.principal_le_principal_iff]
  map_sup' a b := Concept.ext' <| Set.ext fun y => by
    change y ∈ ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal (a ⊔ b))).intent ↔
      y ∈ (((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a)) ⊔
        ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal b))).intent
    rw [Concept.intent_sup, Set.mem_inter_iff, mem_intent_gamma₁_principal_iff,
      mem_intent_gamma₁_principal_iff, mem_intent_gamma₁_principal_iff, Order.Ideal.sup_mem_iff]
  map_inf' a b := Concept.ext <| Set.ext fun x => by
    change x ∈ ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal (a ⊓ b))).extent ↔
      x ∈ (((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a)) ⊓
        ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal b))).extent
    rw [Concept.extent_inf, Set.mem_inter_iff, mem_extent_gamma₁_principal_iff,
      mem_extent_gamma₁_principal_iff, mem_extent_gamma₁_principal_iff, Order.PFilter.inf_mem_iff]
  map_bot' := Concept.ext' <| Set.ext fun y => by
    change y ∈ ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal ⊥)).intent ↔
      y ∈ (⊥ : StableSet (canonicalPolarityFrame L)).intent
    rw [mem_intent_gamma₁_principal_iff, Concept.intent_bot]
    exact iff_of_true (Order.Ideal.bot_mem y) trivial
  map_top' := Concept.ext <| Set.ext fun x => by
    change x ∈ ((canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal ⊤)).extent ↔
      x ∈ (⊤ : StableSet (canonicalPolarityFrame L)).extent
    rw [mem_extent_gamma₁_principal_iff, Concept.extent_top]
    exact iff_of_true Order.PFilter.top_mem trivial

theorem zeta₁_apply (a : L) :
    zeta₁ L a = (canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a) := by
  simp only [zeta₁]; rfl

theorem zeta₁_def :
    (zeta₁ L : L → StableSet (canonicalPolarityFrame L)) =
      fun a => (canonicalPolarityFrame L).gamma₁ (Order.PFilter.principal a) :=
  funext fun a => zeta₁_apply L a

@[simp] theorem mem_extent_zeta₁_iff (a : L) (x : Order.PFilter L) :
    x ∈ (zeta₁ L a).extent ↔ a ∈ x := by
  rw [zeta₁_apply]; exact mem_extent_gamma₁_principal_iff L a x

@[simp] theorem mem_intent_zeta₁_iff (a : L) (y : Order.Ideal L) :
    y ∈ (zeta₁ L a).intent ↔ a ∈ y := by
  rw [zeta₁_apply]; exact mem_intent_gamma₁_principal_iff L a y

/-- Every represented element `ζ₁(a) = X_a` is also the principal open stable set `{y_a}'`. -/
theorem zeta₁_eq_open₁ (a : L) :
    zeta₁ L a = (canonicalPolarityFrame L).open₁ (Order.Ideal.principal a) :=
  Concept.ext <| Set.ext fun x => by
    rw [mem_extent_zeta₁_iff, PolarityFrame.mem_open₁_iff, canonicalPolarityFrame_upv_iff]
    exact ⟨fun ha => ⟨a, ha, Order.Ideal.mem_principal_self⟩,
      fun ⟨b, hbx, hba⟩ => Order.PFilter.mem_of_le hba hbx⟩

/-- Every represented element `ζ₁(a)` is clopen in `𝒢(Filt(L))`. -/
theorem isClopen₁_zeta₁ (a : L) : (canonicalPolarityFrame L).IsClopen₁ (zeta₁ L a) := by
  rw [PolarityFrame.isClopen₁_iff]
  exact ⟨⟨Order.PFilter.principal a, zeta₁_apply L a⟩,
    ⟨Order.Ideal.principal a, zeta₁_eq_open₁ L a⟩⟩

/-- Dual representation map `ζ_∂ : L → 𝒢(Idl(L))` sending `a` to `Y^a = Γ(y_a)`. -/
def zetaDual (a : L) : CostableSet (canonicalPolarityFrame L) :=
  (canonicalPolarityFrame L).gammaDual (Order.Ideal.principal a)

theorem zetaDual_apply (a : L) :
    zetaDual L a = (canonicalPolarityFrame L).gammaDual (Order.Ideal.principal a) := by
  simp only [zetaDual]

theorem zetaDual_def :
    zetaDual L = fun a => (canonicalPolarityFrame L).gammaDual (Order.Ideal.principal a) :=
  funext fun a => zetaDual_apply L a

theorem zetaDual_eq_swap_zeta₁ (a : L) : zetaDual L a = (zeta₁ L a).swap := by
  rw [zeta₁_eq_open₁, PolarityFrame.swap_open₁, zetaDual_apply]

@[simp] theorem mem_extent_zetaDual_iff (a : L) (y : Order.Ideal L) :
    y ∈ (zetaDual L a).extent ↔ a ∈ y := by
  rw [zetaDual_eq_swap_zeta₁, Concept.extent_swap, mem_intent_zeta₁_iff]

@[simp] theorem mem_intent_zetaDual_iff (a : L) (x : Order.PFilter L) :
    x ∈ (zetaDual L a).intent ↔ a ∈ x := by
  rw [zetaDual_eq_swap_zeta₁, Concept.intent_swap, mem_extent_zeta₁_iff]

theorem isClopenDual_zetaDual (a : L) :
    (canonicalPolarityFrame L).IsClopenDual (zetaDual L a) := by
  rw [PolarityFrame.isClopenDual_iff]
  exact ⟨⟨Order.Ideal.principal a, zetaDual_apply L a⟩,
    ⟨Order.PFilter.principal a, by
      rw [zetaDual_eq_swap_zeta₁, zeta₁_apply, PolarityFrame.swap_gamma₁]⟩⟩

/-- Sorted view of `ζ₁(a)`: `Γ(principalSort s a)` in `SortConcept s`. -/
theorem toSortConcept_zeta₁ (s : SortSign) (a : L) :
    (canonicalPolarityFrame L).toSortConcept s (zeta₁ L a) =
      (canonicalPolarityFrame L).gammaSort s (principalSort s a) := by
  cases s
  · rw [PolarityFrame.toSortConcept_one, PolarityFrame.gammaSort_one, principalSort_one,
      zeta₁_apply]
  · rw [PolarityFrame.toSortConcept_dual, PolarityFrame.gammaSort_dual, principalSort_dual,
      ← zetaDual_eq_swap_zeta₁, zetaDual_apply]

@[simp] theorem mem_extent_toSortConcept_zeta₁_iff (s : SortSign) (a : L)
    (u : (canonicalPolarityFrame L).SortCarrier s) :
    u ∈ ((canonicalPolarityFrame L).toSortConcept s (zeta₁ L a)).extent ↔
      memSortCarrier s a u := by
  rw [toSortConcept_zeta₁, PolarityFrame.mem_gammaSort_iff,
    canonicalPolarityFrame_principalSort_sortLe_iff]

/-- Every principal closed element `Γ x` is the meet of `{ζ₁(a) | a ∈ x}`. -/
theorem gamma₁_eq_biInf_zeta₁ (x : Order.PFilter L) :
    (canonicalPolarityFrame L).gamma₁ x = ⨅ a ∈ (x : Set L), zeta₁ L a :=
  Concept.ext <| Set.ext fun (z : Order.PFilter L) => by
    rw [PolarityFrame.mem_gamma₁_iff, canonicalPolarityFrame_le₁_iff, Concept.extent_iInf]
    simp only [Set.mem_iInter, Concept.extent_iInf]
    exact forall₂_congr fun a _ => (mem_extent_zeta₁_iff L a z).symm

/-- Every principal open element `{y}'` is the join of `{ζ₁(a) | a ∈ y}`. -/
theorem open₁_eq_biSup_zeta₁ (y : Order.Ideal L) :
    (canonicalPolarityFrame L).open₁ y = ⨆ a ∈ (y : Set L), zeta₁ L a :=
  Concept.ext' <| Set.ext fun (v : Order.Ideal L) => by
    rw [PolarityFrame.mem_intent_open₁_iff, canonicalPolarityFrame_leDual_iff,
      Concept.intent_iSup]
    simp only [Set.mem_iInter, Concept.intent_iSup]
    exact forall₂_congr fun a _ => (mem_intent_zeta₁_iff L a v).symm

/-- The closed elements of `𝒢(Filt(L))` are precisely the principal closed elements `Γ x`. -/
theorem closedElems_zeta₁_eq_range_gamma₁ :
    ClosedElems (zeta₁ L) = Set.range (canonicalPolarityFrame L).gamma₁ := by
  ext k
  rw [mem_closedElems_iff, Set.mem_range]
  refine ⟨fun ⟨S, hk⟩ => ?_, fun ⟨x, hx⟩ => hx ▸ ⟨(x : Set L), gamma₁_eq_biInf_zeta₁ L x⟩⟩
  let x : Order.PFilter L := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {a : L | k ≤ zeta₁ L a})
    ⟨⊤, by simp⟩
    (fun a ha b hb => ⟨a ⊓ b, by
      change k ≤ zeta₁ L (a ⊓ b); rw [BoundedLatticeEmb.map_inf]; exact le_inf ha hb,
      inf_le_left, inf_le_right⟩)
    (fun hab ha => le_trans ha ((zeta₁ L).monotone hab))
  refine ⟨x, le_antisymm ?_ ?_⟩
  · rw [gamma₁_eq_biInf_zeta₁, hk]
    refine le_iInf₂ fun a ha => iInf₂_le a ?_
    change k ≤ zeta₁ L a
    rw [hk]
    exact iInf₂_le a ha
  · rw [gamma₁_eq_biInf_zeta₁]
    exact le_iInf₂ fun a ha => ha

/-- The open elements of `𝒢(Filt(L))` are precisely the principal open elements `{y}'`. -/
theorem openElems_zeta₁_eq_range_open₁ :
    OpenElems (zeta₁ L) = Set.range (canonicalPolarityFrame L).open₁ := by
  ext o
  rw [mem_openElems_iff, Set.mem_range]
  refine ⟨fun ⟨S, ho⟩ => ?_, fun ⟨y, hy⟩ => hy ▸ ⟨(y : Set L), open₁_eq_biSup_zeta₁ L y⟩⟩
  let y : Order.Ideal L := Order.IsIdeal.toIdeal (I := {a : L | zeta₁ L a ≤ o})
    { IsLowerSet := fun a b hba ha => le_trans ((zeta₁ L).monotone hba) ha
      Nonempty := ⟨⊥, by simp⟩
      Directed := fun a ha b hb => ⟨a ⊔ b, by
        change zeta₁ L (a ⊔ b) ≤ o; rw [BoundedLatticeEmb.map_sup]; exact sup_le ha hb,
        le_sup_left, le_sup_right⟩ }
  refine ⟨y, le_antisymm ?_ ?_⟩
  · rw [open₁_eq_biSup_zeta₁]
    exact iSup₂_le fun a ha => ha
  · rw [open₁_eq_biSup_zeta₁, ho]
    refine iSup₂_le fun a ha => le_iSup₂_of_le a ?_ le_rfl
    change zeta₁ L a ≤ o
    rw [ho]
    exact le_iSup₂_of_le a ha le_rfl

/-- Characterization of signed-closed elements of `ζ₁` via `ofSortConcept` and `gammaSort`. -/
theorem signedClosed_zeta₁_iff (s : SortSign) (A : StableSet (canonicalPolarityFrame L)) :
    A ∈ SignedClosed (zeta₁ L) s ↔
      ∃ u : (canonicalPolarityFrame L).SortCarrier s,
        A = (canonicalPolarityFrame L).ofSortConcept s
          ((canonicalPolarityFrame L).gammaSort s u) := by
  cases s
  · rw [signedClosed_one, closedElems_zeta₁_eq_range_gamma₁]
    simp only [Set.mem_range, PolarityFrame.gammaSort_one, PolarityFrame.ofSortConcept_one,
      eq_comm]
  · rw [signedClosed_dual, openElems_zeta₁_eq_range_open₁]
    simp only [Set.mem_range, eq_comm]
    exact exists_congr fun (y : Order.Ideal L) => by
      rw [PolarityFrame.gammaSort_dual, PolarityFrame.ofSortConcept_dual,
        PolarityFrame.swap_gammaDual]

theorem signed_le_ofSortConcept_gammaSort_iff (s : SortSign)
    (u : (canonicalPolarityFrame L).SortCarrier s) (A : StableSet (canonicalPolarityFrame L)) :
    s.le ((canonicalPolarityFrame L).ofSortConcept s
      ((canonicalPolarityFrame L).gammaSort s u)) A ↔
        u ∈ ((canonicalPolarityFrame L).toSortConcept s A).extent := by
  rw [← PolarityFrame.toSortConcept_le_iff, PolarityFrame.toSortConcept_ofSortConcept,
    PolarityFrame.gammaSort_le_iff]

theorem signed_le_ofSortConcept_gammaSort_zeta₁_iff (s : SortSign)
    (u : (canonicalPolarityFrame L).SortCarrier s) (a : L) :
    s.le ((canonicalPolarityFrame L).ofSortConcept s
      ((canonicalPolarityFrame L).gammaSort s u)) (zeta₁ L a) ↔ memSortCarrier s a u := by
  rw [signed_le_ofSortConcept_gammaSort_iff, mem_extent_toSortConcept_zeta₁_iff]

/-- The full complex algebra `(𝒢(Filt(L)), ζ₁)` of the canonical polarity frame is a canonical
extension of the bounded lattice `L` (in the sense of Gehrke–Harding). -/
theorem canonicalPolarityFrame_isCanonicalExtension : IsCanonicalExtension (zeta₁ L) where
  dense_join A := by
    apply le_antisymm
    · conv_lhs => rw [(canonicalPolarityFrame L).eq_biSup_gamma₁ A]
      refine iSup₂_le fun x hx => le_iSup₂_of_le ((canonicalPolarityFrame L).gamma₁ x) ?_ le_rfl
      exact ⟨(closedElems_zeta₁_eq_range_gamma₁ L).symm ▸ ⟨x, rfl⟩,
        (PolarityFrame.gamma₁_le_iff _ x A).mpr hx⟩
    · exact iSup₂_le fun _ hk => hk.2
  dense_meet A := by
    apply le_antisymm
    · exact le_iInf₂ fun _ ho => ho.2
    · conv_rhs => rw [(canonicalPolarityFrame L).eq_biInf_open₁ A]
      refine le_iInf₂ fun y hy => iInf₂_le_of_le ((canonicalPolarityFrame L).open₁ y) ?_ le_rfl
      exact ⟨(openElems_zeta₁_eq_range_open₁ L).symm ▸ ⟨y, rfl⟩,
        (PolarityFrame.le_open₁_iff _ A y).mpr hy⟩
  compact A B hA hB hle := by
    classical
    let FS : Set L := {c : L | ∃ A₁ : Finset (StableSet (canonicalPolarityFrame L)),
      (↑A₁ : Set _) ⊆ A ∧ A₁.inf id ≤ zeta₁ L c}
    let F : Order.PFilter L := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def (F := FS)
      ⟨⊤, ∅, by simp, by simp⟩
      (fun c₁ ⟨A₁, hA₁, hc₁⟩ c₂ ⟨A₂, hA₂, hc₂⟩ =>
        ⟨c₁ ⊓ c₂, ⟨A₁ ∪ A₂, by rw [Finset.coe_union]; exact Set.union_subset hA₁ hA₂, by
          rw [Finset.inf_union, BoundedLatticeEmb.map_inf]; exact inf_le_inf hc₁ hc₂⟩,
          inf_le_left, inf_le_right⟩)
      (fun hcd ⟨A₁, hA₁, hc⟩ => ⟨A₁, hA₁, le_trans hc ((zeta₁ L).monotone hcd)⟩)
    let IS : Set L := {d : L | ∃ B₁ : Finset (StableSet (canonicalPolarityFrame L)),
      (↑B₁ : Set _) ⊆ B ∧ zeta₁ L d ≤ B₁.sup id}
    let I : Order.Ideal L := Order.IsIdeal.toIdeal (I := IS)
      { IsLowerSet := fun _ _ hcd ⟨B₁, hB₁, hd⟩ =>
          ⟨B₁, hB₁, le_trans ((zeta₁ L).monotone hcd) hd⟩
        Nonempty := ⟨⊥, ∅, by simp, by simp⟩
        Directed := fun d₁ ⟨B₁, hB₁, hd₁⟩ d₂ ⟨B₂, hB₂, hd₂⟩ =>
          ⟨d₁ ⊔ d₂, ⟨B₁ ∪ B₂, by rw [Finset.coe_union]; exact Set.union_subset hB₁ hB₂, by
            rw [Finset.sup_union, BoundedLatticeEmb.map_sup]; exact sup_le_sup hd₁ hd₂⟩,
            le_sup_left, le_sup_right⟩ }
    have hF_mem : F ∈ (sInf A).extent := by
      rw [Concept.extent_sInf, Set.mem_iInter₂]
      intro k hk
      have hk_range : k ∈ Set.range (canonicalPolarityFrame L).gamma₁ :=
        closedElems_zeta₁_eq_range_gamma₁ L ▸ hA hk
      obtain ⟨x, rfl⟩ := hk_range
      rw [PolarityFrame.mem_gamma₁_iff, canonicalPolarityFrame_le₁_iff]
      intro a hax
      refine ⟨{(canonicalPolarityFrame L).gamma₁ x}, by simpa using hk, ?_⟩
      simp only [Finset.inf_singleton, id_eq]
      rw [gamma₁_eq_biInf_zeta₁]
      exact iInf₂_le a hax
    have hI_mem : I ∈ (sSup B).intent := by
      rw [Concept.intent_sSup, Set.mem_iInter₂]
      intro o ho
      have ho_range : o ∈ Set.range (canonicalPolarityFrame L).open₁ :=
        openElems_zeta₁_eq_range_open₁ L ▸ hB ho
      obtain ⟨y, rfl⟩ := ho_range
      rw [PolarityFrame.mem_intent_open₁_iff, canonicalPolarityFrame_leDual_iff]
      intro b hby
      refine ⟨{(canonicalPolarityFrame L).open₁ y}, by simpa using ho, ?_⟩
      simp only [Finset.sup_singleton, id_eq]
      rw [open₁_eq_biSup_zeta₁]
      exact le_iSup₂_of_le b hby le_rfl
    have hupv : (canonicalPolarityFrame L).upv F I :=
      Concept.rel_extent_intent (Concept.extent_subset_extent_iff.mpr hle hF_mem) hI_mem
    obtain ⟨c, ⟨A₁, hA₁, hcF⟩, ⟨B₁, hB₁, hcI⟩⟩ :=
      (canonicalPolarityFrame_upv_iff L F I).mp hupv
    exact ⟨A₁, B₁, hA₁, hB₁, le_trans hcF hcI⟩

end Representation

/-! ### Canonical sorted relations, point operators, smoothness, and NLE canonical extension -/

section CanonicalNLEOps
variable {J : Type w} (τ : SimilarityType J) (L : Type u)
variable [Lattice L] [BoundedOrder L] [NormalLatticeExpansion τ L]

/-- The canonical sorted relation `R_j` of a normal lattice expansion `L`:
`w R_j u` iff `∀ a, (∀ k, a k ∈ u k) → op j a ∈ w`. -/
def canonicalRel (j : J) : SortedRel (canonicalPolarityFrame L) (τ j) :=
  fun w u => ∀ a : Fin (τ j).arity → L,
    (∀ k, memSortCarrier ((τ j).input k) (a k) (u k)) →
      memSortCarrier (τ j).output (NormalLatticeExpansion.op (τ := τ) j a) w

theorem canonicalRel_def (j : J) :
    canonicalRel τ L j = fun w u => ∀ a : Fin (τ j).arity → L,
      (∀ k, memSortCarrier ((τ j).input k) (a k) (u k)) →
        memSortCarrier (τ j).output (NormalLatticeExpansion.op (τ := τ) j a) w := by
  funext w u; simp only [canonicalRel]

@[simp] theorem canonicalRel_iff (j : J)
    (w : (canonicalPolarityFrame L).SortCarrier (τ j).output)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    canonicalRel τ L j w u ↔ ∀ a : Fin (τ j).arity → L,
      (∀ k, memSortCarrier ((τ j).input k) (a k) (u k)) →
        memSortCarrier (τ j).output (NormalLatticeExpansion.op (τ := τ) j a) w := by
  simp only [canonicalRel]

/-- The canonical point operator generating `canonicalRel τ L j`: the filter or ideal generated
by `{op j a | ∀ k, a k ∈ u k}`. -/
def canonicalPtOp (j : J)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    (canonicalPolarityFrame L).SortCarrier (τ j).output :=
  mkSortCarrier (τ j).output
    {e : L | ∃ a : Fin (τ j).arity → L,
      (∀ k, memSortCarrier ((τ j).input k) (a k) (u k)) ∧
        (τ j).output.le (NormalLatticeExpansion.op (τ := τ) j a) e}
    { zero_mem := ⟨fun k => ((τ j).input k).flip.zero,
        fun k => memSortCarrier_flip_zero ((τ j).input k) (u k),
        (SortSign.le_flip (τ j).output _ _).mp (SortSign.zero_le (τ j).output.flip _)⟩
      closed := fun hle ⟨a, ha, hfa⟩ => ⟨a, ha, SortSign.le_trans hfa hle⟩
      join_mem := fun {e₁ e₂} ⟨a₁, ha₁, hfa₁⟩ ⟨a₂, ha₂, hfa₂⟩ => by
        let a : Fin (τ j).arity → L := fun k => ((τ j).input k).flip.join (a₁ k) (a₂ k)
        have ha : ∀ k, memSortCarrier ((τ j).input k) (a k) (u k) := fun k =>
          (memSortCarrier_flip_join_iff ((τ j).input k) (a₁ k) (a₂ k) (u k)).mpr ⟨ha₁ k, ha₂ k⟩
        have h1 : (τ j).output.le (NormalLatticeExpansion.op (τ := τ) j a)
            (NormalLatticeExpansion.op (τ := τ) j a₁) :=
          (NormalLatticeExpansion.isNormal (τ := τ) j).mono fun k =>
            (SortSign.le_flip ((τ j).input k) (a₁ k) (a k)).mp
              (SortSign.le_join_left ((τ j).input k).flip (a₁ k) (a₂ k))
        have h2 : (τ j).output.le (NormalLatticeExpansion.op (τ := τ) j a)
            (NormalLatticeExpansion.op (τ := τ) j a₂) :=
          (NormalLatticeExpansion.isNormal (τ := τ) j).mono fun k =>
            (SortSign.le_flip ((τ j).input k) (a₂ k) (a k)).mp
              (SortSign.le_join_right ((τ j).input k).flip (a₁ k) (a₂ k))
        have hle₁ := (SortSign.le_flip (τ j).output e₁ _).mpr (SortSign.le_trans h1 hfa₁)
        have hle₂ := (SortSign.le_flip (τ j).output e₂ _).mpr (SortSign.le_trans h2 hfa₂)
        exact ⟨a, ha, (SortSign.le_flip (τ j).output _ _).mp (SortSign.join_le hle₁ hle₂)⟩ }

/-- Exact membership characterization for the canonical point operator `canonicalPtOp`. -/
theorem mem_canonicalPtOp_iff (j : J)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) (e : L) :
    memSortCarrier (τ j).output e (canonicalPtOp τ L j u) ↔
      ∃ a : Fin (τ j).arity → L,
        (∀ k, memSortCarrier ((τ j).input k) (a k) (u k)) ∧
          (τ j).output.le (NormalLatticeExpansion.op (τ := τ) j a) e := by
  rw [canonicalPtOp, mem_mkSortCarrier_iff]
  rfl

/-- Axiom (F3) in the canonical frame: `w R_j u` iff `canonicalPtOp u ⪯ w`. -/
theorem canonicalRel_iff_sortLe_canonicalPtOp (j : J)
    (w : (canonicalPolarityFrame L).SortCarrier (τ j).output)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    canonicalRel τ L j w u ↔
      (canonicalPolarityFrame L).sortLe (τ j).output (canonicalPtOp τ L j u) w := by
  rw [canonicalPolarityFrame_sortLe_iff, canonicalRel_iff]
  refine ⟨fun h e he => ?_, fun h a ha => ?_⟩
  · obtain ⟨a, ha, hle⟩ := (mem_canonicalPtOp_iff τ L j u e).mp he
    exact memSortCarrier_of_le hle (h a ha)
  · exact h _ ((mem_canonicalPtOp_iff τ L j u _).mpr ⟨a, ha, SortSign.le_refl _ _⟩)

/-- Coordinatewise monotonicity of the canonical point operator. -/
theorem canonicalPtOp_mono (j : J)
    {u₁ u₂ : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)}
    (hu : ∀ k, (canonicalPolarityFrame L).sortLe ((τ j).input k) (u₁ k) (u₂ k)) :
    (canonicalPolarityFrame L).sortLe (τ j).output
      (canonicalPtOp τ L j u₁) (canonicalPtOp τ L j u₂) := by
  rw [canonicalPolarityFrame_sortLe_iff]
  intro e he
  obtain ⟨a, ha, hle⟩ := (mem_canonicalPtOp_iff τ L j u₁ e).mp he
  exact (mem_canonicalPtOp_iff τ L j u₂ e).mpr
    ⟨a, fun k => (canonicalPolarityFrame_sortLe_iff _ _ _).mp (hu k) (a k) (ha k), hle⟩

/-- Axiom (F2) in the canonical frame: `canonicalRel` is increasing in its output and decreasing
in every input coordinate. -/
theorem canonicalRel_mono_anti (j : J)
    {w₁ w₂ : (canonicalPolarityFrame L).SortCarrier (τ j).output}
    {u₁ u₂ : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)}
    (hw : (canonicalPolarityFrame L).sortLe (τ j).output w₁ w₂)
    (hu : ∀ k, (canonicalPolarityFrame L).sortLe ((τ j).input k) (u₁ k) (u₂ k))
    (hR : canonicalRel τ L j w₁ u₂) :
    canonicalRel τ L j w₂ u₁ := by
  rw [canonicalRel_iff_sortLe_canonicalPtOp] at hR ⊢
  exact (canonicalPolarityFrame L).sortLe_trans (canonicalPtOp_mono τ L j hu)
    ((canonicalPolarityFrame L).sortLe_trans hR hw)

/-- On principal filters/ideals, `canonicalPtOp` yields the principal filter/ideal of `op j a`. -/
theorem canonicalPtOp_principal (j : J) (a : Fin (τ j).arity → L) :
    canonicalPtOp τ L j (fun k => principalSort ((τ j).input k) (a k)) =
      principalSort (τ j).output (NormalLatticeExpansion.op (τ := τ) j a) := by
  refine (canonicalPolarityFrame_isSeparated L).antisymm_sortLe ?_ ?_
  · rw [canonicalPolarityFrame_sortLe_iff]
    intro e he
    obtain ⟨b, hb, hle⟩ := (mem_canonicalPtOp_iff τ L j _ e).mp he
    have hmono := (NormalLatticeExpansion.isNormal (τ := τ) j).mono
      (fun k => (memSortCarrier_principalSort_iff ((τ j).input k) (a k) (b k)).mp (hb k))
    exact (memSortCarrier_principalSort_iff _ _ _).mpr (SortSign.le_trans hmono hle)
  · rw [canonicalPolarityFrame_principalSort_sortLe_iff, mem_canonicalPtOp_iff]
    exact ⟨a, fun k => (memSortCarrier_principalSort_iff _ _ _).mpr (SortSign.le_refl _ _),
      SortSign.le_refl _ _⟩

/-- Characterization of the Galois dual relation of `canonicalRel` via `canonicalPtOp`. -/
theorem galoisDualRel_canonicalRel_iff (j : J)
    (v : (canonicalPolarityFrame L).SortCarrier (τ j).output.flip)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    galoisDualRel (canonicalRel τ L j) v u ↔
      (canonicalPolarityFrame L).sortRel (τ j).output (canonicalPtOp τ L j u) v := by
  rw [galoisDualRel_iff]
  refine ⟨fun h => h _ ((canonicalRel_iff_sortLe_canonicalPtOp τ L j _ u).mpr
      (PolarityFrame.sortLe_refl _ _ _)),
    fun h w hw => PolarityFrame.sortRel_mono_left _
      ((canonicalRel_iff_sortLe_canonicalPtOp τ L j w u).mp hw) h⟩

/-- Every canonical sorted relation `R_j` of a normal lattice expansion is smooth. -/
theorem canonicalRel_isSmooth (j : J) : IsSmooth (canonicalRel τ L j) := by
  rw [isSmooth_iff]
  intro k v u
  let s := (τ j).input k
  let V : Set L := {b : L | ∃ a : Fin (τ j).arity → L,
    (∀ i, i ≠ k → memSortCarrier ((τ j).input i) (a i) (u i)) ∧
      a k = b ∧
      memSortCarrier (τ j).output.flip (NormalLatticeExpansion.op (τ := τ) j a) v}
  have hzero : s.flip.flip.zero ∈ V := by
    rw [SortSign.flip_flip]
    refine ⟨Function.update (fun i => ((τ j).input i).flip.zero) k s.zero, ?_, by simp, ?_⟩
    · intro i hi
      simp only [Function.update, hi, ↓reduceDIte]
      exact memSortCarrier_flip_zero ((τ j).input i) (u i)
    · rw [(NormalLatticeExpansion.isNormal (τ := τ) j).map_zero k]
      simpa only [SortSign.flip_flip] using memSortCarrier_flip_zero (τ j).output.flip v
  have hclosed : ∀ {b₁ b₂ : L}, s.flip.le b₁ b₂ → b₁ ∈ V → b₂ ∈ V := by
    intro b₁ b₂ hle ⟨a, ha, hak, hav⟩
    refine ⟨Function.update a k b₂, ?_, by simp, ?_⟩
    · intro i hi; simp only [Function.update, hi, ↓reduceDIte]; exact ha i hi
    · have hmono : (τ j).output.le
          (NormalLatticeExpansion.op (τ := τ) j (Function.update a k b₂))
          (NormalLatticeExpansion.op (τ := τ) j a) := by
        have hself : Function.update a k b₁ = a := by rw [← hak, Function.update_eq_self]
        conv_rhs => rw [← hself]
        exact (NormalLatticeExpansion.isNormal (τ := τ) j).mono_coord k a
          ((SortSign.le_flip s b₁ b₂).mp hle)
      exact memSortCarrier_of_le ((SortSign.le_flip (τ j).output _ _).mpr hmono) hav
  have hjoin : ∀ {b₁ b₂ : L}, b₁ ∈ V → b₂ ∈ V → s.flip.flip.join b₁ b₂ ∈ V := by
    intro b₁ b₂ ⟨a₁, ha₁, hak₁, hav₁⟩ ⟨a₂, ha₂, hak₂, hav₂⟩
    rw [SortSign.flip_flip]
    let c : Fin (τ j).arity → L := fun i => ((τ j).input i).flip.join (a₁ i) (a₂ i)
    refine ⟨Function.update c k (s.join b₁ b₂), ?_, by simp, ?_⟩
    · intro i hi
      simp only [Function.update, hi, ↓reduceDIte, c]
      exact (memSortCarrier_flip_join_iff ((τ j).input i) (a₁ i) (a₂ i) (u i)).mpr
        ⟨ha₁ i hi, ha₂ i hi⟩
    · rw [(NormalLatticeExpansion.isNormal (τ := τ) j).map_join k c b₁ b₂]
      have h1 : (τ j).output.le
          (NormalLatticeExpansion.op (τ := τ) j (Function.update c k b₁))
          (NormalLatticeExpansion.op (τ := τ) j a₁) :=
        (NormalLatticeExpansion.isNormal (τ := τ) j).mono fun i => by
          by_cases hi : i = k
          · subst hi; simp [hak₁]
          · simp only [Function.update, hi, ↓reduceDIte, c]
            exact (SortSign.le_flip ((τ j).input i) _ _).mp
              (SortSign.le_join_left ((τ j).input i).flip (a₁ i) (a₂ i))
      have h2 : (τ j).output.le
          (NormalLatticeExpansion.op (τ := τ) j (Function.update c k b₂))
          (NormalLatticeExpansion.op (τ := τ) j a₂) :=
        (NormalLatticeExpansion.isNormal (τ := τ) j).mono fun i => by
          by_cases hi : i = k
          · subst hi; simp [hak₂]
          · simp only [Function.update, hi, ↓reduceDIte, c]
            exact (SortSign.le_flip ((τ j).input i) _ _).mp
              (SortSign.le_join_right ((τ j).input i).flip (a₁ i) (a₂ i))
      have hm1 := memSortCarrier_of_le ((SortSign.le_flip (τ j).output _ _).mpr h1) hav₁
      have hm2 := memSortCarrier_of_le ((SortSign.le_flip (τ j).output _ _).mpr h2) hav₂
      simpa only [SortSign.flip_flip] using
        (memSortCarrier_flip_join_iff (τ j).output.flip _ _ v).mpr ⟨hm1, hm2⟩
  let v₀ : (canonicalPolarityFrame L).SortCarrier s.flip :=
    mkSortCarrier s.flip V ⟨hzero, hclosed, hjoin⟩
  have heq : relDualSection (canonicalRel τ L j) k v u =
      ((canonicalPolarityFrame L).openSort s v₀).extent := by
    ext w
    rw [mem_relDualSection_iff, galoisDualRel_canonicalRel_iff,
      PolarityFrame.mem_openSort_iff, canonicalPolarityFrame_sortRel_iff,
      canonicalPolarityFrame_sortRel_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he_pt, he_v⟩
      obtain ⟨a, ha, hle⟩ := (mem_canonicalPtOp_iff τ L j _ e).mp he_pt
      refine ⟨a k, by simpa using ha k, ?_⟩
      rw [mem_mkSortCarrier_iff]
      refine ⟨a, fun i hi => by simpa [hi] using ha i, rfl, ?_⟩
      exact memSortCarrier_of_le ((SortSign.le_flip (τ j).output e _).mpr hle) he_v
    · rintro ⟨b, hbw, hbv⟩
      rw [mem_mkSortCarrier_iff] at hbv
      obtain ⟨a, ha, rfl, hav⟩ := hbv
      refine ⟨NormalLatticeExpansion.op (τ := τ) j a,
        (mem_canonicalPtOp_iff τ L j _ _).mpr ⟨a, fun i => ?_, SortSign.le_refl _ _⟩, hav⟩
      by_cases hi : i = k
      · subst hi; simpa using hbw
      · simpa [hi] using ha i hi
  rw [heq]
  exact ((canonicalPolarityFrame L).openSort s v₀).isExtent_extent

/-- The canonical sorted residuated frame `(L_τ)_+` of a normal lattice expansion `L`. -/
abbrev canonicalNLEFrame : SortedFrame.{u, w} τ where
  toPolarityFrame := canonicalPolarityFrame L
  separated := canonicalPolarityFrame_isSeparated L
  rel := canonicalRel τ L
  smooth := canonicalRel_isSmooth τ L

/-- On tuples of principal closed Galois sets, `galoisOp` of `canonicalRel` agrees with
`canonicalPtOp`. -/
theorem galoisOp_canonicalRel_gammaSort (j : J)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    galoisOp (canonicalRel τ L j)
      (fun k => (canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k)) =
        (canonicalPolarityFrame L).gammaSort (τ j).output (canonicalPtOp τ L j u) := by
  apply le_antisymm
  · rw [galoisOp_le_iff]
    intro w hw
    obtain ⟨u', hR, hu'⟩ := (mem_imageOp_iff _ _ w).mp hw
    rw [PolarityFrame.mem_gammaSort_iff]
    have hle : ∀ k, (canonicalPolarityFrame L).sortLe ((τ j).input k) (u k) (u' k) :=
      fun k => (PolarityFrame.mem_gammaSort_iff _ _ _ _).mp (hu' k)
    exact (canonicalRel_iff_sortLe_canonicalPtOp τ L j w u).mp
      (canonicalRel_mono_anti τ L j (PolarityFrame.sortLe_refl _ _ _) hle hR)
  · rw [PolarityFrame.gammaSort_le_iff, extent_galoisOp]
    refine subset_lowerPolar_upperPolar _ _ ?_
    rw [mem_imageOp_iff]
    exact ⟨u, (canonicalRel_iff_sortLe_canonicalPtOp τ L j _ u).mpr
      (PolarityFrame.sortLe_refl _ _ _),
      fun k => (canonicalPolarityFrame L).mem_self_gammaSort ((τ j).input k) (u k)⟩

private theorem ofObjects_canonicalRel_eq_gammaSort (j : J)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    Concept.ofObjects ((canonicalPolarityFrame L).sortRel (τ j).output)
      {w | canonicalRel τ L j w u} =
        (canonicalPolarityFrame L).gammaSort (τ j).output (canonicalPtOp τ L j u) := by
  have hset : {w | canonicalRel τ L j w u} =
      ((canonicalPolarityFrame L).gammaSort (τ j).output (canonicalPtOp τ L j u)).extent := by
    ext w
    rw [Set.mem_ofPred_eq, canonicalRel_iff_sortLe_canonicalPtOp, PolarityFrame.mem_gammaSort_iff]
  rw [hset, Concept.ofObjects_extent]

private theorem ofSortConcept_gammaSort_eq_biInf_of_one {s : SortSign} (hs : s = .one)
    (w : (canonicalPolarityFrame L).SortCarrier s) :
    (canonicalPolarityFrame L).ofSortConcept s ((canonicalPolarityFrame L).gammaSort s w) =
      ⨅ (e : L) (_ : memSortCarrier s e w), zeta₁ L e := by
  subst hs
  rw [PolarityFrame.gammaSort_one, PolarityFrame.ofSortConcept_one, gamma₁_eq_biInf_zeta₁]
  rfl

private theorem ofSortConcept_gammaSort_eq_biSup_of_dual {s : SortSign} (hs : s = .dual)
    (w : (canonicalPolarityFrame L).SortCarrier s) :
    (canonicalPolarityFrame L).ofSortConcept s ((canonicalPolarityFrame L).gammaSort s w) =
      ⨆ (e : L) (_ : memSortCarrier s e w), zeta₁ L e := by
  subst hs
  rw [PolarityFrame.gammaSort_dual, PolarityFrame.ofSortConcept_dual,
    PolarityFrame.swap_gammaDual, open₁_eq_biSup_zeta₁]
  rfl

private theorem iJoin_eq_iSup_of_one {C : Type*} [CompleteLattice C] {ι : Sort*}
    {s : SortSign} (hs : s = .one) (g : ι → C) : s.iJoin g = ⨆ i, g i := by
  subst hs; rfl

private theorem iJoin_eq_iInf_of_dual {C : Type*} [CompleteLattice C] {ι : Sort*}
    {s : SortSign} (hs : s = .dual) (g : ι → C) : s.iJoin g = ⨅ i, g i := by
  subst hs; rfl

/-- On signed-closed tuples, `narySigmaOnClosed` matches `canonicalPtOp` for output sort
`.one`. -/
theorem narySigmaOnClosed_zeta₁_eq (j : J) (hout : (τ j).output = .one)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    narySigmaOnClosed (zeta₁ L) (τ j) (NormalLatticeExpansion.op (τ := τ) j)
      (fun k => (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
        ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k))) =
      (canonicalPolarityFrame L).ofSortConcept (τ j).output
        ((canonicalPolarityFrame L).gammaSort (τ j).output (canonicalPtOp τ L j u)) := by
  rw [ofSortConcept_gammaSort_eq_biInf_of_one L hout (canonicalPtOp τ L j u),
    narySigmaOnClosed_apply]
  apply le_antisymm
  · refine le_iInf₂ fun e he => ?_
    obtain ⟨a, ha, hle⟩ := (mem_canonicalPtOp_iff τ L j u e).mp he
    have hle' : NormalLatticeExpansion.op (τ := τ) j a ≤ e := by
      simpa [hout] using hle
    have ha' : ∀ k, ((τ j).input k).le
        ((canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
          ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k)))
        (zeta₁ L (a k)) :=
      fun k => (signed_le_ofSortConcept_gammaSort_zeta₁_iff L ((τ j).input k) (u k) (a k)).mpr
        (ha k)
    exact le_trans (iInf₂_le a ha') ((zeta₁ L).monotone hle')
  · refine le_iInf₂ fun a ha => ?_
    have ha' : ∀ k, memSortCarrier ((τ j).input k) (a k) (u k) :=
      fun k => (signed_le_ofSortConcept_gammaSort_zeta₁_iff L ((τ j).input k) (u k) (a k)).mp
        (ha k)
    exact iInf₂_le (NormalLatticeExpansion.op (τ := τ) j a)
      ((mem_canonicalPtOp_iff τ L j u _).mpr ⟨a, ha', SortSign.le_refl _ _⟩)

/-- On signed-closed tuples, `naryPiOnClosed` matches `canonicalPtOp` for output sort `.dual`. -/
theorem naryPiOnClosed_zeta₁_eq (j : J) (hout : (τ j).output = .dual)
    (u : (k : Fin (τ j).arity) → (canonicalPolarityFrame L).SortCarrier ((τ j).input k)) :
    naryPiOnClosed (zeta₁ L) (τ j) (NormalLatticeExpansion.op (τ := τ) j)
      (fun k => (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
        ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k))) =
      (canonicalPolarityFrame L).ofSortConcept (τ j).output
        ((canonicalPolarityFrame L).gammaSort (τ j).output (canonicalPtOp τ L j u)) := by
  rw [ofSortConcept_gammaSort_eq_biSup_of_dual L hout (canonicalPtOp τ L j u),
    naryPiOnClosed_apply]
  apply le_antisymm
  · refine iSup₂_le fun a ha => ?_
    have ha' : ∀ k, memSortCarrier ((τ j).input k) (a k) (u k) :=
      fun k => (signed_le_ofSortConcept_gammaSort_zeta₁_iff L ((τ j).input k) (u k) (a k)).mp
        (ha k)
    exact le_iSup₂_of_le (NormalLatticeExpansion.op (τ := τ) j a)
      ((mem_canonicalPtOp_iff τ L j u _).mpr ⟨a, ha', SortSign.le_refl _ _⟩) le_rfl
  · refine iSup₂_le fun e he => ?_
    obtain ⟨a, ha, hle⟩ := (mem_canonicalPtOp_iff τ L j u e).mp he
    have hle' : e ≤ NormalLatticeExpansion.op (τ := τ) j a := by
      simpa [hout] using hle
    have ha' : ∀ k, ((τ j).input k).le
        ((canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
          ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k)))
        (zeta₁ L (a k)) :=
      fun k => (signed_le_ofSortConcept_gammaSort_zeta₁_iff L ((τ j).input k) (u k) (a k)).mpr
        (ha k)
    exact le_trans ((zeta₁ L).monotone hle') (le_iSup₂_of_le a ha' le_rfl)

/-- The single-sorted complex-algebra operation `singleSortedOp (canonicalRel τ L j)` coincides
with the canonical `σ`/`π`-extension `naryCanonicalExt` of `NormalLatticeExpansion.op j`. -/
theorem singleSortedOp_canonicalRel_eq_naryCanonicalExt (j : J)
    (A : Fin (τ j).arity → StableSet (canonicalPolarityFrame L)) :
    singleSortedOp (canonicalRel τ L j) A =
      naryCanonicalExt (zeta₁ L) (τ j) (NormalLatticeExpansion.op (τ := τ) j) A := by
  have hsingle : singleSortedOp (canonicalRel τ L j) A =
      (τ j).output.iJoin fun u : (k : Fin (τ j).arity) →
          (canonicalPolarityFrame L).SortCarrier ((τ j).input k) =>
        (τ j).output.iJoin fun (_ : ∀ k, u k ∈
            ((canonicalPolarityFrame L).toSortConcept ((τ j).input k) (A k)).extent) =>
          (canonicalPolarityFrame L).ofSortConcept (τ j).output
            ((canonicalPolarityFrame L).gammaSort (τ j).output (canonicalPtOp τ L j u)) := by
    rw [singleSortedOp_apply, galoisOp_eq_biSup, PolarityFrame.ofSortConcept_iSup]
    congr 1; funext u
    rw [PolarityFrame.ofSortConcept_iSup]
    congr 1; funext _
    rw [ofObjects_canonicalRel_eq_gammaSort]
  rw [hsingle]
  have hcases : (τ j).output = .one ∨ (τ j).output = .dual := by cases (τ j).output <;> simp
  rcases hcases with hout | hout
  · rw [naryCanonicalExt_eq_sigma (zeta₁ L) hout, narySigmaExt_apply,
      iJoin_eq_iSup_of_one hout]
    simp_rw [iJoin_eq_iSup_of_one hout]
    apply le_antisymm
    · refine iSup₂_le fun u hu => ?_
      let p : Fin (τ j).arity → StableSet (canonicalPolarityFrame L) := fun k =>
        (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
          ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k))
      have hp : ∀ k, p k ∈ SignedClosed (zeta₁ L) ((τ j).input k) ∧
          ((τ j).input k).le (p k) (A k) := fun k =>
        ⟨(signedClosed_zeta₁_iff L ((τ j).input k) (p k)).mpr ⟨u k, rfl⟩,
          (signed_le_ofSortConcept_gammaSort_iff L ((τ j).input k) (u k) (A k)).mpr (hu k)⟩
      rw [← narySigmaOnClosed_zeta₁_eq τ L j hout u]
      exact le_iSup₂_of_le p hp le_rfl
    · refine iSup₂_le fun p hp => ?_
      have hex : ∀ k, ∃ u_k : (canonicalPolarityFrame L).SortCarrier ((τ j).input k),
          p k = (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
            ((canonicalPolarityFrame L).gammaSort ((τ j).input k) u_k) :=
        fun k => (signedClosed_zeta₁_iff L ((τ j).input k) (p k)).mp (hp k).1
      choose u hu_eq using hex
      have hp_eq : p = fun k => (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
          ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k)) := funext hu_eq
      have hu : ∀ k, u k ∈
          ((canonicalPolarityFrame L).toSortConcept ((τ j).input k) (A k)).extent := fun k =>
        (signed_le_ofSortConcept_gammaSort_iff L ((τ j).input k) (u k) (A k)).mp
          (hu_eq k ▸ (hp k).2)
      rw [hp_eq, narySigmaOnClosed_zeta₁_eq τ L j hout u]
      exact le_iSup₂_of_le u hu le_rfl
  · rw [naryCanonicalExt_eq_pi (zeta₁ L) hout, naryPiExt_apply,
      iJoin_eq_iInf_of_dual hout]
    simp_rw [iJoin_eq_iInf_of_dual hout]
    apply le_antisymm
    · refine le_iInf₂ fun p hp => ?_
      have hex : ∀ k, ∃ u_k : (canonicalPolarityFrame L).SortCarrier ((τ j).input k),
          p k = (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
            ((canonicalPolarityFrame L).gammaSort ((τ j).input k) u_k) :=
        fun k => (signedClosed_zeta₁_iff L ((τ j).input k) (p k)).mp (hp k).1
      choose u hu_eq using hex
      have hp_eq : p = fun k => (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
          ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k)) := funext hu_eq
      have hu : ∀ k, u k ∈
          ((canonicalPolarityFrame L).toSortConcept ((τ j).input k) (A k)).extent := fun k =>
        (signed_le_ofSortConcept_gammaSort_iff L ((τ j).input k) (u k) (A k)).mp
          (hu_eq k ▸ (hp k).2)
      rw [hp_eq, naryPiOnClosed_zeta₁_eq τ L j hout u]
      exact iInf₂_le u hu
    · refine le_iInf₂ fun u hu => ?_
      let p : Fin (τ j).arity → StableSet (canonicalPolarityFrame L) := fun k =>
        (canonicalPolarityFrame L).ofSortConcept ((τ j).input k)
          ((canonicalPolarityFrame L).gammaSort ((τ j).input k) (u k))
      have hp : ∀ k, p k ∈ SignedClosed (zeta₁ L) ((τ j).input k) ∧
          ((τ j).input k).le (p k) (A k) := fun k =>
        ⟨(signedClosed_zeta₁_iff L ((τ j).input k) (p k)).mpr ⟨u k, rfl⟩,
          (signed_le_ofSortConcept_gammaSort_iff L ((τ j).input k) (u k) (A k)).mpr (hu k)⟩
      rw [← naryPiOnClosed_zeta₁_eq τ L j hout u]
      exact iInf₂_le p hp

/-- **Realizing Distribution Types**: the full complex algebra `((L_τ)_+)⁺` of the canonical
sorted frame of a normal lattice expansion `L_τ` is a canonical extension of `L_τ` via `ζ₁`,
realizing each operation `f_j` as its `σ`-extension when `(τ j).output = .one` and as its
`π`-extension when `(τ j).output = .dual`. -/
theorem realizing_distribution_types :
    @IsNLECanonicalExtension J τ L (StableSet (canonicalPolarityFrame L)) _ _ _ _
      (canonicalNLEFrame τ L).fullComplexAlgebra (zeta₁ L) :=
  @IsNLECanonicalExtension.of_op_eq_ext J τ L (StableSet (canonicalPolarityFrame L)) _ _ _ _
    (canonicalNLEFrame τ L).fullComplexAlgebra (zeta₁ L)
    (canonicalPolarityFrame_isCanonicalExtension L)
    (fun j A => singleSortedOp_canonicalRel_eq_naryCanonicalExt τ L j A)

/-- The canonical embedding `ζ₁` commutes with every operation of the normal lattice expansion. -/
theorem singleSortedOp_canonicalRel_apply_zeta₁ (j : J) (a : Fin (τ j).arity → L) :
    singleSortedOp (canonicalRel τ L j) (zeta₁ L ∘ a) =
      zeta₁ L (NormalLatticeExpansion.op (τ := τ) j a) :=
  @IsNLECanonicalExtension.map_op J τ L (StableSet (canonicalPolarityFrame L)) _ _ _ _
    (canonicalNLEFrame τ L).fullComplexAlgebra (zeta₁ L)
    (realizing_distribution_types τ L) j a

end CanonicalNLEOps

/-! ### Prime-filter separation for distributive lattices -/

section PrimeFilterSeparation

/-- Birkhoff–Stone prime-filter separation: in a distributive lattice, any filter disjoint from
an ideal extends to a prime filter disjoint from that ideal. -/
theorem exists_prime_pfilter_disjoint {L : Type u} [DistribLattice L]
    (F : Order.PFilter L) (I : Order.Ideal L) (h : Disjoint (F : Set L) (I : Set L)) :
    ∃ P : Order.PFilter L, P.IsPrime ∧ F ≤ P ∧ Disjoint (P : Set L) (I : Set L) := by
  obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal h
  let pair := hJ.toPrimePair
  refine ⟨pair.F, pair.F_isPrime, ?_, ?_⟩
  · intro a ha
    have hmem : a ∈ (pair.I : Set L)ᶜ := fun haJ => Set.disjoint_left.mp hFJ ha haJ
    rwa [pair.compl_I_eq_F] at hmem
  · refine Set.disjoint_left.mpr fun a haP haI => ?_
    have haJ : a ∈ (pair.I : Set L) := hIJ haI
    exact Set.disjoint_left.mp pair.disjoint haJ haP

/-- In a distributive lattice, if `¬ a ≤ b`, there is a prime filter containing `a` and omitting
`b`. -/
theorem exists_prime_pfilter_mem_notMem {L : Type u} [DistribLattice L] {a b : L}
    (h : ¬ a ≤ b) : ∃ P : Order.PFilter L, P.IsPrime ∧ a ∈ P ∧ b ∉ P := by
  have hdisj : Disjoint (Order.PFilter.principal a : Set L) (Order.Ideal.principal b : Set L) :=
    Set.disjoint_left.mpr fun c hac hcb => h (le_trans hac hcb)
  obtain ⟨P, hP, haP, hPI⟩ := exists_prime_pfilter_disjoint _ _ hdisj
  exact ⟨P, hP, Order.PFilter.principal_le_iff.mp haP,
    fun hbP => Set.disjoint_left.mp hPI hbP Order.Ideal.mem_principal_self⟩

/-- A prime filter in a join-semilattice contains `a ⊔ b` iff it contains `a` or `b`. -/
theorem prime_pfilter_mem_sup_iff {L : Type u} [SemilatticeSup L] {P : Order.PFilter L}
    (hP : P.IsPrime) (a b : L) : a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := by
  refine ⟨fun hab => ?_, fun h => h.elim (Order.PFilter.mem_of_le le_sup_left)
    (Order.PFilter.mem_of_le le_sup_right)⟩
  by_contra h
  push Not at h
  let pair := hP.toPrimePair
  have haI : a ∈ pair.I := by
    change a ∈ (pair.I : Set L); rw [← pair.compl_F_eq_I]; exact h.1
  have hbI : b ∈ pair.I := by
    change b ∈ (pair.I : Set L); rw [← pair.compl_F_eq_I]; exact h.2
  have habI : a ⊔ b ∈ pair.I := Order.Ideal.sup_mem haI hbI
  exact Set.disjoint_left.mp pair.disjoint habI hab

/-- A prime filter in a preorder with bottom does not contain `⊥`. -/
theorem prime_pfilter_bot_notMem {L : Type u} [Preorder L] [OrderBot L] {P : Order.PFilter L}
    (hP : P.IsPrime) : (⊥ : L) ∉ P := fun hbot =>
  Set.disjoint_left.mp hP.toPrimePair.disjoint (Order.Ideal.bot_mem _) hbot

end PrimeFilterSeparation

end Papers.arxiv_2412_15736

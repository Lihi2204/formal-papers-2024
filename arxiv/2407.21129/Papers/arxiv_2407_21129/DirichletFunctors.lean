module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Order.Hom.CompleteLattice
public import Papers.arxiv_2407_21129.CombLattices
public import Papers.arxiv_2407_21129.ConfluentCategories
public import Papers.arxiv_2407_21129.StarLattice
public import Papers.arxiv_2407_21129.TautFunctors

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.SetTheory.Cardinal.Basic
import Papers.arxiv_2407_21129.CombDownsets
import Papers.arxiv_2407_21129.TautColimits

/-!
# Sup-Lattice Exponentials, Normalized Exponentials, and Dirichlet Functors

Formalization of the first part of Section 2.6 of Robert Paré, *Taut functors and the difference
operator* (`arXiv:2407.21129`, `Section2.tex`, lines 1175–1768):
`supExpFunctor`, `normExpFunctor`, `dirichletFunctor`,
`existsUnique_sSupHom_of_natTrans_normExp`, `nonempty_orderIso_of_normExp_iso`, and
`nonempty_iso_supExpFunctor_combLatticeL_combLatticeM`.

## Formalization Notes

None on the statements formalized; minor typographical slips in `Section2.tex` (lines 1255–1257,
1328, 1548, 1615, and 1734–1757) are handled silently.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Limits

universe u v w w₁ w₂

section SupExpFunctor

/-- The covariant sup-lattice exponential endofunctor `X ↦ (X → L)` on `Type u`. -/
def supExpFunctor (L : Type w) [CompleteLattice L] : Type u ⥤ Type (max u w) where
  obj X := X → L
  map f := ↾fun φ b ↦ ⨆ (a : {a // f a = b}), φ a.1
  map_id _ := by
    ext φ x; exact le_antisymm (iSup_le fun a ↦ le_of_eq (congrArg φ a.2))
      (le_iSup (fun a : {a // a = x} ↦ φ a.1) ⟨x, rfl⟩)
  map_comp f g := by
    ext φ z; refine le_antisymm (iSup_le fun a ↦ ?_) (iSup_le fun b ↦ iSup_le fun a ↦ ?_)
    · exact le_iSup_of_le ⟨f a.1, a.2⟩ (le_iSup (fun c : {c // f c = f a.1} ↦ φ c.1) ⟨a.1, rfl⟩)
    · exact le_iSup (fun c : {c // g (f c) = z} ↦ φ c.1) ⟨a.1, by simp [a.2, b.2]⟩

theorem supExpFunctor_obj (L : Type w) [CompleteLattice L] (X : Type u) :
    (supExpFunctor.{u, w} L).obj X = (X → L) := rfl
@[simp, grind =] lemma supExpFunctor_map_apply {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : X → L) (b : Y) :
    (supExpFunctor.{u, w} L).map f φ b = ⨆ (a : {a // f a = b}), φ a.1 := rfl

/-- Left Kan extension adjunction for `(supExpFunctor L).map`: `L^f(φ) ≤ ψ ↔ φ ≤ ψ ∘ f`. -/
theorem supExpFunctor_map_le_iff {L : Type w} [CompleteLattice L] {X Y : Type u} (f : X ⟶ Y)
    (φ : X → L) (ψ : Y → L) :
    (∀ b : Y, (supExpFunctor.{u, w} L).map f φ b ≤ ψ b) ↔ ∀ a : X, φ a ≤ ψ (f a) :=
  ⟨fun h a ↦ (le_iSup (fun c : {c // f c = f a} ↦ φ c.1) ⟨a, rfl⟩).trans (h (f a)),
    fun h _ ↦ iSup_le fun a ↦ (h a.1).trans_eq (congrArg ψ a.2)⟩

private lemma iSup_subtype_val_eq {L : Type w} [CompleteLattice L] {X : Type u} {s : Set X}
    (φ : X → L) {x : X} (hx : x ∈ s) : (⨆ a : {a : s // a.1 = x}, φ a.1.1) = φ x :=
  le_antisymm (iSup_le fun a ↦ le_of_eq (congrArg φ a.2))
    (le_iSup (fun a : {a : s // a.1 = x} ↦ φ a.1.1) ⟨⟨x, hx⟩, rfl⟩)

private lemma mem_range_supExpFunctor_subtype_iff {L : Type w} [CompleteLattice L] {X : Type u}
    (s : Set X) (φ : (supExpFunctor.{u, w} L).obj X) : φ ∈ Set.range
      ((supExpFunctor.{u, w} L).map (↾(Subtype.val : s → X))) ↔ ∀ x ∉ s, φ x = ⊥ := by
  classical
  refine ⟨fun ⟨_, hψ⟩ x hx ↦ hψ ▸ iSup_eq_bot.mpr fun a ↦ absurd (a.2 ▸ a.1.2) hx,
    fun hbot ↦ ⟨fun x ↦ φ x.1, funext fun x ↦ ?_⟩⟩
  by_cases hx : x ∈ s; · exact iSup_subtype_val_eq φ hx
  · rw [hbot x hx, supExpFunctor_map_apply]; exact iSup_eq_bot.mpr fun a ↦ absurd (a.2 ▸ a.1.2) hx

/-- For any complete lattice `L`, the covariant exponential `supExpFunctor L` is taut. -/
theorem isTaut_supExpFunctor (L : Type w) [CompleteLattice L] :
    IsTaut (supExpFunctor.{u, w} L) := by
  refine (isTaut_types_iff (supExpFunctor.{u, w} L)).2 ⟨fun X Y f hf φ₁ φ₂ h ↦ ?_,
    fun X Z f s ↦ Set.ext fun φ ↦ ?_⟩
  · have hinj (ψ : X → L) (a : X) : (supExpFunctor.{u, w} L).map (↾f) ψ (f a) = ψ a :=
      le_antisymm (iSup_le fun c ↦ (hf c.2).symm ▸ le_rfl)
        (le_iSup (fun c : {c // f c = f a} ↦ ψ c.1) ⟨a, rfl⟩)
    exact funext fun a ↦ (hinj φ₁ a).symm.trans ((congrFun h (f a)).trans (hinj φ₂ a))
  · simp only [Set.mem_preimage, mem_range_supExpFunctor_subtype_iff]
    exact ⟨fun h z hz ↦ iSup_eq_bot.mpr fun a ↦ h a.1 (fun hfa ↦ hz (a.2 ▸ hfa)),
      fun h x hx ↦ (iSup_eq_bot.mp (h (f x) hx)) ⟨x, rfl⟩⟩
instance instIsTautSupExpFunctor (L : Type w) [CompleteLattice L] :
    IsTaut (supExpFunctor.{u, w} L) := isTaut_supExpFunctor L

/-- The non-bottom support `{a | φ a ≠ ⊥}` of a function `φ : A → L`. -/
def supExpSupport {A : Type u} {L : Type w} [Bot L] (φ : A → L) : Set A := {a : A | φ a ≠ ⊥}
@[simp, grind =] lemma mem_supExpSupport_iff {A : Type u} {L : Type w} [Bot L] (φ : A → L)
    (a : A) : a ∈ supExpSupport φ ↔ φ a ≠ ⊥ := Iff.rfl

/-- Mapping along `f : A → B` via `supExpFunctor L` sends `supExpSupport` to `f '' ...`. -/
theorem supExpSupport_map_eq {L : Type w} [CompleteLattice L] {A B : Type u} (f : A ⟶ B)
    (φ : A → L) : supExpSupport ((supExpFunctor.{u, w} L).map f φ) = f '' supExpSupport φ := by
  ext b; simp only [mem_supExpSupport_iff, Set.mem_image]
  refine ⟨fun hne ↦ ?_, fun ⟨a, ha, hab⟩ heq ↦ ha (iSup_eq_bot.mp heq ⟨a, hab⟩)⟩
  by_contra hnone; exact hne (iSup_eq_bot.mpr fun a ↦ by by_contra ha; exact hnone ⟨a.1, ha, a.2⟩)

/-- The cardinality of the support cannot increase under `(supExpFunctor L).map f`. -/
theorem cardinal_supExpSupport_map_le {L : Type w} [CompleteLattice L] {A B : Type u} (f : A ⟶ B)
    (φ : A → L) : Cardinal.mk (supExpSupport ((supExpFunctor.{u, w} L).map f φ)) ≤
      Cardinal.mk (supExpSupport φ) := by rw [supExpSupport_map_eq]; exact Cardinal.mk_image_le

private lemma not_mem_range_of_cantor_top {L : Type w} [CompleteLattice L] [Nontrivial L]
    {I : Type u} (A : I → Type u) (φ : ∀ i, A i → L) (i : I) (f : A i ⟶ Set (Σ j : I, A j))
    (heq : (supExpFunctor.{u, w} L).map f (φ i) = fun _ ↦ ⊤) : False := by
  have hle₂ : Cardinal.mk (A i) ≤ Cardinal.mk (Σ j : I, A j) :=
    Cardinal.mk_le_of_injective (f := fun a ↦ ⟨i, a⟩) fun _ _ h ↦ by cases h; rfl
  have hle₃ : Cardinal.mk (Set (Σ j : I, A j)) ≤
      Cardinal.mk (supExpSupport ((supExpFunctor L).map f (φ i))) := by
    rw [heq, show supExpSupport (fun _ : Set (Σ j : I, A j) ↦ (⊤ : L)) = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ top_ne_bot]; exact le_of_eq Cardinal.mk_univ.symm
  exact not_lt_of_ge (hle₃.trans ((cardinal_supExpSupport_map_le f (φ i)).trans
    ((Cardinal.mk_subtype_le _).trans hle₂))) (by simpa using Cardinal.cantor _)

/-- Whenever `L` is nontrivial, `supExpFunctor L` has unbounded rank. -/
theorem exists_not_mem_range_supExpFunctor {L : Type w} [CompleteLattice L] [Nontrivial L]
    {I : Type u} (A : I → Type u) (φ : ∀ i, A i → L) : ∃ (X : Type u) (ψ : X → L),
      ∀ (i : I) (f : A i ⟶ X), (supExpFunctor.{u, w} L).map f (φ i) ≠ ψ :=
  ⟨Set (Σ j : I, A j), fun _ ↦ ⊤, fun i f heq ↦ not_mem_range_of_cantor_top A φ i f heq⟩

end SupExpFunctor

section NormExpFunctor

/-- The normalized exponential functor `L^{[X]} = { f : X → L // iSup f = ⊤ }` on `Type u`. -/
def normExpFunctor (L : Type w) [CompleteLattice L] : Type u ⥤ Type (max u w) where
  obj X := { f : X → L // iSup f = ⊤ }
  map f := ↾fun φ ↦ ⟨(supExpFunctor.{u, w} L).map f φ.1, le_antisymm le_top <|
    φ.2.symm.trans_le <| iSup_le fun a ↦
      le_iSup_of_le (f a) (le_iSup (fun c : {c // f c = f a} ↦ φ.1 c.1) ⟨a, rfl⟩)⟩
  map_id X := by
    ext φ x; exact congrFun (ConcreteCategory.congr_hom ((supExpFunctor.{u, w} L).map_id X) φ.1) x
  map_comp f g := by
    ext φ z
    exact congrFun (ConcreteCategory.congr_hom ((supExpFunctor.{u, w} L).map_comp f g) φ.1) z
theorem normExpFunctor_obj (L : Type w) [CompleteLattice L] (X : Type u) :
    (normExpFunctor.{u, w} L).obj X = { f : X → L // iSup f = ⊤ } := rfl
@[simp, grind =] lemma normExpFunctor_map_apply {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : (normExpFunctor.{u, w} L).obj X) (b : Y) :
    ((normExpFunctor.{u, w} L).map f φ).1 b = ⨆ (a : {a // f a = b}), φ.1 a.1 := rfl

/-- The canonical inclusion natural transformation `normExpFunctor L ⟶ supExpFunctor L`. -/
def normExpIncl (L : Type w) [CompleteLattice L] :
    normExpFunctor.{u, w} L ⟶ supExpFunctor.{u, w} L where
  app _ := ↾Subtype.val; naturality _ _ _ := rfl
@[simp] lemma normExpIncl_app_apply (L : Type w) [CompleteLattice L] (X : Type u)
    (φ : (normExpFunctor.{u, w} L).obj X) : (normExpIncl.{u, w} L).app X φ = φ.1 := rfl

/-- The normalized exponential `normExpFunctor L` is connected on `Type u`. -/
theorem isConnectedTypes_normExpFunctor (L : Type w) [CompleteLattice L] :
    IsConnectedTypes (normExpFunctor.{u, w} L) := by
  rw [isConnectedTypes_iff_terminal]
  refine ⟨⟨⟨fun _ ↦ ⊤, iSup_const⟩⟩, ⟨fun a b ↦ Subtype.ext (funext fun t ↦ ?_)⟩⟩
  rw [Subsingleton.elim t default]
  exact (by simpa [iSup_unique] using a.2 : a.1 default = ⊤).trans
    (by simpa [iSup_unique] using b.2 : b.1 default = ⊤).symm

/-- Whenever `L` is nontrivial, `normExpFunctor L` has unbounded rank. -/
theorem exists_not_mem_range_normExpFunctor {L : Type w} [CompleteLattice L] [Nontrivial L]
    {I : Type u} (A : I → Type u) (φ : ∀ i, (normExpFunctor.{u, w} L).obj (A i)) :
    ∃ (X : Type u) (ψ : (normExpFunctor.{u, w} L).obj X), ∀ (i : I) (f : A i ⟶ X),
      (normExpFunctor.{u, w} L).map f (φ i) ≠ ψ :=
  ⟨Set (Σ j : I, A j), ⟨fun _ ↦ ⊤, iSup_const⟩, fun i f heq ↦
    not_mem_range_of_cantor_top A (fun j ↦ (φ j).1) i f (congrArg Subtype.val heq)⟩

/-- Functorial isomorphism `normExpFunctor L ≅ normExpFunctor M` induced by `e : L ≃o M`. -/
def normExpFunctorIsoOfOrderIso {L M : Type w} [CompleteLattice L] [CompleteLattice M]
    (e : L ≃o M) : normExpFunctor.{u, w} L ≅ normExpFunctor.{u, w} M :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun φ ↦ ⟨fun x ↦ e (φ.1 x), by rw [← e.map_iSup, φ.2, e.map_top]⟩
        invFun := fun ψ ↦ ⟨fun x ↦ e.symm (ψ.1 x), by rw [← e.symm.map_iSup, ψ.2, e.symm.map_top]⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ e.apply_symm_apply _) })
    (fun _ ↦ by
      ext φ; apply Subtype.ext; funext b
      change e (⨆ (a : {a // _}), φ.1 a.1) = ⨆ (a : {a // _}), e (φ.1 a.1); exact e.map_iSup _)
@[simp, grind =] lemma normExpFunctorIsoOfOrderIso_hom_app_apply {L M : Type w}
    [CompleteLattice L] [CompleteLattice M] (e : L ≃o M) (X : Type u)
    (φ : (normExpFunctor.{u, w} L).obj X) (x : X) :
    ((normExpFunctorIsoOfOrderIso.{u, w} e).hom.app X φ).1 x = e (φ.1 x) := rfl
@[simp, grind =] lemma normExpFunctorIsoOfOrderIso_inv_app_apply {L M : Type w}
    [CompleteLattice L] [CompleteLattice M] (e : L ≃o M) (X : Type u)
    (ψ : (normExpFunctor.{u, w} M).obj X) (x : X) :
    ((normExpFunctorIsoOfOrderIso.{u, w} e).inv.app X ψ).1 x = e.symm (ψ.1 x) := rfl

/-- A top-preserving `sSupHom` `φ : sSupHom L M` induces `normExpFunctor L ⟶ normExpFunctor M`.
-/
def normExpNatTrans {L M : Type w} [CompleteLattice L] [CompleteLattice M] (φ : sSupHom L M)
    (hφ : φ ⊤ = ⊤) : normExpFunctor.{u, w} L ⟶ normExpFunctor.{u, w} M where
  app _ := ↾fun ψ ↦ ⟨fun x ↦ φ (ψ.1 x), by rw [← map_iSup, ψ.2, hφ]⟩
  naturality _ _ _ := by
    ext ψ; apply Subtype.ext; funext b
    change φ (⨆ (a : {a // _}), ψ.1 a.1) = ⨆ (a : {a // _}), φ (ψ.1 a.1); exact map_iSup φ _
@[simp, grind =] lemma normExpNatTrans_app_apply {L M : Type w} [CompleteLattice L]
    [CompleteLattice M] (φ : sSupHom L M) (hφ : φ ⊤ = ⊤) (X : Type u)
    (ψ : (normExpFunctor.{u, w} L).obj X) (x : X) :
    ((normExpNatTrans.{u, w} φ hφ).app X ψ).1 x = φ (ψ.1 x) := rfl
lemma normExpNatTrans_id (L : Type w) [CompleteLattice L] :
    normExpNatTrans.{u, w} (sSupHom.id L) rfl = 𝟙 (normExpFunctor.{u, w} L) := rfl
lemma normExpNatTrans_comp {L M N : Type w} [CompleteLattice L] [CompleteLattice M]
    [CompleteLattice N] (φ : sSupHom L M) (hφ : φ ⊤ = ⊤) (ψ : sSupHom M N) (hψ : ψ ⊤ = ⊤) :
    normExpNatTrans.{u, w} (ψ.comp φ) (by simp [hφ, hψ]) =
      normExpNatTrans.{u, w} φ hφ ≫ normExpNatTrans.{u, w} ψ hψ := rfl
lemma normExpNatTrans_injective {L M : Type w} [CompleteLattice L] [CompleteLattice M]
    {φ₁ φ₂ : sSupHom L M} {h₁ : φ₁ ⊤ = ⊤} {h₂ : φ₂ ⊤ = ⊤}
    (heq : normExpNatTrans.{u, w} φ₁ h₁ = normExpNatTrans.{u, w} φ₂ h₂) : φ₁ = φ₂ := by
  ext a; let g : (normExpFunctor.{u, w} L).obj (ULift.{u} Bool) :=
    ⟨fun b ↦ if b.down then ⊤ else a, le_antisymm le_top (le_iSup_of_le (ULift.up true) le_rfl)⟩
  exact congrFun (congrArg Subtype.val
    (ConcreteCategory.congr_hom (congr_app heq (ULift.{u} Bool)) g)) (ULift.up false)

private lemma sigmaObjIso_inv_coprod_inv {I : Type w} (F : I → Type u ⥤ Type (max u w))
    (X : Type u) (i : I) (x : (F i).obj X) : (sigmaObjIso F X).inv
      ((Types.coproductIso (fun j ↦ (F j).obj X)).inv ⟨i, x⟩) = (Sigma.ι F i).app X x :=
  (congrArg (sigmaObjIso F X).inv (ConcreteCategory.congr_hom
    (Types.coproductIso_mk_comp_inv _ i) x)).trans
    (ConcreteCategory.congr_hom (ι_comp_sigmaObjIso_inv F X i) x)

private noncomputable def sigmaTypesIso {I : Type w} (F : I → Type u ⥤ Type (max u w))
    (G : Type u ⥤ Type (max u w)) (e : ∀ X : Type u, G.obj X ≃ Σ i : I, (F i).obj X)
    (he : ∀ {X Y : Type u} (f : X ⟶ Y) (g : G.obj X),
      e Y (G.map f g) = ⟨(e X g).1, (F (e X g).1).map f (e X g).2⟩) : G ≅ ∐ F :=
  NatIso.ofComponents (fun X ↦ (e X).toIso ≪≫
      (Types.coproductIso (fun i : I ↦ (F i).obj X)).symm ≪≫ (sigmaObjIso F X).symm)
    (fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro g
      simp only [Iso.trans_hom, Iso.symm_hom, types_comp_apply]
      change (sigmaObjIso F Y).inv ((Types.coproductIso _).inv (e Y (G.map f g))) =
        (∐ F).map f ((sigmaObjIso F X).inv ((Types.coproductIso _).inv (e X g)))
      rw [he f g, sigmaObjIso_inv_coprod_inv, sigmaObjIso_inv_coprod_inv]
      exact NatTrans.naturality_apply (Sigma.ι F _) f _)

private lemma sigmaTypesIso_inv_ι {I : Type w} (F : I → Type u ⥤ Type (max u w))
    (G : Type u ⥤ Type (max u w)) (e : ∀ X : Type u, G.obj X ≃ Σ i : I, (F i).obj X)
    (he : ∀ {X Y : Type u} (f : X ⟶ Y) (g : G.obj X), e Y (G.map f g) =
      ⟨(e X g).1, (F (e X g).1).map f (e X g).2⟩) (i : I) (X : Type u) (x : (F i).obj X) :
    (sigmaTypesIso F G e he).inv.app X ((Sigma.ι F i).app X x) = (e X).symm ⟨i, x⟩ := by
  have hhom : (sigmaTypesIso F G e he).hom.app X ((e X).symm ⟨i, x⟩) = (Sigma.ι F i).app X x := by
    change (sigmaObjIso F X).inv ((Types.coproductIso _).inv (e X ((e X).symm ⟨i, x⟩))) = _
    rw [(e X).apply_symm_apply]; exact sigmaObjIso_inv_coprod_inv F X i x
  rw [← hhom]
  exact ConcreteCategory.congr_hom (congr_app (sigmaTypesIso F G e he).hom_inv_id X) _

private lemma sigma_normExp_ext {L : Type w} [CompleteLattice L] {X : Type u} {a b : L}
    (hab : a = b) {u : (normExpFunctor.{u, w} (Set.Iic a)).obj X}
    {v : (normExpFunctor.{u, w} (Set.Iic b)).obj X} (h : ∀ x, (u.1 x : L) = (v.1 x : L)) :
    (⟨a, u⟩ : Σ l : L, (normExpFunctor.{u, w} (Set.Iic l)).obj X) = ⟨b, v⟩ := by
  subst hab; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun x ↦ Subtype.ext (h x))))

private def supExpSigmaEquiv (L : Type w) [CompleteLattice L] (X : Type u) :
    (supExpFunctor.{u, w} L).obj X ≃ Σ l : L, (normExpFunctor.{u, w} (Set.Iic l)).obj X where
  toFun φ := ⟨⨆ x, φ x, ⟨fun x ↦ ⟨φ x, le_iSup φ x⟩, Subtype.ext (by simp [Set.Iic.coe_iSup])⟩⟩
  invFun p x := (p.2.1 x).1; left_inv _ := rfl
  right_inv p := sigma_normExp_ext
    ((Set.Iic.coe_iSup p.2.1).symm.trans (congrArg Subtype.val p.2.2)) fun _ ↦ rfl

private lemma supExpSigmaEquiv_naturality {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : (supExpFunctor.{u, w} L).obj X) : supExpSigmaEquiv L Y
      ((supExpFunctor.{u, w} L).map f φ) = ⟨(supExpSigmaEquiv L X φ).1,
      (normExpFunctor.{u, w} (Set.Iic (supExpSigmaEquiv L X φ).1)).map f
        (supExpSigmaEquiv L X φ).2⟩ :=
  sigma_normExp_ext
    (le_antisymm (iSup_le fun _ ↦ iSup_le fun (a : {a // f a = _}) ↦ le_iSup φ a.1)
      (iSup_le fun a ↦ le_iSup_of_le (f a)
        (le_iSup (fun c : {c // f c = f a} ↦ φ c.1) ⟨a, rfl⟩))) fun b ↦
    (Set.Iic.coe_iSup (fun a : {a // f a = b} ↦ (supExpSigmaEquiv L _ φ).2.1 a.1)).symm

/-- Decomposition of `supExpFunctor L` as the coproduct of normalized exponentials over down-sets
`Set.Iic l`. -/
@[no_expose] noncomputable def supExpFunctorIsoSigmaNormExp (L : Type w) [CompleteLattice L] :
    supExpFunctor.{u, w} L ≅ ∐ fun l : L ↦ normExpFunctor.{u, w} (Set.Iic l) :=
  sigmaTypesIso _ _ (supExpSigmaEquiv L) supExpSigmaEquiv_naturality
@[simp] lemma supExpFunctorIsoSigmaNormExp_inv_app_ι_apply {L : Type w} [CompleteLattice L]
    (l : L) (X : Type u) (φ : (normExpFunctor.{u, w} (Set.Iic l)).obj X) :
    (supExpFunctorIsoSigmaNormExp.{u, w} L).inv.app X ((Sigma.ι (fun m : L ↦
      normExpFunctor.{u, w} (Set.Iic m)) l).app X φ) = fun x ↦ (φ.1 x).1 :=
  sigmaTypesIso_inv_ι _ _ (supExpSigmaEquiv L) supExpSigmaEquiv_naturality l X φ

/-- Every normalized exponential `normExpFunctor L` is taut. -/
theorem isTaut_normExpFunctor (L : Type w) [CompleteLattice L] :
    IsTaut (normExpFunctor.{u, w} L) :=
  let _ : IsTaut (normExpFunctor.{u, w} (Set.Iic (⊤ : L))) :=
    ((isTaut_sigma_iff (fun l : L ↦ normExpFunctor.{u, w} (Set.Iic l))).1
      (IsTaut.of_iso (supExpFunctorIsoSigmaNormExp.{u, w} L).symm)) ⊤
  IsTaut.of_iso (normExpFunctorIsoOfOrderIso.{u, w}
    (downsetOrderIsoTop (isTop_top : IsTop (⊤ : L)))).symm
instance instIsTautNormExpFunctor (L : Type w) [CompleteLattice L] :
    IsTaut (normExpFunctor.{u, w} L) := isTaut_normExpFunctor L

private lemma eval_normExp_eq {L : Type w} [CompleteLattice L] {F : Type u ⥤ Type (max u w)}
    {t₁ t₂ : F ⟶ normExpFunctor.{u, w} L} (h : t₁ = t₂) (X : Type u) (q : F.obj X) (x : X) :
    (t₁.app X q).1 x = (t₂.app X q).1 x :=
  congrArg (fun φ : (normExpFunctor L).obj X ↦ φ.1 x)
    (ConcreteCategory.congr_hom (congr_app h X) q)

private lemma nat_eval_normExp_eq {T : Type u ⥤ Type (max u w)} {M : Type w} [CompleteLattice M]
    (k : T ⟶ normExpFunctor.{u, w} M) {X Y : Type u} (h : X ⟶ Y) (q : T.obj X) (b : Y) :
    (⨆ a : {a // h a = b}, (k.app X q).1 a.1) = (k.app Y (T.map h q)).1 b :=
  (normExpFunctor_map_apply h (k.app X q) b).symm.trans
    (congrArg (fun φ : (normExpFunctor M).obj Y ↦ φ.1 b) (NatTrans.naturality_apply k h q).symm)

private noncomputable def normExpProdFanIsLimit (L₁ L₂ : Type w) [CompleteLattice L₁]
    [CompleteLattice L₂] : IsLimit (BinaryFan.mk
      (normExpNatTrans.{u, w} (⟨Prod.fst, Prod.fst_sSup⟩ : sSupHom (L₁ × L₂) L₁) rfl)
      (normExpNatTrans.{u, w} (⟨Prod.snd, Prod.snd_sSup⟩ : sSupHom (L₁ × L₂) L₂) rfl)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦
    { app X := ↾fun q ↦ ⟨fun x ↦ ((f.app X q).1 x, (g.app X q).1 x), Prod.ext
        (by simpa [Prod.fst_iSup] using (f.app X q).2)
        (by simpa [Prod.snd_iSup] using (g.app X q).2)⟩
      naturality {X Y} h := by
        apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; funext b
        exact Prod.ext ((nat_eval_normExp_eq f h q b).symm.trans (Prod.fst_iSup fun a :
            {a // h a = b} ↦ ((f.app X q).1 a.1, (g.app X q).1 a.1)).symm)
          ((nat_eval_normExp_eq g h q b).symm.trans (Prod.snd_iSup fun a :
            {a // h a = b} ↦ ((f.app X q).1 a.1, (g.app X q).1 a.1)).symm) })
    (fun _ _ ↦ by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl)
    (fun _ _ ↦ by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl)
    (fun _ _ _ h₁ h₂ ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext
      funext x; dsimp only [BinaryFan.mk_fst, BinaryFan.mk_snd] at h₁ h₂
      exact Prod.ext (eval_normExp_eq h₁ X q x) (eval_normExp_eq h₂ X q x))

/-- The binary product of normalized exponentials identifies with `normExpFunctor (L₁ × L₂)`. -/
@[no_expose] noncomputable def normExpProdIso (L₁ L₂ : Type w) [CompleteLattice L₁]
    [CompleteLattice L₂] :
    normExpFunctor.{u, w} L₁ ⨯ normExpFunctor.{u, w} L₂ ≅ normExpFunctor.{u, w} (L₁ × L₂) :=
  (limit.isLimit _).conePointUniqueUpToIso (normExpProdFanIsLimit L₁ L₂)
@[simp] lemma normExpProdIso_hom_app_apply {L₁ L₂ : Type w} [CompleteLattice L₁]
    [CompleteLattice L₂] (X : Type u)
    (p : (normExpFunctor.{u, w} L₁ ⨯ normExpFunctor.{u, w} L₂).obj X) (x : X) :
    ((normExpProdIso.{u, w} L₁ L₂).hom.app X p).1 x =
      (((Limits.prod.fst : normExpFunctor.{u, w} L₁ ⨯ _ ⟶ _).app X p).1 x,
       ((Limits.prod.snd : normExpFunctor.{u, w} L₁ ⨯ _ ⟶ _).app X p).1 x) :=
  Prod.ext (eval_normExp_eq ((limit.isLimit _).conePointUniqueUpToIso_hom_comp
    (normExpProdFanIsLimit L₁ L₂) ⟨WalkingPair.left⟩) X p x) (eval_normExp_eq
    ((limit.isLimit _).conePointUniqueUpToIso_hom_comp (normExpProdFanIsLimit L₁ L₂)
      ⟨WalkingPair.right⟩) X p x)
@[simp] lemma normExpProdIso_inv_fst_apply {L₁ L₂ : Type w} [CompleteLattice L₁]
    [CompleteLattice L₂] (X : Type u) (φ : (normExpFunctor.{u, w} (L₁ × L₂)).obj X) (x : X) :
    ((Limits.prod.fst : normExpFunctor.{u, w} L₁ ⨯ normExpFunctor.{u, w} L₂ ⟶ _).app X
      ((normExpProdIso.{u, w} L₁ L₂).inv.app X φ)).1 x = (φ.1 x).1 := eval_normExp_eq
  ((limit.isLimit _).conePointUniqueUpToIso_inv_comp (normExpProdFanIsLimit L₁ L₂)
    ⟨WalkingPair.left⟩) X φ x
@[simp] lemma normExpProdIso_inv_snd_apply {L₁ L₂ : Type w} [CompleteLattice L₁]
    [CompleteLattice L₂] (X : Type u) (φ : (normExpFunctor.{u, w} (L₁ × L₂)).obj X) (x : X) :
    ((Limits.prod.snd : normExpFunctor.{u, w} L₁ ⨯ normExpFunctor.{u, w} L₂ ⟶ _).app X
      ((normExpProdIso.{u, w} L₁ L₂).inv.app X φ)).1 x = (φ.1 x).2 := eval_normExp_eq
  ((limit.isLimit _).conePointUniqueUpToIso_inv_comp (normExpProdFanIsLimit L₁ L₂)
    ⟨WalkingPair.right⟩) X φ x

private noncomputable def normExpPiFanIsLimit {ι : Type w} (L : ι → Type w)
    [∀ i, CompleteLattice (L i)] : IsLimit (Fan.mk (normExpFunctor.{u, w} (∀ i, L i)) fun i ↦
      normExpNatTrans.{u, w} ⟨Function.eval i, fun _ ↦ sSup_apply_eq_sSup_image⟩ rfl) :=
  Fan.IsLimit.mk _ (fun s ↦
    { app X := ↾fun q ↦ ⟨fun x i ↦ ((s.proj i).app X q).1 x,
        funext fun i ↦ by simpa [iSup_apply] using ((s.proj i).app X q).2⟩
      naturality {X Y} f := by
        apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; funext b i
        refine (nat_eval_normExp_eq (s.proj i) f q b).symm.trans ?_
        change (⨆ a : {a // f a = b}, ((s.proj i).app X q).1 a.1) =
          ((normExpFunctor.{u, w} (∀ j, L j)).map f _).1 b i
        rw [normExpFunctor_map_apply, iSup_apply]; rfl })
    (fun _ _ ↦ by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl)
    (fun _ _ h ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext
      funext x i; exact eval_normExp_eq (h i) X q x)

/-- Indexed product compatibility for `normExpFunctor`: `(∏ᶜ i, (L i)^{[X]}) ≅ (∀ i, L i)^{[X]}`.
-/
@[no_expose] noncomputable def normExpPiIso {ι : Type w} (L : ι → Type w)
    [∀ i, CompleteLattice (L i)] :
    (∏ᶜ fun i : ι ↦ normExpFunctor.{u, w} (L i)) ≅ normExpFunctor.{u, w} (∀ i : ι, L i) :=
  (limit.isLimit _).conePointUniqueUpToIso (normExpPiFanIsLimit L)
@[simp] lemma normExpPiIso_hom_app_apply {ι : Type w} (L : ι → Type w)
    [∀ i, CompleteLattice (L i)] (X : Type u) (p : (∏ᶜ fun i : ι ↦
      normExpFunctor.{u, w} (L i)).obj X) (x : X) (i : ι) :
    ((normExpPiIso.{u, w} L).hom.app X p).1 x i =
      ((Pi.π (fun j ↦ normExpFunctor.{u, w} (L j)) i).app X p).1 x := eval_normExp_eq
  ((limit.isLimit _).conePointUniqueUpToIso_hom_comp (normExpPiFanIsLimit L) ⟨i⟩) X p x
@[simp] lemma normExpPiIso_inv_app_apply {ι : Type w} (L : ι → Type w)
    [∀ i, CompleteLattice (L i)] (X : Type u) (φ : (normExpFunctor.{u, w} (∀ i : ι, L i)).obj X)
    (x : X) (i : ι) : ((Pi.π (fun j ↦ normExpFunctor.{u, w} (L j)) i).app X
      ((normExpPiIso.{u, w} L).inv.app X φ)).1 x = φ.1 x i := eval_normExp_eq
  ((limit.isLimit _).conePointUniqueUpToIso_inv_comp (normExpPiFanIsLimit L) ⟨i⟩) X φ x

/-- Decomposition of `Fin (n + 1)` exponentials into normalized exponentials of `Fin (k + 1)`. -/
noncomputable def finOrdSupExpIso (n : ℕ) : supExpFunctor.{u, 0} (Fin (n + 1)) ≅
    ∐ fun k : Fin (n + 1) ↦ normExpFunctor.{u, 0} (Fin (k.val + 1)) :=
  supExpFunctorIsoSigmaNormExp.{u, 0} (Fin (n + 1)) ≪≫ HasColimit.isoOfNatIso
    (Discrete.natIso fun ⟨k⟩ ↦ normExpFunctorIsoOfOrderIso.{u, 0} (downsetFinOrderIso k))

end NormExpFunctor

section DirichletAndRepresentation

/-- A Dirichlet functor `∑_{i ∈ I} L_i^{[X]}` associated to a family of complete lattices. -/
def dirichletFunctor {I : Type v} (L : I → Type w) [∀ i, CompleteLattice (L i)] :
    Type u ⥤ Type (max u v w) where
  obj X := Σ i : I, (normExpFunctor.{u, w} (L i)).obj X
  map f := ↾fun p ↦ ⟨p.1, (normExpFunctor.{u, w} (L p.1)).map f p.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro p
    exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((normExpFunctor _).map_id _) p.2))
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro p
    exact Sigma.ext rfl
      (heq_of_eq (ConcreteCategory.congr_hom ((normExpFunctor _).map_comp f g) p.2))
theorem dirichletFunctor_obj {I : Type v} (L : I → Type w) [∀ i, CompleteLattice (L i)]
    (X : Type u) :
    (dirichletFunctor.{u, v, w} L).obj X = Σ i : I, (normExpFunctor.{u, w} (L i)).obj X := rfl
@[simp, grind =] lemma dirichletFunctor_map_apply {I : Type v} {L : I → Type w}
    [∀ i, CompleteLattice (L i)] {X Y : Type u} (f : X ⟶ Y)
    (p : (dirichletFunctor.{u, v, w} L).obj X) : (dirichletFunctor.{u, v, w} L).map f p =
      ⟨p.1, (normExpFunctor.{u, w} (L p.1)).map f p.2⟩ := rfl

/-- When `I : Type w`, `dirichletFunctor L` is naturally isomorphic to
`∐ i, normExpFunctor (L i)`. -/
@[no_expose] noncomputable def dirichletFunctorIsoSigma {I : Type w} (L : I → Type w)
    [∀ i, CompleteLattice (L i)] :
    dirichletFunctor.{u, w, w} L ≅ ∐ fun i : I ↦ normExpFunctor.{u, w} (L i) :=
  sigmaTypesIso _ _ (fun _ ↦ Equiv.refl _) (fun _ _ ↦ rfl)

/-- Every Dirichlet functor `dirichletFunctor L` is taut. -/
theorem isTaut_dirichletFunctor {I : Type v} (L : I → Type w) [∀ i, CompleteLattice (L i)] :
    IsTaut (dirichletFunctor.{u, v, w} L) := by
  refine (isTaut_types_iff (dirichletFunctor.{u, v, w} L)).2 ⟨?_, ?_⟩
  · rintro X Y f hf ⟨i₁, φ₁⟩ ⟨i₂, φ₂⟩ h; obtain rfl : i₁ = i₂ := congrArg Sigma.fst h
    exact congrArg (Sigma.mk i₁) (((isTaut_types_iff (normExpFunctor.{u, w} (L i₁))).1
      (isTaut_normExpFunctor (L i₁))).1 f hf (eq_of_heq (Sigma.ext_iff.mp h).2))
  · intro X Z f s; ext ⟨i, φ⟩
    have hr := Set.ext_iff.mp (((isTaut_types_iff (normExpFunctor.{u, w} (L i))).1
      (isTaut_normExpFunctor (L i))).2 f s)
    refine ⟨fun ⟨⟨j, ψ⟩, hj⟩ ↦ ?_, fun ⟨⟨j, η⟩, hj⟩ ↦ ?_⟩ <;>
      obtain rfl : j = i := congrArg Sigma.fst hj
    · obtain ⟨η, hη⟩ := (hr _).mp ⟨ψ, eq_of_heq (Sigma.ext_iff.mp hj).2⟩
      exact ⟨⟨j, η⟩, Sigma.ext rfl (heq_of_eq hη)⟩
    · obtain ⟨ψ, hψ⟩ := (hr _).mpr ⟨η, eq_of_heq (Sigma.ext_iff.mp hj).2⟩
      exact ⟨⟨j, ψ⟩, Sigma.ext rfl (heq_of_eq hψ)⟩
instance instIsTautDirichletFunctor {I : Type v} (L : I → Type w) [∀ i, CompleteLattice (L i)] :
    IsTaut (dirichletFunctor.{u, v, w} L) := isTaut_dirichletFunctor L

private noncomputable def sigmaTerminalEquiv {I : Type w₁} (F : I → Type u ⥤ Type v)
    [HasColimitsOfShape (Discrete I) (Type v)] (hF : ∀ i, IsConnectedTypes (F i)) :
    (∐ F).obj (⊤_ (Type u)) ≃ I :=
  let hU (i : I) :=
    Classical.choice ((isConnectedTypes_iff_nonempty_unique_terminal (F i)).1 (hF i))
  (sigmaObjIso F (⊤_ (Type u))).toEquiv.trans ((CofanTypes.equivOfIsColimit
    ((Cofan.isColimit_cofanTypes_iff _).2 ⟨coproductIsCoproduct _⟩)).symm.trans
      { toFun := Sigma.fst, invFun := fun i ↦ ⟨i, (hU i).default⟩
        left_inv := fun ⟨i, _⟩ ↦
          Sigma.ext rfl (heq_of_eq (@Subsingleton.elim _ (hU i).instSubsingleton _ _))
        right_inv := fun _ ↦ rfl })

private lemma sigmaTerminalEquiv_apply {I : Type w₁} (F : I → Type u ⥤ Type v)
    [HasColimitsOfShape (Discrete I) (Type v)] (hF : ∀ i, IsConnectedTypes (F i)) (i : I)
    {X : Type u} (x : (F i).obj X) :
    sigmaTerminalEquiv F hF ((∐ F).map (terminal.from X) ((Sigma.ι F i).app X x)) = i := by
  rw [← NatTrans.naturality_apply (Sigma.ι F i) (terminal.from X) x]
  change Sigma.fst ((CofanTypes.equivOfIsColimit ((Cofan.isColimit_cofanTypes_iff _).2
    ⟨coproductIsCoproduct _⟩)).symm ((sigmaObjIso F (⊤_ (Type u))).hom
      ((Sigma.ι F i).app (⊤_ (Type u)) _))) = i
  rw [← types_comp_apply ((Sigma.ι F i).app (⊤_ (Type u))) (sigmaObjIso F (⊤_ (Type u))).hom,
    ι_comp_sigmaObjIso_hom]
  exact congrArg Sigma.fst (CofanTypes.equivOfIsColimit_symm_apply _ i _)

private lemma sigma_ι_app_inj {I : Type w₁} (F : I → Type u ⥤ Type v)
    [HasColimitsOfShape (Discrete I) (Type v)] (i : I) (X : Type u) :
    Function.Injective ((Sigma.ι F i).app X) := fun _ _ h ↦
  Cofan.inj_injective_of_isColimit (coproductIsCoproduct fun r ↦ (F r).obj X) i <| by
    change Sigma.ι (fun r ↦ (F r).obj X) i _ = Sigma.ι (fun r ↦ (F r).obj X) i _
    rw [← ι_comp_sigmaObjIso_hom F X i, types_comp_apply, types_comp_apply, h]

private lemma sigma_iso_lift {I : Type w₁} {J : Type w₂} (F : I → Type u ⥤ Type v)
    (G : J → Type u ⥤ Type v) [HasColimitsOfShape (Discrete I) (Type v)]
    [HasColimitsOfShape (Discrete J) (Type v)] (hF : ∀ i, IsConnectedTypes (F i))
    (hG : ∀ j, IsConnectedTypes (G j)) (t : (∐ F) ⟶ (∐ G)) (α : I → J)
    (hα : ∀ r, α r = sigmaTerminalEquiv G hG
      (t.app (⊤_ (Type u)) ((sigmaTerminalEquiv F hF).symm r))) (i : I) {X : Type u}
    (x : (F i).obj X) : ∃ y : (G (α i)).obj X,
      (Sigma.ι G (α i)).app X y = t.app X ((Sigma.ι F i).app X x) := by
  obtain ⟨k, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (coproductIsCoproduct fun j ↦ (G j).obj X)
    ((sigmaObjIso G X).hom (t.app X ((Sigma.ι F i).app X x)))
  have hz : (Sigma.ι G k).app X y = t.app X ((Sigma.ι F i).app X x) := by
    have hy' := congrArg (sigmaObjIso G X).inv hy; dsimp [Cofan.inj] at hy'
    rwa [← types_comp_apply _ (sigmaObjIso G X).inv, ι_comp_sigmaObjIso_inv,
      ← types_comp_apply (sigmaObjIso G X).hom (sigmaObjIso G X).inv, Iso.hom_inv_id] at hy'
  have hk : k = α i := by
    rw [hα i, ← sigmaTerminalEquiv_apply G hG k y, hz,
      ← NatTrans.naturality_apply t (terminal.from X),
      (sigmaTerminalEquiv F hF).symm_apply_eq.mpr (sigmaTerminalEquiv_apply F hF i x).symm]
  subst hk; exact ⟨y, hz⟩

/-- An isomorphism between coproducts of connected functors `Type u ⥤ Type v` induces a
bijection of index sets matching isomorphic summands. -/
theorem iso_sigma_of_isConnectedTypes {I : Type w₁} {J : Type w₂} (F : I → Type u ⥤ Type v)
    (G : J → Type u ⥤ Type v) [HasColimitsOfShape (Discrete I) (Type v)]
    [HasColimitsOfShape (Discrete J) (Type v)] (hF : ∀ i, IsConnectedTypes (F i))
    (hG : ∀ j, IsConnectedTypes (G j)) (e : ∐ F ≅ ∐ G) :
    ∃ α : I ≃ J, ∀ i, Nonempty (F i ≅ G (α i)) := by
  classical
  let α : I ≃ J := ((sigmaTerminalEquiv F hF).symm.trans (e.app (⊤_ (Type u))).toEquiv).trans
    (sigmaTerminalEquiv G hG)
  have himgF (i : I) {X : Type u} (x : (F i).obj X) :=
    sigma_iso_lift F G hF hG e.hom α (fun _ ↦ rfl) i x
  have himgG (j : J) {X : Type u} (y : (G j).obj X) :=
    sigma_iso_lift G F hG hF e.inv α.symm (fun _ ↦ rfl) j y
  have hcast : ∀ {X : Type u} {a b : I} (hab : a = b) (w : (F a).obj X),
      (Sigma.ι F b).app X (hab ▸ w) = (Sigma.ι F a).app X w := by rintro _ a _ rfl _; rfl
  refine ⟨α, fun i ↦ ⟨NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x ↦ (himgF i x).choose
      invFun := fun y ↦ α.symm_apply_apply i ▸ (himgG (α i) y).choose
      left_inv := fun x ↦ sigma_ι_app_inj F i X <| by
        rw [hcast (α.symm_apply_apply i), (himgG (α i) (himgF i x).choose).choose_spec,
          (himgF i x).choose_spec]; exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id X) _
      right_inv := fun y ↦ sigma_ι_app_inj G (α i) X <| by
        rw [(himgF i _).choose_spec, hcast (α.symm_apply_apply i), (himgG (α i) y).choose_spec]
        exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id X) _ }) (fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro x; apply sigma_ι_app_inj G (α i) Y
      calc (Sigma.ι G (α i)).app Y (himgF i ((F i).map f x)).choose
          = e.hom.app Y ((Sigma.ι F i).app Y ((F i).map f x)) := (himgF i _).choose_spec
        _ = (∐ G).map f (e.hom.app X ((Sigma.ι F i).app X x)) := by
            rw [NatTrans.naturality_apply (Sigma.ι F i) f x, NatTrans.naturality_apply e.hom f _]
        _ = (∐ G).map f ((Sigma.ι G (α i)).app X (himgF i x).choose) := by
            rw [(himgF i x).choose_spec]
        _ = (Sigma.ι G (α i)).app Y ((G (α i)).map f (himgF i x).choose) :=
            (NatTrans.naturality_apply (Sigma.ι G (α i)) f _).symm)⟩⟩

private lemma mem_range_normExp_subtype_iff {L : Type w} [CompleteLattice L] {X : Type u}
    (s : Set X) (φ : (normExpFunctor.{u, w} L).obj X) : φ ∈ Set.range
      ((normExpFunctor.{u, w} L).map (↾(Subtype.val : s → X))) ↔ ∀ x ∉ s, φ.1 x = ⊥ := by
  classical
  refine ⟨fun ⟨_, hψ⟩ x hx ↦ ?_, fun hbot ↦ ?_⟩
  · rw [← congrArg (fun g : (normExpFunctor.{u, w} L).obj X ↦ g.1 x) hψ, normExpFunctor_map_apply]
    exact iSup_eq_bot.mpr fun a ↦ absurd (a.2 ▸ a.1.2) hx
  · refine ⟨⟨fun x ↦ φ.1 x.1, le_antisymm le_top <| φ.2.symm.trans_le <| iSup_le fun x ↦
      if hx : x ∈ s then le_iSup (fun y : s ↦ φ.1 y.1) ⟨x, hx⟩ else (hbot x hx) ▸ bot_le⟩,
      Subtype.ext (funext fun x ↦ ?_)⟩
    by_cases hx : x ∈ s; · exact iSup_subtype_val_eq φ.1 hx
    · rw [hbot x hx]; exact iSup_eq_bot.mpr fun a ↦ absurd (a.2 ▸ a.1.2) hx

/-- `normExpNatTrans φ hφ` is a taut natural transformation iff `φ` reflects `⊥`. -/
theorem isTautNatTrans_normExpNatTrans_iff {L M : Type w}
    [CompleteLattice L] [CompleteLattice M] (φ : sSupHom L M) (hφ : φ ⊤ = ⊤) :
    IsTautNatTrans (normExpNatTrans.{u, w} φ hφ) ↔ ∀ a : L, φ a = ⊥ → a = ⊥ := by
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  refine ⟨fun h a ha ↦ ?_, fun hrefl Y s ↦ ?_⟩
  · let s : Set (ULift.{u} Bool) := {ULift.up false}
    let g : (normExpFunctor.{u, w} L).obj (ULift.{u} Bool) := ⟨fun b ↦ if b.down then a else ⊤,
      le_antisymm le_top (le_iSup_of_le (ULift.up false) le_rfl)⟩
    have hgM : (normExpNatTrans.{u, w} φ hφ).app (ULift.{u} Bool) g ∈
        Set.range ((normExpFunctor.{u, w} M).map (↾(Subtype.val : s → ULift.{u} Bool))) :=
      (mem_range_normExp_subtype_iff s _).2 fun ⟨b⟩ hx ↦ by
        cases b <;> [exact absurd rfl hx; exact ha]
    exact (mem_range_normExp_subtype_iff s g).1 (h s ▸ hgM) (ULift.up true) (by simp [s])
  · ext φ₀; rw [Set.mem_preimage, mem_range_normExp_subtype_iff, mem_range_normExp_subtype_iff]
    exact ⟨fun h x hx ↦ by rw [normExpNatTrans_app_apply, h x hx, map_bot],
      fun h x hx ↦ hrefl _ (h x hx)⟩

private def normExpPair {L : Type w} [CompleteLattice L] (a b : L) (hab : a ⊔ b = ⊤) :
    (normExpFunctor.{u, w} L).obj (ULift.{u} Bool) :=
  ⟨fun x ↦ if x.down then b else a, le_antisymm le_top <| hab.symm.trans_le <|
    sup_le (le_iSup_of_le (ULift.up false) le_rfl) (le_iSup_of_le (ULift.up true) le_rfl)⟩

private lemma iSup_ne_sup_self {L : Type w} [CompleteLattice L] {X : Type u} (g : X → L)
    (hg : iSup g = ⊤) (x : X) : g x ⊔ (⨆ y : {y // y ≠ x}, g y.1) = ⊤ := by
  classical exact le_antisymm le_top <| hg.symm.trans_le <| iSup_le fun y ↦
    if hy : y = x then hy ▸ le_sup_left
    else le_trans (le_iSup (fun z : {z // z ≠ x} ↦ g z.1) ⟨y, hy⟩) le_sup_right

private lemma normExp_alpha_eval {L : Type w} [CompleteLattice L] {X : Type u} [DecidableEq X]
    (g : (normExpFunctor.{u, w} L).obj X) (x : X) :
    let α : X ⟶ ULift.{u} Bool := ↾fun y ↦ if y = x then ULift.up false else ULift.up true
    ((normExpFunctor.{u, w} L).map α g).1 (ULift.up false) = g.1 x ∧
    ((normExpFunctor.{u, w} L).map α g).1 (ULift.up true) = ⨆ y : {y // y ≠ x}, g.1 y.1 := by
  refine ⟨le_antisymm (iSup_le fun c ↦ le_of_eq (congrArg g.1 <| by_contra fun hne ↦
      Bool.noConfusion (congrArg ULift.down ((ite_eq_right hne).symm.trans c.2))))
      (le_iSup_of_le ⟨x, ite_eq_left rfl⟩ le_rfl),
    le_antisymm (iSup_le fun c ↦ le_iSup (fun z : {z // z ≠ x} ↦ g.1 z.1) ⟨c.1, fun he ↦
      Bool.noConfusion (congrArg ULift.down ((ite_eq_left he).symm.trans c.2))⟩)
      (iSup_le fun y ↦ le_iSup_of_le ⟨y.1, ite_eq_right y.2⟩ le_rfl)⟩

private lemma normExp_swap_apply {N : Type w} [CompleteLattice N]
    (g : (normExpFunctor.{u, w} N).obj (ULift.{u} Bool)) (c : Bool) :
    ((normExpFunctor.{u, w} N).map (↾fun x : ULift.{u} Bool ↦ ULift.up (!x.down)) g).1
      (ULift.up c) = g.1 (ULift.up (!c)) :=
  le_antisymm (iSup_le fun ⟨⟨b⟩, hc⟩ ↦ by cases b <;> cases c <;> simp at hc ⊢)
    (le_iSup_of_le ⟨ULift.up (!c), congrArg ULift.up (Bool.not_not c)⟩ le_rfl)

/-- Representation theorem for natural transformations between normalized exponentials:
when `L` is `u`-small, every `t : L^{[X]} ⟶ M^{[X]}` is `normExpNatTrans φ hφ` for a unique
top-preserving `sSupHom` `φ : sSupHom L M`. -/
theorem existsUnique_sSupHom_of_natTrans_normExp {L M : Type w}
    [CompleteLattice L] [CompleteLattice M] [Small.{u} L]
    (t : normExpFunctor.{u, w} L ⟶ normExpFunctor.{u, w} M) :
    ∃! φ : sSupHom L M, ∃ hφ : φ ⊤ = ⊤, normExpNatTrans.{u, w} φ hφ = t := by
  classical
  let f (a b : L) (hab : a ⊔ b = ⊤) : M :=
    (t.app (ULift.{u} Bool) (normExpPair a b hab)).1 (ULift.up false)
  have hfcong : ∀ {a₁ a₂ b₁ b₂ : L}, a₁ = a₂ → b₁ = b₂ → ∀ h₁ h₂, f a₁ b₁ h₁ = f a₂ b₂ h₂ := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  let swap : ULift.{u} Bool ⟶ ULift.{u} Bool := ↾fun x ↦ ULift.up (!x.down)
  have ht2 (a b : L) (hab : a ⊔ b = ⊤) : (t.app (ULift.{u} Bool)
      (normExpPair a b hab)).1 (ULift.up true) = f b a (by rw [sup_comm, hab]) := by
    have hswapL : (normExpFunctor.{u, w} L).map swap (normExpPair a b hab) =
        normExpPair b a (by rw [sup_comm, hab]) := Subtype.ext <| funext fun ⟨b'⟩ ↦
      (normExp_swap_apply (normExpPair a b hab) b').trans (by cases b' <;> rfl)
    exact (normExp_swap_apply _ false).symm.trans ((congrArg (fun g : (normExpFunctor M).obj _ ↦
      g.1 (ULift.up false)) (NatTrans.naturality_apply t swap (normExpPair a b hab)).symm).trans
      (congrArg (fun g : (normExpFunctor M).obj _ ↦ g.1 (ULift.up false))
        (congrArg (t.app (ULift.{u} Bool)) hswapL)))
  have hf_sup (a b : L) (hab : a ⊔ b = ⊤) : f a b hab ⊔ f b a (by rw [sup_comm, hab]) = ⊤ := by
    have h := (t.app (ULift.{u} Bool) (normExpPair a b hab)).2; rw [← ht2 a b hab]
    exact le_antisymm le_top <| h.symm.trans_le <|
      iSup_le fun x ↦ by rcases x with ⟨_ | _⟩ <;> first | exact le_sup_left | exact le_sup_right
  have heq2 {X : Type u} [DecidableEq X] (g : (normExpFunctor.{u, w} L).obj X) (x : X) :
      (t.app X g).1 x = f (g.1 x) (⨆ y : {y // y ≠ x}, g.1 y.1) (iSup_ne_sup_self g.1 g.2 x) ∧
      (⨆ y : {y // y ≠ x}, (t.app X g).1 y.1) = f (⨆ y : {y // y ≠ x}, g.1 y.1) (g.1 x)
        (by rw [sup_comm]; exact iSup_ne_sup_self g.1 g.2 x) := by
    let α : X ⟶ ULift.{u} Bool := ↾fun y ↦ if y = x then ULift.up false else ULift.up true
    have hαL : (normExpFunctor.{u, w} L).map α g =
        normExpPair (g.1 x) (⨆ y : {y // y ≠ x}, g.1 y.1) (iSup_ne_sup_self g.1 g.2 x) :=
      Subtype.ext <| funext fun b ↦ by
        rcases b with ⟨_ | _⟩; exacts [(normExp_alpha_eval g x).1, (normExp_alpha_eval g x).2]
    have hnat := ConcreteCategory.congr_hom (t.naturality α) g
    have h0 := congrArg (fun h : (normExpFunctor.{u, w} M).obj _ ↦ h.1 (ULift.up false)) hnat
    have h1 := congrArg (fun h : (normExpFunctor.{u, w} M).obj _ ↦ h.1 (ULift.up true)) hnat
    dsimp only [α, types_comp_apply] at h0 h1
    rw [(normExp_alpha_eval (t.app X g) x).1, hαL] at h0
    rw [(normExp_alpha_eval (t.app X g) x).2, hαL] at h1
    exact ⟨h0.symm, h1.symm.trans (ht2 _ _ _)⟩
  have heq3 {X : Type u} (μ : X → L) (l : L) (hl : (⨆ x, μ x) ⊔ l = ⊤) :
      f (⨆ x, μ x) l hl = ⨆ x : X, f (μ x) (l ⊔ ⨆ y : {y // y ≠ x}, μ y.1) (le_antisymm le_top <|
        hl.symm.trans_le <| sup_le (iSup_le fun y ↦ if hy : y = x then hy ▸ le_sup_left
          else le_trans (le_iSup (fun z : {z // z ≠ x} ↦ μ z.1) ⟨y, hy⟩)
            (le_trans le_sup_right le_sup_right)) (le_trans le_sup_left le_sup_right)) := by
    let g : (normExpFunctor.{u, w} L).obj (X ⊕ PUnit.{u + 1}) :=
      ⟨Sum.elim μ (fun _ ↦ l), le_antisymm le_top <| hl.symm.trans_le <| sup_le
        (iSup_le fun x ↦ le_iSup_of_le (Sum.inl x) le_rfl)
        (le_iSup_of_le (Sum.inr PUnit.unit) le_rfl)⟩
    have hrest : (⨆ y : {y // y ≠ Sum.inr PUnit.unit}, g.1 y.1) = ⨆ x, μ x := by
      refine le_antisymm (iSup_le fun ⟨x, hx⟩ ↦ ?_)
        (iSup_le fun x ↦ le_iSup (fun z : {z // z ≠ _} ↦ g.1 z.1) ⟨Sum.inl x, by simp⟩)
      rcases x with x | x
      · exact le_iSup μ x
      · exact absurd (congrArg Sum.inr (Subsingleton.elim x PUnit.unit)) hx
    have hrestX (x : X) : (⨆ y : {y // y ≠ Sum.inl x}, g.1 y.1) =
        l ⊔ ⨆ y : {y // y ≠ x}, μ y.1 := by
      refine le_antisymm (iSup_le fun ⟨y', hy⟩ ↦ ?_) (sup_le
        (le_iSup (fun z : {z // z ≠ _} ↦ g.1 z.1) ⟨Sum.inr PUnit.unit, by simp⟩)
        (iSup_le fun y ↦ le_iSup (fun z : {z // z ≠ _} ↦ g.1 z.1)
          ⟨Sum.inl y.1, fun h ↦ y.2 (Sum.inl.inj h)⟩))
      rcases y' with y' | _
      · exact le_trans (le_iSup (fun z : {z // z ≠ x} ↦ μ z.1)
          ⟨y', fun h ↦ hy (congrArg Sum.inl h)⟩) le_sup_right
      · exact le_sup_left
    have hl' : (⨆ y : {y // y ≠ Sum.inr PUnit.unit}, g.1 y.1) ⊔ l = ⊤ := hrest ▸ hl
    have hstep : f (⨆ x, μ x) l hl = ⨆ x : X, (t.app (X ⊕ PUnit.{u + 1}) g).1 (Sum.inl x) := by
      rw [← hfcong hrest rfl hl' hl,
        ← (heq2 g (Sum.inr PUnit.unit)).2.trans (hfcong rfl rfl _ hl')]
      refine le_antisymm (iSup_le fun ⟨x, hx⟩ ↦ ?_)
        (iSup_le fun x ↦ le_iSup (fun z : {z // z ≠ _} ↦ (t.app _ g).1 z.1) ⟨Sum.inl x, by simp⟩)
      rcases x with x | x
      · exact le_iSup (fun z ↦ (t.app _ g).1 (Sum.inl z)) x
      · exact absurd (congrArg Sum.inr (Subsingleton.elim x PUnit.unit)) hx
    rw [hstep]; exact iSup_congr fun x ↦ (heq2 g (Sum.inl x)).1.trans (hfcong rfl (hrestX x) _ _)
  let φ₀ : L → M := fun a ↦ f a ⊤ (sup_top_eq a)
  have hφ₀_top : φ₀ ⊤ = ⊤ := by simpa [φ₀] using hf_sup ⊤ ⊤ (top_sup_eq ⊤)
  have hφ₀_sSup (s : Set L) : φ₀ (sSup s) = sSup (φ₀ '' s) := by
    let μ : Shrink.{u} ↥s → L := fun x ↦ ((equivShrink ↥s).symm x).1
    rw [sSup_eq_iSup', sSup_image', ← (equivShrink ↥s).symm.iSup_comp (g := Subtype.val),
      ← (equivShrink ↥s).symm.iSup_comp (g := fun y : ↥s ↦ φ₀ y.1)]
    simpa [φ₀, top_sup_eq] using heq3 μ ⊤ (sup_top_eq (⨆ x, μ x))
  have hindep (a c : L) (hac : a ⊔ c = ⊤) : f a c hac = φ₀ a := by
    let μ : ULift.{u} Bool → L := fun _ ↦ a
    have hy (x : ULift.{u} Bool) : (⨆ y : {y // y ≠ x}, μ y.1) = a := by
      have : Nonempty {y // y ≠ x} := by
        rcases x with ⟨_ | _⟩
        · exact ⟨⟨ULift.up true, by simp⟩⟩
        · exact ⟨⟨ULift.up false, by simp⟩⟩
      exact iSup_const
    have hμx (x : ULift.{u} Bool) : μ x ⊔ (c ⊔ ⨆ y : {y // y ≠ x}, μ y.1) = ⊤ := by
      dsimp [μ]; rw [hy x, sup_comm c a, ← sup_assoc, sup_idem, hac]
    have hterm (x : ULift.{u} Bool) : f (μ x) (c ⊔ ⨆ y : {y // y ≠ x}, μ y.1) (hμx x) = φ₀ a :=
      hfcong rfl (by rw [hy x, sup_comm, hac]) _ (sup_top_eq a)
    exact (hfcong (by simp [μ]) rfl (by simpa [μ] using hac) hac).symm.trans
      ((heq3 μ c _).trans (by simp_rw [hterm]; exact iSup_const))
  refine ⟨⟨φ₀, hφ₀_sSup⟩, ⟨hφ₀_top, ?_⟩, fun ψ ⟨_, hEq⟩ ↦
    normExpNatTrans_injective (h₂ := hφ₀_top) (hEq.trans ?_)⟩ <;>
  · apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro g
    apply Subtype.ext; funext x; rw [normExpNatTrans_app_apply]
    first | exact ((heq2 g x).1.trans (hindep _ _ _)).symm
          | exact (heq2 g x).1.trans (hindep _ _ _)

/-- If `L^{[X]} ≅ M^{[X]}` (with `L, M` `u`-small), then `L` and `M` are order-isomorphic. -/
theorem nonempty_orderIso_of_normExp_iso {L M : Type w} [CompleteLattice L] [CompleteLattice M]
    [Small.{u} L] [Small.{u} M] (e : normExpFunctor.{u, w} L ≅ normExpFunctor.{u, w} M) :
    Nonempty (L ≃o M) := by
  obtain ⟨φ, ⟨hφ, hEqφ⟩, _⟩ := existsUnique_sSupHom_of_natTrans_normExp.{u, w} e.hom
  obtain ⟨ψ, ⟨hψ, hEqψ⟩, _⟩ := existsUnique_sSupHom_of_natTrans_normExp.{u, w} e.inv
  have hcomp₁ : ψ.comp φ = sSupHom.id L := normExpNatTrans_injective.{u, w} (h₂ := rfl)
    (by rw [normExpNatTrans_comp φ hφ ψ hψ, hEqφ, hEqψ, e.hom_inv_id, ← normExpNatTrans_id])
  have hcomp₂ : φ.comp ψ = sSupHom.id M := normExpNatTrans_injective.{u, w} (h₂ := rfl)
    (by rw [normExpNatTrans_comp ψ hψ φ hφ, hEqψ, hEqφ, e.inv_hom_id, ← normExpNatTrans_id])
  exact ⟨OrderIso.ofHomInv ⟨φ, OrderHomClass.monotone φ⟩ ⟨ψ, OrderHomClass.monotone ψ⟩
    (by ext y; exact congrArg (fun f : sSupHom M M ↦ f y) hcomp₂)
    (by ext x; exact congrArg (fun f : sSupHom L L ↦ f x) hcomp₁)⟩

/-- A bijection `α : L ≃ M` matching isomorphic down-sets `Set.Iic l ≃o Set.Iic (α l)` induces
a natural isomorphism `supExpFunctor L ≅ supExpFunctor M`. -/
theorem nonempty_iso_supExpFunctor_of_downset_equiv {L M : Type w}
    [CompleteLattice L] [CompleteLattice M]
    (h : ∃ α : L ≃ M, ∀ l : L, Nonempty (Set.Iic l ≃o Set.Iic (α l))) :
    Nonempty (supExpFunctor.{u, w} L ≅ supExpFunctor.{u, w} M) := by
  classical obtain ⟨α, hα⟩ := h
  let G : M → Type u ⥤ Type (max u w) := fun m ↦ normExpFunctor.{u, w} (Set.Iic m)
  let e₁ : (∐ fun l : L ↦ normExpFunctor.{u, w} (Set.Iic l)) ≅ (∐ fun l : L ↦ G (α l)) :=
    HasColimit.isoOfNatIso (Discrete.natIso fun ⟨l⟩ ↦
      normExpFunctorIsoOfOrderIso.{u, w} (Classical.choice (hα l)))
  let e₂ : (∐ fun l : L ↦ G (α l)) ≅ ∐ G :=
    { hom := Sigma.desc fun l ↦ Sigma.ι G (α l)
      inv := Sigma.desc fun m ↦
        eqToHom (congrArg G (α.apply_symm_apply m).symm) ≫ Sigma.ι (fun l ↦ G (α l)) (α.symm m)
      hom_inv_id := Sigma.hom_ext _ _ fun l ↦ by
        simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
        have h : ∀ {a b : L}, a = b → ∀ hα : α a = α b, eqToHom (congrArg G hα.symm) ≫
            Sigma.ι (fun x ↦ G (α x)) a = Sigma.ι (fun x ↦ G (α x)) b := by rintro a _ rfl _; simp
        exact h (α.symm_apply_apply l) (α.apply_symm_apply (α l))
      inv_hom_id := Sigma.hom_ext _ _ fun m ↦ by
        simp only [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
        have h : ∀ {a b : M} (hab : a = b), eqToHom (congrArg G hab.symm) ≫ Sigma.ι G a =
            Sigma.ι G b := by rintro a _ rfl; simp
        exact h (α.apply_symm_apply m) }
  exact ⟨supExpFunctorIsoSigmaNormExp.{u, w} L ≪≫ e₁ ≪≫ e₂ ≪≫
    (supExpFunctorIsoSigmaNormExp.{u, w} M).symm⟩

/-- Characterization of isomorphisms between covariant sup-lattice exponentials. -/
theorem nonempty_iso_supExpFunctor_iff {L M : Type w} [CompleteLattice L] [CompleteLattice M]
    [Small.{u} L] [Small.{u} M] : Nonempty (supExpFunctor.{u, w} L ≅ supExpFunctor.{u, w} M) ↔
      ∃ α : L ≃ M, ∀ l : L, Nonempty (Set.Iic l ≃o Set.Iic (α l)) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, nonempty_iso_supExpFunctor_of_downset_equiv.{u, w}⟩
  obtain ⟨α, hα⟩ := iso_sigma_of_isConnectedTypes
    (fun l : L ↦ normExpFunctor.{u, w} (Set.Iic l))
    (fun m : M ↦ normExpFunctor.{u, w} (Set.Iic m))
    (fun l ↦ isConnectedTypes_normExpFunctor (Set.Iic l))
    (fun m ↦ isConnectedTypes_normExpFunctor (Set.Iic m))
    ((supExpFunctorIsoSigmaNormExp.{u, w} L).symm ≪≫ e ≪≫ supExpFunctorIsoSigmaNormExp.{u, w} M)
  exact ⟨α, fun l ↦ (hα l).elim nonempty_orderIso_of_normExp_iso.{u, w}⟩

/-- The comb lattices `combLatticeL` and `combLatticeM` have isomorphic covariant exponentials. -/
theorem nonempty_iso_supExpFunctor_combLatticeL_combLatticeM :
    Nonempty (supExpFunctor.{u, 0} combLatticeL ≅ supExpFunctor.{u, 0} combLatticeM) :=
  nonempty_iso_supExpFunctor_of_downset_equiv exists_bij_downset_combLatticeL_combLatticeM

/-- Explicit witness pair of complete lattices with isomorphic covariant exponentials that are not
order-isomorphic. -/
theorem exists_iso_supExpFunctor_not_orderIso :
    ∃ (L M : Type) (_ : CompleteLattice L) (_ : CompleteLattice M),
      Nonempty (supExpFunctor.{u, 0} L ≅ supExpFunctor.{u, 0} M) ∧ IsEmpty (L ≃o M) :=
  ⟨combLatticeL, combLatticeM, inferInstance, inferInstance,
    nonempty_iso_supExpFunctor_combLatticeL_combLatticeM,
    not_nonempty_orderIso_combLatticeL_combLatticeM⟩

end DirichletAndRepresentation

end Papers.arxiv_2407_21129

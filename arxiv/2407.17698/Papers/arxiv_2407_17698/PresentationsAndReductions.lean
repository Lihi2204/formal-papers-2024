module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17698.QuotientsAndCongruences

import Mathlib.Data.Set.Finite.Lattice

/-!
# Basic Presentation Isomorphisms, Generator Substitution, and Pair Support

Formalization under standard Lean axioms of the basic presentation and free-product examples,
generator substitution and elimination homomorphisms, and the pair-support decomposition operator
in Section 7 (*Presentations*) of Carles Cardó, *Equidecomposable magmas*, Algebra Universalis
81, 57 (2020), `arXiv:2407.17698v1` (`equi.tex`).

## Main declarations

- **Basic presentation and free-product isomorphisms**:
  `AddMagma.PresentedEquidec.emptyEquivFree`, `AddMagma.PresentedEquidec.selfAddEquivPUnit`,
  `AddMagma.EquidecFreeProd.freeEquivSum`, `AddMagma.PresentedEquidec.elimGenEquiv`.
- **Generator substitution and subtype elimination**:
  `FreeAddMagma.substGen`, `FreeAddMagma.substGen_eq_self_of_notMem_varSet`,
  `FreeAddMagma.substGenProd`, `FreeAddMagma.liftNotMemVarSet`, `FreeAddMagma.elimGenHom`,
  `FreeAddMagma.map_val_elimGenHom`.
- **Pair generator support and closed-congruence invariance**:
  `FreeAddMagma.pairSupport`, `FreeAddMagma.pairSupport_finite`,
  `FreeAddMagma.pairSupport_subset_indecSet`, `FreeAddMagma.mem_closure_pairSupport`,
  `FreeAddMagma.pairMaxLength`, `FreeAddMagma.pairMaxLength_lt_of_notMem_indecSet`,
  `FreeAddMagma.closedAddConGen_iff_forall_pairSupport`, `FreeAddMagma.pairSupportSet`,
  `FreeAddMagma.closedAddConGen_pairSupportSet`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`), Section 7
(`\label{Presentations}`, lines 778–826):
- Example 7.4(1) (lines 780–787): `AddMagma.PresentedEquidec.emptyEquivFree`,
  `AddMagma.PresentedEquidec.selfAddEquivPUnit`, `AddMagma.EquidecFreeProd.freeEquivSum`.
- Notation 7.5 (lines 819–826): `FreeAddMagma.substGen`, `FreeAddMagma.substGenProd`,
  `FreeAddMagma.pairSupport`, `FreeAddMagma.pairSupportSet`,
  `FreeAddMagma.closedAddConGen_pairSupportSet`.
- Generator-elimination isomorphism supporting transformations (VI)–(VII) of Definition 7.6 and
  Lemma 7.7 (lines 861–903): `FreeAddMagma.liftNotMemVarSet`, `FreeAddMagma.elimGenHom`,
  `AddMagma.PresentedEquidec.elimGenEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17698

universe u

/-! ### 1. Basic Presentation and Free-Product Isomorphisms -/

namespace AddMagma

namespace PresentedEquidec

/-- The empty-relation presentation $\langle A \mid \emptyset \rangle_\boxminus$ is canonically
isomorphic to the free additive magma `FreeAddMagma A`. -/
def emptyEquivFree (A : Type u) : PresentedEquidec A ∅ ≃+ FreeAddMagma A :=
  let toHom : PresentedEquidec A ∅ →ₙ+ FreeAddMagma A :=
    lift ∅ _root_.FreeAddMagma.of fun _ hp ↦ False.elim hp
  let invHom : FreeAddMagma A →ₙ+ PresentedEquidec A ∅ := mk ∅
  have hleft : invHom.comp toHom = AddHom.id _ := hom_ext fun _ ↦ rfl
  have hright : toHom.comp invHom = AddHom.id _ := by ext a; rfl
  { toFun := toHom, invFun := invHom, left_inv := fun q ↦ DFunLike.congr_fun hleft q,
    right_inv := fun x ↦ DFunLike.congr_fun hright x, map_add' := map_add toHom }

@[simp, grind =] theorem emptyEquivFree_mk (A : Type u) (x : FreeAddMagma A) :
    emptyEquivFree A (mk ∅ x) = x := (emptyEquivFree A).apply_symm_apply x
@[simp, grind =] theorem emptyEquivFree_of (A : Type u) (a : A) :
    emptyEquivFree A (of ∅ a) = _root_.FreeAddMagma.of a := by rfl
@[simp, grind =] theorem emptyEquivFree_symm_apply (A : Type u) (x : FreeAddMagma A) :
    (emptyEquivFree A).symm x = mk ∅ x := by rfl

/-- The one-generator idempotent presentation $\langle a \mid a \approx a + a \rangle_\boxminus$ is
isomorphic to the trivial one-element magma `PUnit`. -/
def selfAddEquivPUnit :
    PresentedEquidec Unit {(CyclicFreeAddMagma.gen, CyclicFreeAddMagma.two)} ≃+ PUnit :=
  let R : Set (CyclicFreeAddMagma × CyclicFreeAddMagma) :=
    {(CyclicFreeAddMagma.gen, CyclicFreeAddMagma.two)}
  let e₀ : PresentedEquidec Unit R := of R ()
  have he₀ : e₀ + e₀ = e₀ := (mk_eq_of_mem (R := R) (Set.mem_singleton _)).symm
  have hmk : ∀ x : CyclicFreeAddMagma, mk R x = e₀ := fun x ↦ by
    induction x using _root_.FreeAddMagma.recOnAdd with
    | ih1 u => cases u; rfl
    | ih2 u v ihu ihv => rw [map_add, ihu, ihv, he₀]
  { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ e₀,
    left_inv := fun q ↦ by obtain ⟨x, rfl⟩ := mk_surjective R q; exact (hmk x).symm,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

@[simp, grind =] theorem selfAddEquivPUnit_apply
    (q : PresentedEquidec Unit {(CyclicFreeAddMagma.gen, CyclicFreeAddMagma.two)}) :
    selfAddEquivPUnit q = PUnit.unit := by rfl
@[simp, grind =] theorem selfAddEquivPUnit_symm_apply (u : PUnit) :
    selfAddEquivPUnit.symm u = of {(CyclicFreeAddMagma.gen, CyclicFreeAddMagma.two)} () := by rfl

end PresentedEquidec

namespace EquidecFreeProd

/-- The equidecomposable free product of two free magmas `FreeAddMagma A` and `FreeAddMagma B` is
canonically isomorphic to `FreeAddMagma (A ⊕ B)`. -/
def freeEquivSum (A B : Type u) :
    EquidecFreeProd (FreeAddMagma A) (FreeAddMagma B) ≃+ FreeAddMagma (A ⊕ B) :=
  let toHom : EquidecFreeProd (FreeAddMagma A) (FreeAddMagma B) →ₙ+ FreeAddMagma (A ⊕ B) :=
    lift (_root_.FreeAddMagma.map Sum.inl) (_root_.FreeAddMagma.map Sum.inr)
  let invHom : FreeAddMagma (A ⊕ B) →ₙ+ EquidecFreeProd (FreeAddMagma A) (FreeAddMagma B) :=
    _root_.FreeAddMagma.lift (Sum.elim
      (fun a ↦ inl (_root_.FreeAddMagma.of a)) (fun b ↦ inr (_root_.FreeAddMagma.of b)))
  have hleft : invHom.comp toHom = AddHom.id _ := by apply hom_ext <;> ext x <;> rfl
  have hright : toHom.comp invHom = AddHom.id _ := by ext s; rcases s with a | b <;> rfl
  { toFun := toHom, invFun := invHom, left_inv := fun q ↦ DFunLike.congr_fun hleft q,
    right_inv := fun z ↦ DFunLike.congr_fun hright z, map_add' := map_add toHom }

@[simp, grind =] theorem freeEquivSum_inl (A B : Type u) (x : FreeAddMagma A) :
    freeEquivSum A B (inl x) = _root_.FreeAddMagma.map Sum.inl x := by rfl
@[simp, grind =] theorem freeEquivSum_inr (A B : Type u) (y : FreeAddMagma B) :
    freeEquivSum A B (inr y) = _root_.FreeAddMagma.map Sum.inr y := by rfl
@[simp, grind =] theorem freeEquivSum_symm_of_inl (A B : Type u) (a : A) :
    (freeEquivSum A B).symm (_root_.FreeAddMagma.of (Sum.inl a)) =
      inl (_root_.FreeAddMagma.of a) := by rfl
@[simp, grind =] theorem freeEquivSum_symm_of_inr (A B : Type u) (b : B) :
    (freeEquivSum A B).symm (_root_.FreeAddMagma.of (Sum.inr b)) =
      inr (_root_.FreeAddMagma.of b) := by rfl

end EquidecFreeProd

end AddMagma

/-! ### 2. Generator Substitution, Subtype Elimination, and Pair Support -/

namespace FreeAddMagma

open _root_.FreeAddMagma

section SubstAndElim
variable {A : Type u}

/-- Generator substitution homomorphism $f_{a \to y} : \mathbb{M}_A \to \mathbb{M}_A$ sending `of a`
to `y` and leaving `of x` unchanged for `x ≠ a`. -/
noncomputable def substGen (a : A) (y : FreeAddMagma A) : FreeAddMagma A →ₙ+ FreeAddMagma A :=
  lift fun x ↦ by classical exact if x = a then y else of x

lemma substGen_def (a : A) (y : FreeAddMagma A) :
    substGen a y = lift (fun x ↦ by classical exact if x = a then y else of x) := by rfl

@[simp, grind =] theorem substGen_of_self (a : A) (y : FreeAddMagma A) :
    substGen a y (of a) = y := by classical simp [substGen]
@[simp] theorem substGen_of_ne {a x : A} (y : FreeAddMagma A) (hx : x ≠ a) :
    substGen a y (of x) = of x := by classical simp [substGen, hx]
theorem substGen_add (a : A) (y u v : FreeAddMagma A) :
    substGen a y (u + v) = substGen a y u + substGen a y v := map_add (substGen a y) u v

/-- If `a ∉ varSet z`, substituting `y` for `a` leaves `z` fixed. -/
theorem substGen_eq_self_of_notMem_varSet {a : A} {y z : FreeAddMagma A} (ha : a ∉ varSet z) :
    substGen a y z = z := by
  induction z with
  | ih1 x => exact substGen_of_ne y fun h ↦ ha (by simp [h])
  | ih2 u v ihu ihv =>
    simp only [varSet_add, Set.mem_union, not_or] at ha
    rw [substGen_add, ihu ha.1, ihv ha.2]

/-- Componentwise generator substitution $f_{a \to y}^2$ on `FreeAddMagma A × FreeAddMagma A`. -/
noncomputable def substGenProd (a : A) (y : FreeAddMagma A) :
    FreeAddMagma A × FreeAddMagma A → FreeAddMagma A × FreeAddMagma A :=
  Prod.map (substGen a y) (substGen a y)

lemma substGenProd_def (a : A) (y : FreeAddMagma A) :
    substGenProd a y = Prod.map (substGen a y) (substGen a y) := by rfl
@[simp, grind =] theorem substGenProd_mk (a : A) (y u v : FreeAddMagma A) :
    substGenProd a y (u, v) = (substGen a y u, substGen a y v) := by rfl

/-- Canonical lift of a term `w : FreeAddMagma A` with `a ∉ varSet w` to the generator subtype
`{x : A // x ≠ a}`. -/
def liftNotMemVarSet {a : A} :
    (w : FreeAddMagma A) → a ∉ varSet w → FreeAddMagma {x : A // x ≠ a}
  | of x, hw => of ⟨x, fun hxa ↦ hw (by simp [hxa])⟩
  | u + v, hw =>
    liftNotMemVarSet u (fun hu ↦ hw (Set.mem_union_left _ hu)) +
      liftNotMemVarSet v (fun hv ↦ hw (Set.mem_union_right _ hv))

@[simp, grind =] theorem map_val_liftNotMemVarSet {a : A} (w : FreeAddMagma A) (hw : a ∉ varSet w) :
    map Subtype.val (liftNotMemVarSet w hw) = w := by
  induction w with
  | ih1 _ => rfl
  | ih2 u v ihu ihv =>
    change map Subtype.val (liftNotMemVarSet u _ + liftNotMemVarSet v _) = u + v
    rw [map_add, ihu, ihv]

/-- Generator-elimination homomorphism `FreeAddMagma A →ₙ+ FreeAddMagma {x : A // x ≠ a}` sending
`of a` to `y` and `of x` (`x ≠ a`) to `of ⟨x, hx⟩`. -/
noncomputable def elimGenHom (a : A) (y : FreeAddMagma {x : A // x ≠ a}) :
    FreeAddMagma A →ₙ+ FreeAddMagma {x : A // x ≠ a} :=
  lift fun x ↦ by classical exact if hx : x = a then y else of ⟨x, hx⟩

lemma elimGenHom_def (a : A) (y : FreeAddMagma {x : A // x ≠ a}) :
    elimGenHom a y = lift (fun x ↦ by classical exact if hx : x = a then y else of ⟨x, hx⟩) := by
  rfl
@[simp, grind =] theorem elimGenHom_of_self (a : A) (y : FreeAddMagma {x : A // x ≠ a}) :
    elimGenHom a y (of a) = y := by classical simp [elimGenHom]
@[simp] theorem elimGenHom_of_ne {a x : A} (y : FreeAddMagma {x : A // x ≠ a}) (hx : x ≠ a) :
    elimGenHom a y (of x) = of ⟨x, hx⟩ := by classical simp [elimGenHom, hx]

@[simp, grind =] theorem elimGenHom_map_val (a : A) (y z : FreeAddMagma {x : A // x ≠ a}) :
    elimGenHom a y (map Subtype.val z) = z := by
  induction z with
  | ih1 x => simp [elimGenHom_of_ne y x.2]
  | ih2 _ _ ihu ihv => rw [map_add, map_add, ihu, ihv]

/-- Including `elimGenHom a y z` back into `FreeAddMagma A` via `Subtype.val` agrees with
`substGen a (map Subtype.val y) z`. -/
theorem map_val_elimGenHom (a : A) (y : FreeAddMagma {x : A // x ≠ a}) (z : FreeAddMagma A) :
    map Subtype.val (elimGenHom a y z) = substGen a (map Subtype.val y) z := by
  induction z with
  | ih1 x => by_cases hx : x = a <;> simp [hx]
  | ih2 _ _ ihu ihv => rw [map_add, map_add, substGen_add, ihu, ihv]

end SubstAndElim

section PairSupport
variable {A : Type u}

private def pairSupportAux :
    FreeAddMagma A → FreeAddMagma A → Set (FreeAddMagma A × FreeAddMagma A)
  | of a, y => {(of a, y)}
  | x₁ + x₂, of b => {(x₁ + x₂, of b)}
  | x₁ + x₂, y₁ + y₂ => pairSupportAux x₁ y₁ ∪ pairSupportAux x₂ y₂

/-- Recursive pair generator support $\mathbf{g}((x, y)) = g_{\mathbb{M}_A^2}((x, y))$ decomposing
composite pairs `(x₁ + x₂, y₁ + y₂)` down to indecomposable pairs in
`FreeAddMagma A × FreeAddMagma A`. -/
def pairSupport (p : FreeAddMagma A × FreeAddMagma A) :
    Set (FreeAddMagma A × FreeAddMagma A) := pairSupportAux p.1 p.2

@[simp, grind =] theorem pairSupport_of_left (a : A) (y : FreeAddMagma A) :
    pairSupport (of a, y) = {(of a, y)} := by rfl
@[simp, grind =] theorem pairSupport_of_right (x : FreeAddMagma A) (b : A) :
    pairSupport (x, of b) = {(x, of b)} := by induction x <;> rfl
@[simp, grind =] theorem pairSupport_add_add (x₁ x₂ y₁ y₂ : FreeAddMagma A) :
    pairSupport (x₁ + x₂, y₁ + y₂) = pairSupport (x₁, y₁) ∪ pairSupport (x₂, y₂) := by rfl

/-- On an indecomposable pair `p ∈ indecSet (FreeAddMagma A × FreeAddMagma A)`, `pairSupport p` is
the singleton `{p}`. -/
theorem pairSupport_eq_singleton_of_mem_indecSet {p : FreeAddMagma A × FreeAddMagma A}
    (hp : p ∈ AddMagma.indecSet (FreeAddMagma A × FreeAddMagma A)) :
    pairSupport p = {p} := by
  rw [indecSet_prod] at hp
  rcases p with ⟨x, y⟩
  rcases hp with ⟨⟨a, rfl⟩, -⟩ | ⟨-, ⟨b, rfl⟩⟩
  · exact pairSupport_of_left a y
  · exact pairSupport_of_right x b

/-- For every `p : FreeAddMagma A × FreeAddMagma A`, `pairSupport p` is finite. -/
theorem pairSupport_finite (p : FreeAddMagma A × FreeAddMagma A) : (pairSupport p).Finite := by
  rcases p with ⟨x, y⟩
  induction x generalizing y with
  | ih1 _ => exact Set.finite_singleton _
  | ih2 _ _ ih₁ ih₂ =>
    induction y with
    | ih1 _ => exact Set.finite_singleton _
    | ih2 y₁ y₂ _ _ => exact (ih₁ y₁).union (ih₂ y₂)

/-- For every `p : FreeAddMagma A × FreeAddMagma A`, `pairSupport p` is nonempty. -/
theorem pairSupport_nonempty (p : FreeAddMagma A × FreeAddMagma A) : (pairSupport p).Nonempty := by
  rcases p with ⟨x, y⟩
  induction x generalizing y with
  | ih1 a => exact ⟨(of a, y), rfl⟩
  | ih2 x₁ x₂ ih₁ _ =>
    induction y with
    | ih1 b => exact ⟨(x₁ + x₂, of b), rfl⟩
    | ih2 y₁ _ _ _ => exact (ih₁ y₁).mono Set.subset_union_left

/-- Every pair in `pairSupport p` lies in `(range of ×ˢ univ) ∪ (univ ×ˢ range of)`. -/
theorem pairSupport_subset_indecPairs (p : FreeAddMagma A × FreeAddMagma A) :
    pairSupport p ⊆ Set.range (@of A) ×ˢ Set.univ ∪ Set.univ ×ˢ Set.range (@of A) := by
  rcases p with ⟨x, y⟩
  induction x generalizing y with
  | ih1 a =>
    simp only [pairSupport_of_left, Set.singleton_subset_iff, Set.mem_union, Set.mem_prod,
      Set.mem_univ, and_true]
    exact Or.inl ⟨a, rfl⟩
  | ih2 _ _ ih₁ ih₂ =>
    induction y with
    | ih1 b =>
      simp only [pairSupport_of_right, Set.singleton_subset_iff, Set.mem_union, Set.mem_prod,
        Set.mem_univ, true_and]
      exact Or.inr ⟨b, rfl⟩
    | ih2 y₁ y₂ _ _ => exact Set.union_subset (ih₁ y₁) (ih₂ y₂)

/-- Every pair in `pairSupport p` is indecomposable in `FreeAddMagma A × FreeAddMagma A`. -/
theorem pairSupport_subset_indecSet (p : FreeAddMagma A × FreeAddMagma A) :
    pairSupport p ⊆ AddMagma.indecSet (FreeAddMagma A × FreeAddMagma A) := by
  rw [indecSet_prod]; exact pairSupport_subset_indecPairs p

/-- Every `p : FreeAddMagma A × FreeAddMagma A` belongs to the submagma generated by
`pairSupport p`. -/
theorem mem_closure_pairSupport (p : FreeAddMagma A × FreeAddMagma A) :
    p ∈ _root_.AddSubsemigroup.closure (pairSupport p) := by
  rcases p with ⟨x, y⟩
  induction x generalizing y with
  | ih1 _ => exact _root_.AddSubsemigroup.subset_closure (Set.mem_singleton _)
  | ih2 _ _ ih₁ ih₂ =>
    induction y with
    | ih1 _ => exact _root_.AddSubsemigroup.subset_closure (Set.mem_singleton _)
    | ih2 y₁ y₂ _ _ =>
      exact add_mem (_root_.AddSubsemigroup.closure_mono Set.subset_union_left (ih₁ y₁))
        (_root_.AddSubsemigroup.closure_mono Set.subset_union_right (ih₂ y₂))

/-- Maximum coordinate length $\max\{\ell(x), \ell(y)\}$ of a pair `(x, y)` in `FreeAddMagma A`. -/
def pairMaxLength (p : FreeAddMagma A × FreeAddMagma A) : ℕ := max p.1.length p.2.length

lemma pairMaxLength_def (p : FreeAddMagma A × FreeAddMagma A) :
    pairMaxLength p = max p.1.length p.2.length := by rfl
@[simp, grind =] theorem pairMaxLength_mk (x y : FreeAddMagma A) :
    pairMaxLength (x, y) = max x.length y.length := by rfl

/-- Coordinate lengths never increase when passing to `pairSupport p`. -/
theorem pairMaxLength_le_of_mem_pairSupport {p q : FreeAddMagma A × FreeAddMagma A}
    (hq : q ∈ pairSupport p) : pairMaxLength q ≤ pairMaxLength p := by
  rcases p with ⟨x, y⟩
  induction x generalizing y with
  | ih1 _ => simp only [pairSupport_of_left, Set.mem_singleton_iff] at hq; rw [hq]
  | ih2 x₁ x₂ ih₁ ih₂ =>
    induction y with
    | ih1 _ => simp only [pairSupport_of_right, Set.mem_singleton_iff] at hq; rw [hq]
    | ih2 y₁ y₂ _ _ =>
      change q ∈ pairSupport (x₁, y₁) ∪ pairSupport (x₂, y₂) at hq
      rcases hq with hq₁ | hq₂
      · exact (ih₁ y₁ hq₁).trans (max_le_max (Nat.le_of_lt (length_left_lt x₁ x₂))
          (Nat.le_of_lt (length_left_lt y₁ y₂)))
      · exact (ih₂ y₂ hq₂).trans (max_le_max (Nat.le_of_lt (length_right_lt x₁ x₂))
          (Nat.le_of_lt (length_right_lt y₁ y₂)))

/-- When both coordinates are sums, every pair in `pairSupport (x₁ + x₂, y₁ + y₂)` has strictly
smaller `pairMaxLength`. -/
theorem pairMaxLength_lt_of_add_add {x₁ x₂ y₁ y₂ : FreeAddMagma A}
    {q : FreeAddMagma A × FreeAddMagma A} (hq : q ∈ pairSupport (x₁ + x₂, y₁ + y₂)) :
    pairMaxLength q < pairMaxLength (x₁ + x₂, y₁ + y₂) := by
  rw [pairSupport_add_add] at hq
  rcases hq with hq₁ | hq₂
  · exact lt_of_le_of_lt (pairMaxLength_le_of_mem_pairSupport (p := (x₁, y₁)) hq₁)
      (max_lt_max (length_left_lt x₁ x₂) (length_left_lt y₁ y₂))
  · exact lt_of_le_of_lt (pairMaxLength_le_of_mem_pairSupport (p := (x₂, y₂)) hq₂)
      (max_lt_max (length_right_lt x₁ x₂) (length_right_lt y₁ y₂))

/-- When `p` is not indecomposable in `FreeAddMagma A × FreeAddMagma A`, every `q ∈ pairSupport p`
satisfies `pairMaxLength q < pairMaxLength p`. -/
theorem pairMaxLength_lt_of_notMem_indecSet {p q : FreeAddMagma A × FreeAddMagma A}
    (hp : p ∉ AddMagma.indecSet (FreeAddMagma A × FreeAddMagma A)) (hq : q ∈ pairSupport p) :
    pairMaxLength q < pairMaxLength p := by
  rw [indecSet_prod] at hp
  rcases p with ⟨x, y⟩
  induction x with
  | ih1 a => exact (hp (Or.inl ⟨⟨a, rfl⟩, trivial⟩)).elim
  | ih2 _ _ _ _ =>
    induction y with
    | ih1 b => exact (hp (Or.inr ⟨trivial, ⟨b, rfl⟩⟩)).elim
    | ih2 _ _ _ _ => exact pairMaxLength_lt_of_add_add hq

/-- For any closed congruence `c` on `FreeAddMagma A`, `c` relates `p.1` and `p.2` iff it relates
every pair in `pairSupport p`. -/
theorem closed_rel_iff_forall_pairSupport {c : AddCon (FreeAddMagma A)} (hc : AddCon.IsClosed c)
    (p : FreeAddMagma A × FreeAddMagma A) :
    c p.1 p.2 ↔ ∀ q ∈ pairSupport p, c q.1 q.2 := by
  rcases p with ⟨x, y⟩
  induction x generalizing y with
  | ih1 _ => simp
  | ih2 x₁ x₂ ih₁ ih₂ =>
    induction y with
    | ih1 _ => simp
    | ih2 y₁ y₂ _ _ =>
      rw [AddCon.isClosed_iff.mp hc x₁ x₂ y₁ y₂, pairSupport_add_add, ih₁ y₁, ih₂ y₂]
      exact ⟨fun ⟨h₁, h₂⟩ q hq ↦ hq.elim (h₁ q) (h₂ q),
        fun h ↦ ⟨fun q hq ↦ h q (Or.inl hq), fun q hq ↦ h q (Or.inr hq)⟩⟩

/-- A pair `p` lies in `closedAddConGen R` iff every pair in `pairSupport p` lies in
`closedAddConGen R`. -/
theorem closedAddConGen_iff_forall_pairSupport
    (R : Set (FreeAddMagma A × FreeAddMagma A)) (p : FreeAddMagma A × FreeAddMagma A) :
    AddMagma.closedAddConGen R p.1 p.2 ↔
      ∀ q ∈ pairSupport p, AddMagma.closedAddConGen R q.1 q.2 :=
  closed_rel_iff_forall_pairSupport (AddMagma.closedAddConGen_isClosed R) p

/-- Set-level pair support $\mathbf{g}(R) = \bigcup_{p \in R} \mathbf{g}(p)$ of a relation set
`R`. -/
def pairSupportSet (R : Set (FreeAddMagma A × FreeAddMagma A)) :
    Set (FreeAddMagma A × FreeAddMagma A) := ⋃ p ∈ R, pairSupport p

lemma pairSupportSet_def (R : Set (FreeAddMagma A × FreeAddMagma A)) :
    pairSupportSet R = ⋃ p ∈ R, pairSupport p := by rfl

/-- If `R` is finite, `pairSupportSet R` is finite. -/
theorem pairSupportSet_finite {R : Set (FreeAddMagma A × FreeAddMagma A)} (hR : R.Finite) :
    (pairSupportSet R).Finite :=
  hR.biUnion fun p _ ↦ pairSupport_finite p

/-- Every element of `pairSupportSet R` is indecomposable in `FreeAddMagma A × FreeAddMagma A`. -/
theorem pairSupportSet_subset_indecSet (R : Set (FreeAddMagma A × FreeAddMagma A)) :
    pairSupportSet R ⊆ AddMagma.indecSet (FreeAddMagma A × FreeAddMagma A) :=
  Set.iUnion₂_subset fun p _ ↦ pairSupport_subset_indecSet p

/-- Replacing `R` by `pairSupportSet R` preserves the closed congruence $\boxminus(R)$. -/
theorem closedAddConGen_pairSupportSet (R : Set (FreeAddMagma A × FreeAddMagma A)) :
    AddMagma.closedAddConGen (pairSupportSet R) = AddMagma.closedAddConGen R := by
  apply le_antisymm
  · refine (AddMagma.closedAddConGen_le_iff (AddMagma.closedAddConGen_isClosed R)).mpr fun q hq ↦ ?_
    obtain ⟨p, hpR, hqp⟩ := Set.mem_iUnion₂.mp hq
    exact (closedAddConGen_iff_forall_pairSupport R p).mp
      (AddMagma.mem_closedAddConGen_of_mem hpR) q hqp
  · refine (AddMagma.closedAddConGen_le_iff
      (AddMagma.closedAddConGen_isClosed (pairSupportSet R))).mpr fun p hpR ↦ ?_
    exact (closedAddConGen_iff_forall_pairSupport (pairSupportSet R) p).mpr fun q hqp ↦
      AddMagma.mem_closedAddConGen_of_mem (Set.mem_biUnion hpR hqp)

end PairSupport
end FreeAddMagma

namespace AddMagma.PresentedEquidec

/-- Eliminating a redundant generator `a : A` when `closedAddConGen R (of a) (map Subtype.val y₀)`
yields a canonically isomorphic presented magma on `{x : A // x ≠ a}`. -/
noncomputable def elimGenEquiv {A : Type u} (R : Set (FreeAddMagma A × FreeAddMagma A))
    (a : A) (y₀ : FreeAddMagma {x : A // x ≠ a})
    (hy₀ : AddMagma.closedAddConGen R (_root_.FreeAddMagma.of a)
      (_root_.FreeAddMagma.map Subtype.val y₀)) :
    PresentedEquidec A R ≃+
      PresentedEquidec {x : A // x ≠ a}
        (Prod.map (FreeAddMagma.elimGenHom a y₀) (FreeAddMagma.elimGenHom a y₀) '' R) :=
  let f := FreeAddMagma.elimGenHom a y₀
  let R' := Prod.map f f '' R
  have hval : ∀ z : FreeAddMagma A,
      mk R (_root_.FreeAddMagma.map Subtype.val (f z)) = mk R z := fun z ↦ by
    induction z with
    | ih1 x =>
      by_cases hx : x = a
      · subst hx
        rw [FreeAddMagma.elimGenHom_of_self]
        exact mk_eq_mk_iff.mpr ((AddMagma.closedAddConGen R).symm hy₀)
      · rw [FreeAddMagma.elimGenHom_of_ne y₀ hx]; rfl
    | ih2 _ _ ihu ihv => rw [map_add, map_add, map_add, map_add, ihu, ihv]
  let toHom : PresentedEquidec A R →ₙ+ PresentedEquidec {x : A // x ≠ a} R' :=
    AddMagma.closedAddConGenLift R ((mk R').comp f) fun p hp ↦ mk_eq_of_mem ⟨p, hp, rfl⟩
  let invHom : PresentedEquidec {x : A // x ≠ a} R' →ₙ+ PresentedEquidec A R :=
    AddMagma.closedAddConGenLift R' ((mk R).comp (_root_.FreeAddMagma.map Subtype.val)) <| by
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      simp only [Prod.map_apply, AddHom.comp_apply]
      rw [hval u, hval v]; exact mk_eq_of_mem huv
  have hleft : invHom.comp toHom = AddHom.id _ :=
    hom_ext fun x ↦ hval (_root_.FreeAddMagma.of x)
  have hright : toHom.comp invHom = AddHom.id _ :=
    hom_ext fun x ↦ by
      change mk R' (f (_root_.FreeAddMagma.of x.1)) = of R' x
      rw [FreeAddMagma.elimGenHom_of_ne y₀ x.2]; rfl
  { toFun := toHom, invFun := invHom, left_inv := fun q ↦ DFunLike.congr_fun hleft q,
    right_inv := fun q ↦ DFunLike.congr_fun hright q, map_add' := map_add toHom }

end AddMagma.PresentedEquidec

end Papers.arxiv_2407_17698

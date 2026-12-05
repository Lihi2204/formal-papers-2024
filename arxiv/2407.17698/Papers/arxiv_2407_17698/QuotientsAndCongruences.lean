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

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Congruence.Basic
public import Papers.arxiv_2407_17698.ClosedAndMinGen

/-!
# Closed Congruences, Quotient Characterizations, Presentations, and $\mathbb{E}$-Magmas

Formalization under standard Lean axioms of Section 6 (*Closed submagmas of a free magma and
quotient characterization*), the presentation and free-product constructions of Section 7
(*Presentations*), and the $\mathbb{E}$-magma and cyclic equidecomposable magma carriers of
Section 8 (*$\mathbb{E}$-magmas*) of Carles Cardó, *Equidecomposable magmas*, Algebra Universalis
81, 57 (2020), `arXiv:2407.17698v1` (`equi.tex`).

Congruences on `(M : Type*) [Add M]` are modeled by `AddCon M`, submagma ranges of homomorphisms
`f : M →ₙ+ N` by `AddHom.srange f`, the least closed congruence $\boxminus(R)$ by
`AddMagma.closedAddConGen R`, presentations $\langle A \mid R \rangle_\boxminus$ by
`AddMagma.PresentedEquidec A R`, equidecomposable free products $M * N$ by
`AddMagma.EquidecFreeProd M N`, $\mathbb{E}$-magmas $\mathbb{E}(\varphi)$ by `AddMagma.EMagma φ`,
and cyclic equidecomposable magmas $\mathcal{C}_x$ by `AddMagma.CyclicEquidecMagma x`.

## Main declarations

- **Congruences as submagmas of `M × M` and magma quotient lifts**: `AddCon.toAddSubsemigroup`,
  `AddCon.mem_toAddSubsemigroup`, `AddCon.toAddSubsemigroup_injective`, `AddCon.liftAddHom`,
  `AddCon.liftAddHom_coe`, `AddCon.liftAddHom_comp_mkAddHom`, `AddCon.quotient_hom_ext`,
  `AddCon.quotientKerEquivSrange`, `AddCon.eqvGen_le_addConGen`,
  `AddCon.closure_le_toAddSubsemigroup_addConGen`.
- **Closed congruences and quotient characterizations**: `AddCon.IsClosed`, `AddCon.isClosed_iff`,
  `AddCon.isClosed_top`, `AddCon.IsClosed.inf`, `AddCon.isClosed_sInf`, `AddCon.isClosed_iInf`,
  `AddCon.IsClosed.comap`, `AddCon.isClosed_bot_iff_isEquidecAddMagma`, `AddCon.isClosed_ker`,
  `AddCon.isEquidecAddMagma_srange_iff_isClosed_ker`,
  `AddCon.isEquidecAddMagma_quotient_iff_isClosed`, `FreeAddMagma.indecSet_prod`,
  `FreeAddMagma.prod_isClosed_iff_indecSet_subset`, `FreeAddMagma.tfae_isEquidec_quotient`.
- **Least closed congruence $\boxminus(R)$ and lattice of closed congruences**:
  `AddMagma.closedAddConGen`, `AddMagma.closedAddConGen_isClosed`,
  `AddMagma.mem_closedAddConGen_of_mem`, `AddMagma.closedAddConGen_le_iff`,
  `AddMagma.addConGen_le_closedAddConGen`, `AddMagma.closedAddConGen_mono`,
  `AddMagma.closedAddConGen_idem`, `AddMagma.closedAddConGenLift`,
  `AddMagma.closedAddConGenQuotientEquiv`,
  `AddMagma.subsingleton_quotient_closedAddConGen_of_forall_isClosed_eq_top`,
  `AddMagma.subsingleton_quotient_closedAddConGen_of_no_proper_closed_submagma`,
  `AddMagma.quotientClosedAddConGenEquivPUnit`, `ClosedAddCon`, `ClosedAddCon.instCompleteLattice`.
- **Presentations, free products, and $\mathbb{E}$-magma carriers**: `AddMagma.PresentedEquidec`,
  `AddMagma.PresentedEquidec.mk`, `AddMagma.PresentedEquidec.of`, `AddMagma.PresentedEquidec.lift`,
  `AddMagma.IsFinitelyPresentedEquidec`, `AddEquiv.isFinitelyPresentedEquidec_iff`,
  `AddMagma.EquidecFreeProd`, `AddMagma.EquidecFreeProd.inl`, `AddMagma.EquidecFreeProd.inr`,
  `AddMagma.EquidecFreeProd.lift`, `AddMagma.EquidecFreeProd.congr`,
  `AddMagma.PresentedEquidec.freeProdEquiv`, `FreeAddMagma.submagmaSupport_top`,
  `FreeAddMagma.IsEForm`, `FreeAddMagma.isEForm_iff_submagmaSupport`, `FreeAddMagma.sumMap`,
  `FreeAddMagma.IsEForm.sumMap`, `FreeAddMagma.isEForm_const_unit`, `AddMagma.EMagma`,
  `AddMagma.EMagma.proj`, `AddMagma.EMagma.gen`, `AddMagma.EMagma.gen_eq_proj_apply`,
  `AddMagma.EMagma.lift`, `AddMagma.EMagma.freeProdEquiv`, `AddMagma.CyclicEquidecMagma`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 6 (`\label{ClosedSubMagmas}`, lines 690–740): Notation 6.1 (`AddCon.toAddSubsemigroup`,
  `AddCon.eqvGen_le_addConGen`, `AddCon.closure_le_toAddSubsemigroup_addConGen`), Lemma 6.2 on
  $\mathbb{M}_A^2$ (`\label{LemaClosedMagmas}`, `FreeAddMagma.indecSet_prod`,
  `FreeAddMagma.prod_isClosed_iff_indecSet_subset`), Lemma 6.3 (`\label{LemaEquiClosed}`,
  `AddCon.isEquidecAddMagma_srange_iff_isClosed_ker`,
  `AddCon.isEquidecAddMagma_quotient_iff_isClosed`), Theorem 6.4 (`\label{CaracEquidec}`,
  `FreeAddMagma.tfae_isEquidec_quotient`).
- Section 7 (`\label{Presentations}`, lines 745–777): Definition 7.1 & Remark 7.2
  (`AddMagma.closedAddConGen`, `AddMagma.closedAddConGen_isClosed`,
  `AddMagma.closedAddConGen_le_iff`, `AddMagma.addConGen_le_closedAddConGen`,
  `AddMagma.instIsEquidecAddMagmaQuotientClosedAddConGen`,
  `AddMagma.subsingleton_quotient_closedAddConGen_of_forall_isClosed_eq_top`,
  `AddMagma.subsingleton_quotient_closedAddConGen_of_no_proper_closed_submagma`, `ClosedAddCon`,
  `ClosedAddCon.instCompleteLattice`), Definition 7.3 (`AddMagma.PresentedEquidec`,
  `AddMagma.IsFinitelyPresentedEquidec`, `AddMagma.EquidecFreeProd`,
  `AddMagma.EquidecFreeProd.congr`, `AddMagma.PresentedEquidec.freeProdEquiv`).
- Section 8 (`\label{ISoCharac}`, lines 989–995, 1038–1048, 1135–1140): Definition 8.1
  (`FreeAddMagma.submagmaSupport_top`, `FreeAddMagma.IsEForm`,
  `FreeAddMagma.isEForm_iff_submagmaSupport`, `AddMagma.EMagma`,
  `AddMagma.EMagma.instIsEquidecAddMagma`), Example 8.5 (`\label{PropositionProducts}`,
  `FreeAddMagma.sumMap`, `FreeAddMagma.IsEForm.sumMap`, `AddMagma.EMagma.freeProdEquiv`),
  Example 8.11 (`\label{ExampCyclic}`, `AddMagma.CyclicEquidecMagma`,
  `FreeAddMagma.isEForm_const_unit`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

universe u

/-! ### 1. Congruences as Submagmas of `M × M` and Magma Quotient Lift API -/

namespace AddCon

open _root_.AddCon

section MagmaCongruence
variable {M N : Type*} [Add M] [Add N]

/-- The additive submagma of `M × M` consisting of pairs `(x, y)` related by `c : AddCon M`. -/
def toAddSubsemigroup (c : AddCon M) : AddSubsemigroup (M × M) where
  carrier := {p : M × M | c p.1 p.2}
  add_mem' := c.add

lemma toAddSubsemigroup_def (c : AddCon M) :
    toAddSubsemigroup c = { carrier := {p : M × M | c p.1 p.2}, add_mem' := c.add } := rfl
@[simp, norm_cast] theorem coe_toAddSubsemigroup (c : AddCon M) :
    (toAddSubsemigroup c : Set (M × M)) = {p : M × M | c p.1 p.2} := rfl
@[simp, grind =] theorem mem_toAddSubsemigroup {c : AddCon M} {p : M × M} :
    p ∈ toAddSubsemigroup c ↔ c p.1 p.2 := Iff.rfl

/-- An additive congruence on `M` is uniquely determined by its underlying submagma of `M × M`. -/
theorem toAddSubsemigroup_injective : Function.Injective (toAddSubsemigroup (M := M)) :=
  fun _ _ h ↦ ext fun x y ↦ SetLike.ext_iff.mp h (x, y)
@[simp, grind =] theorem toAddSubsemigroup_inj {c d : AddCon M} :
    toAddSubsemigroup c = toAddSubsemigroup d ↔ c = d := toAddSubsemigroup_injective.eq_iff
@[simp, grind =] theorem toAddSubsemigroup_le_iff {c d : AddCon M} :
    toAddSubsemigroup c ≤ toAddSubsemigroup d ↔ c ≤ d :=
  ⟨fun h x y hc ↦ @h (x, y) hc, fun h _ hp ↦ h hp⟩

/-- Universal lift of `f : M →ₙ+ N` across `c : AddCon M` when `c ≤ AddCon.ker f`. -/
def liftAddHom (c : AddCon M) (f : M →ₙ+ N) (hf : c ≤ ker f) : c.Quotient →ₙ+ N where
  toFun q := _root_.AddCon.liftOn q f fun _ _ h ↦ (ker_rel f).mp (hf h)
  map_add' q₁ q₂ := _root_.AddCon.induction_on₂ q₁ q₂ fun x y ↦ by
    rw [← _root_.AddCon.coe_add, _root_.AddCon.liftOn_coe, _root_.AddCon.liftOn_coe,
      _root_.AddCon.liftOn_coe, map_add]

lemma liftAddHom_def (c : AddCon M) (f : M →ₙ+ N) (hf : c ≤ ker f) :
    liftAddHom c f hf = ⟨fun q ↦ _root_.AddCon.liftOn q f fun _ _ h ↦ (ker_rel f).mp (hf h),
      fun q₁ q₂ ↦ _root_.AddCon.induction_on₂ q₁ q₂ fun x y ↦ by
        rw [← _root_.AddCon.coe_add, _root_.AddCon.liftOn_coe, _root_.AddCon.liftOn_coe,
          _root_.AddCon.liftOn_coe, map_add]⟩ :=
  rfl
@[simp, grind =] theorem liftAddHom_coe (c : AddCon M) (f : M →ₙ+ N) (hf : c ≤ ker f)
    (x : M) : liftAddHom c f hf x = f x := rfl
@[simp, grind =] theorem liftAddHom_comp_mkAddHom (c : AddCon M) (f : M →ₙ+ N)
    (hf : c ≤ ker f) : (liftAddHom c f hf).comp c.mkAddHom = f := by ext x; rfl

/-- Additive magma homomorphisms out of `c.Quotient` are determined by composition with
`c.mkAddHom`. -/
theorem quotient_hom_ext {c : AddCon M} {f g : c.Quotient →ₙ+ N}
    (h : f.comp c.mkAddHom = g.comp c.mkAddHom) : f = g :=
  DFunLike.ext _ _ fun q ↦ _root_.AddCon.induction_on q fun x ↦ DFunLike.congr_fun h x

/-- First isomorphism theorem for additive magmas: `(AddCon.ker f).Quotient ≃+ AddHom.srange f`. -/
noncomputable def quotientKerEquivSrange (f : M →ₙ+ N) :
    (ker f).Quotient ≃+ AddHom.srange f :=
  AddEquiv.ofBijective (liftAddHom (ker f) f.srangeRestrict fun _ _ h ↦ Subtype.ext h)
    ⟨fun q₁ q₂ ↦ _root_.AddCon.induction_on₂ q₁ q₂ fun _ _ h ↦
        (ker f).eq.mpr (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

@[simp, grind =] theorem quotientKerEquivSrange_coe (f : M →ₙ+ N) (x : M) :
    quotientKerEquivSrange f x = f.srangeRestrict x := rfl
@[simp, grind =] theorem coe_quotientKerEquivSrange_coe (f : M →ₙ+ N) (x : M) :
    (quotientKerEquivSrange f x : N) = f x := rfl
@[simp, grind =] theorem quotientKerEquivSrange_symm_apply (f : M →ₙ+ N) (x : M) :
    (quotientKerEquivSrange f).symm (f.srangeRestrict x) = x :=
  (quotientKerEquivSrange f).symm_apply_eq.mpr rfl

/-- The equivalence closure $\Xi(r)$ is contained in $\Theta(r) = \mathrm{addConGen}\, r$. -/
theorem eqvGen_le_addConGen (r : M → M → Prop) : Relation.EqvGen r ≤ ⇑(addConGen r) := by
  intro x y h
  induction h with
  | rel a b hab => exact AddConGen.Rel.of a b hab
  | refl a => exact (addConGen r).refl a
  | symm _ _ _ ih => exact (addConGen r).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (addConGen r).trans ih₁ ih₂

/-- For any `X ⊆ M × M`, the submagma $\langle X \rangle$ is contained in $\Theta(X)$. -/
theorem closure_le_toAddSubsemigroup_addConGen (X : Set (M × M)) :
    _root_.AddSubsemigroup.closure X ≤ toAddSubsemigroup (addConGen (fun x y ↦ (x, y) ∈ X)) :=
  _root_.AddSubsemigroup.closure_le.mpr fun p hp ↦ AddConGen.Rel.of p.1 p.2 hp

end MagmaCongruence

/-! ### 2. Closed Congruences and Quotient Characterization -/

section ClosedCongruence
variable {M N : Type*} [Add M] [Add N]

/-- An additive congruence `c : AddCon M` is closed if its underlying submagma in `M × M` is
closed downwards under componentwise addition. -/
def IsClosed (c : AddCon M) : Prop := AddSubsemigroup.IsClosed (toAddSubsemigroup c)

lemma isClosed_def (c : AddCon M) : IsClosed c ↔ AddSubsemigroup.IsClosed (toAddSubsemigroup c) :=
  Iff.rfl

/-- `c` is closed iff `c (x + y) (x' + y') ↔ c x x' ∧ c y y'` for all `x, y, x', y' : M`. -/
theorem isClosed_iff {c : AddCon M} :
    IsClosed c ↔ ∀ x y x' y' : M, c (x + y) (x' + y') ↔ c x x' ∧ c y y' := by
  rw [isClosed_def, AddSubsemigroup.isClosed_iff]
  exact ⟨fun h x y x' y' ↦ h (x, x') (y, y'), fun h ⟨x, x'⟩ ⟨y, y'⟩ ↦ h x y x' y'⟩

theorem isClosed_iff_imp {c : AddCon M} :
    IsClosed c ↔ ∀ ⦃x y x' y' : M⦄, c (x + y) (x' + y') → c x x' ∧ c y y' := by
  rw [isClosed_iff]
  exact ⟨fun h x y x' y' hxy ↦ (h x y x' y').mp hxy,
    fun h x y x' y' ↦ ⟨fun hxy ↦ h hxy, fun ⟨hx, hy⟩ ↦ c.add hx hy⟩⟩

/-- Left summand cancellation for a closed congruence `c`. -/
theorem IsClosed.left {c : AddCon M} (hc : IsClosed c) {x y x' y' : M}
    (h : c (x + y) (x' + y')) : c x x' := ((isClosed_iff.mp hc x y x' y').mp h).1

/-- Right summand cancellation for a closed congruence `c`. -/
theorem IsClosed.right {c : AddCon M} (hc : IsClosed c) {x y x' y' : M}
    (h : c (x + y) (x' + y')) : c y y' := ((isClosed_iff.mp hc x y x' y').mp h).2

@[simp] theorem isClosed_top : IsClosed (⊤ : AddCon M) :=
  isClosed_iff_imp.mpr fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- The meet of two closed congruences is closed. -/
theorem IsClosed.inf {c₁ c₂ : AddCon M} (h₁ : IsClosed c₁) (h₂ : IsClosed c₂) :
    IsClosed (c₁ ⊓ c₂) := AddSubsemigroup.IsClosed.inf h₁ h₂

/-- Arbitrary infima of closed congruences are closed. -/
theorem isClosed_sInf {S : Set (AddCon M)} (hS : ∀ c ∈ S, IsClosed c) : IsClosed (sInf S) :=
  isClosed_iff_imp.mpr fun _ _ _ _ h ↦
    ⟨fun c hc ↦ (hS c hc).left (h c hc), fun c hc ↦ (hS c hc).right (h c hc)⟩

/-- Indexed infima of closed congruences are closed. -/
theorem isClosed_iInf {ι : Sort*} {f : ι → AddCon M} (hf : ∀ i, IsClosed (f i)) :
    IsClosed (⨅ i, f i) := isClosed_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Pulling back a closed congruence along an additive homomorphism yields a closed congruence. -/
theorem IsClosed.comap {c : AddCon N} (hc : IsClosed c) (f : M →ₙ+ N) :
    IsClosed (c.comap f (map_add f)) :=
  isClosed_iff_imp.mpr fun x y x' y' h ↦ by
    simp only [comap_rel, map_add] at h ⊢; exact ⟨hc.left h, hc.right h⟩

/-- The bottom congruence $\Delta(M)$ on `M` is closed iff `M` is equidecomposable. -/
@[simp, grind =] theorem isClosed_bot_iff_isEquidecAddMagma :
    IsClosed (⊥ : AddCon M) ↔ IsEquidecAddMagma M := by
  rw [isClosed_iff_imp, isEquidecAddMagma_def]; rfl

/-- On an equidecomposable magma `M`, the diagonal congruence `⊥ : AddCon M` is closed. -/
theorem isClosed_bot [IsEquidecAddMagma M] : IsClosed (⊥ : AddCon M) :=
  isClosed_bot_iff_isEquidecAddMagma.mpr inferInstance

/-- The kernel congruence of any homomorphism into an equidecomposable magma is closed. -/
theorem isClosed_ker [IsEquidecAddMagma N] (f : M →ₙ+ N) : IsClosed (ker f) :=
  isClosed_bot.comap f

/-- The submagma image `f(M)` of `f : M →ₙ+ N` is equidecomposable iff `AddCon.ker f` is closed. -/
theorem isEquidecAddMagma_srange_iff_isClosed_ker (f : M →ₙ+ N) :
    IsEquidecAddMagma (AddHom.srange f) ↔ IsClosed (ker f) := by
  rw [isEquidecAddMagma_def, isClosed_iff_imp]
  constructor
  · intro h x y x' y' hxy
    have hfxy : f x + f y = f x' + f y' := by rw [← map_add, ← map_add]; exact (ker_rel f).mp hxy
    obtain ⟨hx, hy⟩ := h (Subtype.ext hfxy : f.srangeRestrict x + f.srangeRestrict y =
      f.srangeRestrict x' + f.srangeRestrict y')
    exact ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩
  · rintro h ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ⟨_, x', rfl⟩ ⟨_, y', rfl⟩ hxy
    have hker : ker f (x + y) (x' + y') := by
      rw [ker_rel, map_add, map_add]; exact congrArg Subtype.val hxy
    obtain ⟨hx, hy⟩ := h hker; exact ⟨Subtype.ext hx, Subtype.ext hy⟩

/-- The quotient `c.Quotient` is equidecomposable iff `c : AddCon M` is closed. -/
theorem isEquidecAddMagma_quotient_iff_isClosed (c : AddCon M) :
    IsEquidecAddMagma c.Quotient ↔ IsClosed c := by
  let e : c.mkAddHom.srange ≃+ c.Quotient :=
    { toFun := Subtype.val, invFun := fun q ↦ ⟨q, Quotient.mk''_surjective q⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [← AddEquiv.isEquidecAddMagma_iff e, isEquidecAddMagma_srange_iff_isClosed_ker,
    ker_mkAddHom_eq]

/-- Quotienting a magma by a closed congruence produces an equidecomposable magma. -/
theorem IsClosed.isEquidecAddMagma_quotient {c : AddCon M} (hc : IsClosed c) :
    IsEquidecAddMagma c.Quotient := (isEquidecAddMagma_quotient_iff_isClosed c).mpr hc

end ClosedCongruence
end AddCon

attribute [scoped ext] AddCon.quotient_hom_ext

namespace FreeAddMagma

open _root_.FreeAddMagma

section QuotientCharacterization
variable {A B : Type*}

variable (A B) in
/-- The indecomposable elements of `FreeAddMagma A × FreeAddMagma B` form
`(range of ×ˢ univ) ∪ (univ ×ˢ range of)`. -/
theorem indecSet_prod :
    AddMagma.indecSet (FreeAddMagma A × FreeAddMagma B) =
      Set.range (@of A) ×ˢ Set.univ ∪ Set.univ ×ˢ Set.range (@of B) := by
  ext ⟨u, v⟩; constructor
  · intro huv; by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hnot
    have hu : u ∉ AddMagma.indecSet (FreeAddMagma A) := by rw [indecSet_eq_range_of]; exact hnot.1
    have hv : v ∉ AddMagma.indecSet (FreeAddMagma B) := by rw [indecSet_eq_range_of]; exact hnot.2
    rw [AddMagma.mem_indecSet, AddMagma.isIndecomposable_def, Classical.not_not,
      AddMagma.isDecomposable_def] at hu hv
    obtain ⟨u₁, u₂, rfl⟩ := hu; obtain ⟨v₁, v₂, rfl⟩ := hv
    exact huv ⟨(u₁, v₁), (u₂, v₂), rfl⟩
  · rintro (⟨⟨a, rfl⟩, -⟩ | ⟨-, ⟨b, rfl⟩⟩) ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, h_eq⟩
    · exact of_ne_add a x₁ x₂ (Prod.mk.inj h_eq).1
    · exact of_ne_add b y₁ y₂ (Prod.mk.inj h_eq).2

/-- A submagma `S` of `FreeAddMagma A × FreeAddMagma B` is closed iff every element indecomposable
inside `S` lies in `(range of ×ˢ univ) ∪ (univ ×ˢ range of)`. -/
theorem prod_isClosed_iff_indecSet_subset
    (S : AddSubsemigroup (FreeAddMagma A × FreeAddMagma B)) :
    AddSubsemigroup.IsClosed S ↔ Subtype.val '' AddMagma.indecSet S ⊆
      Set.range (@of A) ×ˢ Set.univ ∪ Set.univ ×ˢ Set.range (@of B) := by
  rw [← indecSet_prod A B]; constructor
  · rintro hS _ ⟨⟨⟨u, v⟩, huv⟩, hind, rfl⟩ ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, h_eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq; obtain ⟨h₁, h₂⟩ := hS huv
    exact hind ⟨⟨(x₁, y₁), h₁⟩, ⟨(x₂, y₂), h₂⟩, rfl⟩
  · intro hsub ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hsum
    by_cases hdec : AddMagma.IsDecomposable (⟨(u₁ + u₂, v₁ + v₂), hsum⟩ : S)
    · rw [AddMagma.isDecomposable_def] at hdec
      obtain ⟨⟨⟨x₁, y₁⟩, h₁⟩, ⟨⟨x₂, y₂⟩, h₂⟩, h_eq⟩ := hdec
      obtain ⟨hu, hv⟩ := Prod.mk.inj (congrArg Subtype.val h_eq)
      obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp hu; obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp hv
      exact ⟨h₁, h₂⟩
    · exact (hsub ⟨⟨(u₁ + u₂, v₁ + v₂), hsum⟩, hdec, rfl⟩ ⟨(u₁, v₁), (u₂, v₂), rfl⟩).elim

/-- Three-way characterization of equidecomposable quotients of `FreeAddMagma A` by `θ`:
(1) `θ.Quotient` is equidecomposable, (2) `θ` is closed, and (3) the indecomposable generators of
`θ` in `FreeAddMagma A × FreeAddMagma A` lie in `(range of ×ˢ univ) ∪ (univ ×ˢ range of)`. -/
theorem tfae_isEquidec_quotient (θ : AddCon (FreeAddMagma A)) :
    List.TFAE [IsEquidecAddMagma θ.Quotient, AddCon.IsClosed θ,
      Subtype.val '' AddMagma.indecSet (AddCon.toAddSubsemigroup θ) ⊆
        Set.range (@of A) ×ˢ Set.univ ∪ Set.univ ×ˢ Set.range (@of A)] :=
  List.tfae_of_forall (b := AddCon.IsClosed θ) fun P hP ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact AddCon.isEquidecAddMagma_quotient_iff_isClosed θ
    · exact Iff.rfl
    · exact (prod_isClosed_iff_indecSet_subset (AddCon.toAddSubsemigroup θ)).symm

end QuotientCharacterization
end FreeAddMagma

/-! ### 3. Least Closed Congruence $\boxminus(R)$ and Lattice of Closed Congruences -/

namespace AddMagma
section ClosedAddConGen
variable {M N : Type*} [Add M] [Add N]

/-- The least closed congruence $\boxminus(R)$ on an additive magma `M` containing `R ⊆ M × M`. -/
def closedAddConGen (R : Set (M × M)) : AddCon M :=
  sInf {c : AddCon M | AddCon.IsClosed c ∧ ∀ p ∈ R, c p.1 p.2}

lemma closedAddConGen_def (R : Set (M × M)) :
    closedAddConGen R = sInf {c : AddCon M | AddCon.IsClosed c ∧ ∀ p ∈ R, c p.1 p.2} := rfl

/-- `closedAddConGen R` is always a closed congruence. -/
theorem closedAddConGen_isClosed (R : Set (M × M)) : AddCon.IsClosed (closedAddConGen R) :=
  AddCon.isClosed_sInf fun _ hc ↦ hc.1

/-- Every relation pair `p ∈ R` holds in `closedAddConGen R`. -/
theorem mem_closedAddConGen_of_mem {R : Set (M × M)} {p : M × M} (hp : p ∈ R) :
    closedAddConGen R p.1 p.2 := fun _ hc ↦ hc.2 p hp

/-- For any closed congruence `c` on `M`, `closedAddConGen R ≤ c` iff `c` contains `R`. -/
theorem closedAddConGen_le_iff {R : Set (M × M)} {c : AddCon M} (hc : AddCon.IsClosed c) :
    closedAddConGen R ≤ c ↔ ∀ p ∈ R, c p.1 p.2 :=
  ⟨fun hle _ hp ↦ hle (mem_closedAddConGen_of_mem hp), fun hR ↦ sInf_le ⟨hc, hR⟩⟩

/-- The ordinary congruence closure $\Theta(R)$ is contained in $\boxminus(R)$. -/
theorem addConGen_le_closedAddConGen (R : Set (M × M)) :
    addConGen (fun x y ↦ (x, y) ∈ R) ≤ closedAddConGen R :=
  _root_.AddCon.addConGen_le.mpr fun x y hxy ↦ mem_closedAddConGen_of_mem (p := (x, y)) hxy

/-- `closedAddConGen` is monotone with respect to relation-set inclusion. -/
theorem closedAddConGen_mono {R S : Set (M × M)} (h : R ⊆ S) :
    closedAddConGen R ≤ closedAddConGen S :=
  (closedAddConGen_le_iff (closedAddConGen_isClosed S)).mpr fun _ hp ↦
    mem_closedAddConGen_of_mem (h hp)

/-- `closedAddConGen` is idempotent. -/
theorem closedAddConGen_idem (R : Set (M × M)) :
    closedAddConGen {p : M × M | closedAddConGen R p.1 p.2} = closedAddConGen R :=
  le_antisymm ((closedAddConGen_le_iff (closedAddConGen_isClosed R)).mpr fun _ hp ↦ hp)
    fun x y hxy ↦ mem_closedAddConGen_of_mem (p := (x, y)) hxy

@[simp] theorem closedAddConGen_empty [IsEquidecAddMagma M] :
    closedAddConGen (∅ : Set (M × M)) = ⊥ :=
  le_bot_iff.mp ((closedAddConGen_le_iff AddCon.isClosed_bot).mpr fun _ hp ↦ False.elim hp)

/-- For every additive magma `M` and `R ⊆ M × M`, `(closedAddConGen R).Quotient` is
equidecomposable. -/
instance instIsEquidecAddMagmaQuotientClosedAddConGen (R : Set (M × M)) :
    IsEquidecAddMagma (closedAddConGen R).Quotient :=
  (closedAddConGen_isClosed R).isEquidecAddMagma_quotient

/-- Universal lift of `f : M →ₙ+ N` into an equidecomposable `N` across `closedAddConGen R`. -/
def closedAddConGenLift [IsEquidecAddMagma N] (R : Set (M × M)) (f : M →ₙ+ N)
    (hf : ∀ p ∈ R, f p.1 = f p.2) : (closedAddConGen R).Quotient →ₙ+ N :=
  AddCon.liftAddHom (closedAddConGen R) f ((closedAddConGen_le_iff (AddCon.isClosed_ker f)).mpr hf)

lemma closedAddConGenLift_def [IsEquidecAddMagma N] (R : Set (M × M)) (f : M →ₙ+ N)
    (hf : ∀ p ∈ R, f p.1 = f p.2) : closedAddConGenLift R f hf =
      AddCon.liftAddHom (closedAddConGen R) f
        ((closedAddConGen_le_iff (AddCon.isClosed_ker f)).mpr hf) :=
  rfl
@[simp, grind =] theorem closedAddConGenLift_coe [IsEquidecAddMagma N] (R : Set (M × M))
    (f : M →ₙ+ N) (hf : ∀ p ∈ R, f p.1 = f p.2) (x : M) :
    closedAddConGenLift R f hf x = f x := rfl
@[simp, grind =] theorem closedAddConGenLift_comp_mkAddHom [IsEquidecAddMagma N] (R : Set (M × M))
    (f : M →ₙ+ N) (hf : ∀ p ∈ R, f p.1 = f p.2) :
    (closedAddConGenLift R f hf).comp (closedAddConGen R).mkAddHom = f := by ext x; rfl

/-- An isomorphism `e : M ≃+ N` pulls back `closedAddConGen (Prod.map e e '' R)` to
`closedAddConGen R`. -/
theorem closedAddConGen_eq_comap_equiv (e : M ≃+ N) (R : Set (M × M)) :
    closedAddConGen R = (closedAddConGen (Prod.map e e '' R)).comap e (map_add e) := by
  apply le_antisymm
  · exact (closedAddConGen_le_iff ((closedAddConGen_isClosed _).comap e.toAddHom)).mpr fun p hp ↦
      mem_closedAddConGen_of_mem (p := Prod.map e e p) ⟨p, hp, rfl⟩
  · have hsymm : closedAddConGen (Prod.map e e '' R) ≤
        (closedAddConGen R).comap e.symm (map_add e.symm) := by
      refine (closedAddConGen_le_iff ((closedAddConGen_isClosed R).comap e.symm.toAddHom)).mpr ?_
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [Prod.map_apply, _root_.AddCon.comap_rel, AddEquiv.coe_toAddHom,
        AddEquiv.symm_apply_apply]
      exact mem_closedAddConGen_of_mem (p := (x, y)) hxy
    intro x y hxy; simpa only [_root_.AddCon.comap_rel, AddEquiv.symm_apply_apply] using hsymm hxy

/-- Isomorphism transport of closed-congruence quotients along `e : M ≃+ N`. -/
def closedAddConGenQuotientEquiv (e : M ≃+ N) (R : Set (M × M)) :
    (closedAddConGen R).Quotient ≃+ (closedAddConGen (Prod.map e e '' R)).Quotient :=
  _root_.AddCon.congr e (closedAddConGen_eq_comap_equiv e R)

lemma closedAddConGenQuotientEquiv_def (e : M ≃+ N) (R : Set (M × M)) :
    closedAddConGenQuotientEquiv e R =
      _root_.AddCon.congr e (closedAddConGen_eq_comap_equiv e R) := rfl
@[simp, grind =] theorem closedAddConGenQuotientEquiv_coe (e : M ≃+ N) (R : Set (M × M)) (x : M) :
    closedAddConGenQuotientEquiv e R x = e x := rfl
@[simp, grind =] theorem closedAddConGenQuotientEquiv_symm_coe (e : M ≃+ N) (R : Set (M × M))
    (y : N) : (closedAddConGenQuotientEquiv e R).symm y = e.symm y := rfl

/-- If `M` has no proper closed congruence, `(closedAddConGen R).Quotient` is a subsingleton. -/
theorem subsingleton_quotient_closedAddConGen_of_forall_isClosed_eq_top
    (h : ∀ c : AddCon M, AddCon.IsClosed c → c = ⊤) (R : Set (M × M)) :
    Subsingleton (closedAddConGen R).Quotient :=
  ⟨fun q₁ q₂ ↦ _root_.AddCon.induction_on₂ q₁ q₂ fun _ _ ↦ (closedAddConGen R).eq.mpr
    (by rw [h (closedAddConGen R) (closedAddConGen_isClosed R)]; trivial)⟩

/-- If `M × M` has no nonempty proper closed submagma, `(closedAddConGen R).Quotient` is a
subsingleton for every `R ⊆ M × M`. -/
theorem subsingleton_quotient_closedAddConGen_of_no_proper_closed_submagma
    (h : ∀ S : AddSubsemigroup (M × M),
      (S : Set (M × M)).Nonempty → AddSubsemigroup.IsClosed S → S = ⊤)
    (R : Set (M × M)) : Subsingleton (closedAddConGen R).Quotient := by
  by_cases hne : Nonempty M
  · obtain ⟨m⟩ := hne
    have htop : closedAddConGen R = ⊤ := AddCon.toAddSubsemigroup_injective <|
      (h _ ⟨(m, m), (closedAddConGen R).refl m⟩ (closedAddConGen_isClosed R)).trans
        (AddSubsemigroup.ext fun _ ↦ iff_true_intro trivial).symm
    exact ⟨fun q₁ q₂ ↦ _root_.AddCon.induction_on₂ q₁ q₂ fun _ _ ↦
      (closedAddConGen R).eq.mpr (by rw [htop]; trivial)⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨fun q ↦ _root_.AddCon.induction_on q fun x ↦ isEmptyElim x⟩

/-- When `M` is nonempty and `closedAddConGen R = ⊤`, `(closedAddConGen R).Quotient ≃+ PUnit`. -/
noncomputable def quotientClosedAddConGenEquivPUnit [Nonempty M] {R : Set (M × M)}
    (h : closedAddConGen R = ⊤) : (closedAddConGen R).Quotient ≃+ PUnit where
  toFun _ := PUnit.unit
  invFun _ := Classical.arbitrary M
  left_inv q := _root_.AddCon.induction_on q fun _ ↦
    (closedAddConGen R).eq.mpr (by rw [h]; trivial)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- In any additive group `G`, `G × G` has no nonempty proper closed submagma, witnessing the
non-vacuity of `subsingleton_quotient_closedAddConGen_of_no_proper_closed_submagma` on `ℤ`. -/
theorem addGroup_prod_closed_submagma_eq_top {G : Type*} [AddGroup G]
    (S : AddSubsemigroup (G × G)) (hne : (S : Set (G × G)).Nonempty)
    (hS : AddSubsemigroup.IsClosed S) : S = ⊤ := by
  obtain ⟨a, ha⟩ := hne
  exact (AddSubsemigroup.eq_top_iff' S).mpr fun x ↦
    hS.left (by simpa only [add_neg_cancel_left] using SetLike.mem_coe.mp ha : x + (-x + a) ∈ S)

end ClosedAddConGen
end AddMagma

/-- Bundled closed additive congruences on an additive magma `M`. When `M` is equidecomposable,
`ClosedAddCon M` forms a complete lattice with `⊥ = Δ(M)`, `⊤ = M²`, meet `θ ⊓ θ'`, and join
`closedAddConGen (θ ∪ θ')`. -/
@[ext]
structure ClosedAddCon (M : Type*) [Add M] where
  /-- Underlying additive congruence on `M`. -/
  toAddCon : AddCon M
  /-- Proof that `toAddCon` is closed as a submagma of `M × M`. -/
  isClosed' : AddCon.IsClosed toAddCon

namespace ClosedAddCon
variable {M : Type*} [Add M]

/-- Coercion from `ClosedAddCon M` to binary relations `M → M → Prop`. -/
instance instFunLike : FunLike (ClosedAddCon M) M (M → Prop) where
  coe θ := ⇑θ.toAddCon
  coe_injective θ₁ θ₂ h := by cases θ₁; cases θ₂; congr; exact DFunLike.coe_injective h

/-- Membership `(x, y) ∈ θ` for a bundled closed congruence `θ : ClosedAddCon M`. -/
instance instMembershipProd : Membership (M × M) (ClosedAddCon M) := ⟨fun θ p ↦ θ p.1 p.2⟩

/-- `ClosedAddCon.toAddCon` is injective. -/
theorem toAddCon_injective : Function.Injective (toAddCon (M := M)) :=
  fun θ₁ θ₂ h ↦ by cases θ₁; cases θ₂; congr

/-- Every `θ : ClosedAddCon M` satisfies `AddCon.IsClosed`. -/
theorem isClosed (θ : ClosedAddCon M) : AddCon.IsClosed θ.toAddCon := θ.isClosed'
@[simp] theorem coe_toAddCon (θ : ClosedAddCon M) : ⇑θ.toAddCon = ⇑θ := rfl
@[simp] theorem mk_apply (c : AddCon M) (hc : AddCon.IsClosed c) (x y : M) :
    (⟨c, hc⟩ : ClosedAddCon M) x y ↔ c x y := Iff.rfl

/-- Partial order on `ClosedAddCon M` inherited from `AddCon M`. -/
instance instPartialOrder : PartialOrder (ClosedAddCon M) :=
  PartialOrder.lift toAddCon toAddCon_injective

@[simp, grind =] theorem toAddCon_le_iff {θ₁ θ₂ : ClosedAddCon M} :
    θ₁.toAddCon ≤ θ₂.toAddCon ↔ θ₁ ≤ θ₂ := Iff.rfl
theorem le_def {θ₁ θ₂ : ClosedAddCon M} : θ₁ ≤ θ₂ ↔ ∀ ⦃x y : M⦄, θ₁ x y → θ₂ x y := Iff.rfl

/-- Top closed congruence `⊤ = M × M`. -/
instance instTop : Top (ClosedAddCon M) := ⟨⟨⊤, AddCon.isClosed_top⟩⟩
/-- Binary meet `θ₁ ⊓ θ₂` of closed congruences via intersection. -/
instance instMin : Min (ClosedAddCon M) :=
  ⟨fun θ₁ θ₂ ↦ ⟨θ₁.toAddCon ⊓ θ₂.toAddCon, θ₁.isClosed.inf θ₂.isClosed⟩⟩
/-- Binary join `θ₁ ⊔ θ₂ = closedAddConGen (θ₁ ∪ θ₂)` of closed congruences. -/
instance instMax : Max (ClosedAddCon M) :=
  ⟨fun θ₁ θ₂ ↦ ⟨AddMagma.closedAddConGen ({p : M × M | θ₁ p.1 p.2} ∪ {p : M × M | θ₂ p.1 p.2}),
    AddMagma.closedAddConGen_isClosed _⟩⟩
/-- Infimum of a family of closed congruences via intersection. -/
instance instInfSet : InfSet (ClosedAddCon M) :=
  ⟨fun S ↦ ⟨sInf (toAddCon '' S), AddCon.isClosed_sInf (by rintro _ ⟨θ, -, rfl⟩; exact θ.isClosed)⟩⟩
/-- Supremum of a set of closed congruences on an additive magma `M`. -/
instance instSupSet : SupSet (ClosedAddCon M) :=
  ⟨fun S ↦ ⟨AddMagma.closedAddConGen (⋃ θ ∈ S, {p : M × M | θ p.1 p.2}),
    AddMagma.closedAddConGen_isClosed _⟩⟩

@[simp] theorem toAddCon_top : (⊤ : ClosedAddCon M).toAddCon = ⊤ := rfl
@[simp] theorem toAddCon_inf (θ₁ θ₂ : ClosedAddCon M) :
    (θ₁ ⊓ θ₂).toAddCon = θ₁.toAddCon ⊓ θ₂.toAddCon := rfl
@[simp] theorem toAddCon_sup (θ₁ θ₂ : ClosedAddCon M) : (θ₁ ⊔ θ₂).toAddCon =
    AddMagma.closedAddConGen ({p : M × M | θ₁ p.1 p.2} ∪ {p : M × M | θ₂ p.1 p.2}) := rfl
@[simp] theorem toAddCon_sInf (S : Set (ClosedAddCon M)) :
    (sInf S).toAddCon = sInf (toAddCon '' S) := rfl
@[simp] theorem toAddCon_sSup (S : Set (ClosedAddCon M)) :
    (sSup S).toAddCon = AddMagma.closedAddConGen (⋃ θ ∈ S, {p : M × M | θ p.1 p.2}) := rfl
@[simp] theorem top_apply (x y : M) : (⊤ : ClosedAddCon M) x y := trivial
@[simp] theorem inf_apply (θ₁ θ₂ : ClosedAddCon M) (x y : M) :
    (θ₁ ⊓ θ₂) x y ↔ θ₁ x y ∧ θ₂ x y := Iff.rfl

section EquidecLattice
variable [IsEquidecAddMagma M]

/-- Bottom closed congruence `⊥ = Δ(M)` on an equidecomposable magma `M`. -/
instance instBot : Bot (ClosedAddCon M) := ⟨⟨⊥, AddCon.isClosed_bot⟩⟩
@[simp] theorem toAddCon_bot : (⊥ : ClosedAddCon M).toAddCon = ⊥ := rfl
@[simp] theorem bot_apply (x y : M) : (⊥ : ClosedAddCon M) x y ↔ x = y := Iff.rfl

/-- On an equidecomposable magma `M`, `ClosedAddCon M` forms a complete lattice with bounds
`⊥ = Δ(M)` and `⊤ = M²`, meet `θ ⊓ θ'`, and join `closedAddConGen (θ ∪ θ')`. -/
instance instCompleteLattice : CompleteLattice (ClosedAddCon M) where
  __ := instPartialOrder
  sup := (· ⊔ ·)
  le_sup_left _ _ x y h := AddMagma.mem_closedAddConGen_of_mem (p := (x, y)) (Or.inl h)
  le_sup_right _ _ x y h := AddMagma.mem_closedAddConGen_of_mem (p := (x, y)) (Or.inr h)
  sup_le _ _ θ₃ h₁ h₂ := (AddMagma.closedAddConGen_le_iff θ₃.isClosed).mpr fun _ hp ↦
    hp.elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  sSup := SupSet.sSup
  isLUB_sSup _ :=
    ⟨fun _ hθ x y hxy ↦ AddMagma.mem_closedAddConGen_of_mem (p := (x, y)) (Set.mem_biUnion hθ hxy),
      fun b hb ↦ (AddMagma.closedAddConGen_le_iff b.isClosed).mpr fun _ hp ↦ by
        obtain ⟨θ, hθ, hpθ⟩ := Set.mem_iUnion₂.mp hp; exact hb hθ hpθ⟩
  sInf := InfSet.sInf
  isGLB_sInf _ := ⟨fun θ hθ _ _ h ↦ h θ.toAddCon ⟨θ, hθ, rfl⟩,
    by intro _ hb _ _ h c hc; rcases hc with ⟨θ, hθ, rfl⟩; exact hb hθ h⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le θ := bot_le (a := θ.toAddCon)

end EquidecLattice
end ClosedAddCon

/-! ### 4. Presentations, Equidecomposable Free Products, and $\mathbb{E}$-Magmas -/

namespace AddMagma

/-- The equidecomposable magma $\langle A \mid R \rangle_\boxminus = \mathbb{M}_A / \boxminus(R)$
presented by generator type `A` and relation set `R ⊆ FreeAddMagma A × FreeAddMagma A`. -/
def PresentedEquidec (A : Type u) (R : Set (FreeAddMagma A × FreeAddMagma A)) : Type u :=
  (closedAddConGen R).Quotient

namespace PresentedEquidec
section Basic
variable {A : Type u}

/-- Magma addition on `PresentedEquidec A R`. -/
instance instAdd (R : Set (FreeAddMagma A × FreeAddMagma A)) : Add (PresentedEquidec A R) :=
  inferInstanceAs (Add (closedAddConGen R).Quotient)
/-- Every presented magma `PresentedEquidec A R` is equidecomposable. -/
instance instIsEquidecAddMagma (R : Set (FreeAddMagma A × FreeAddMagma A)) :
    IsEquidecAddMagma (PresentedEquidec A R) :=
  inferInstanceAs (IsEquidecAddMagma (closedAddConGen R).Quotient)

/-- Canonical surjective homomorphism `FreeAddMagma A →ₙ+ PresentedEquidec A R`. -/
def mk (R : Set (FreeAddMagma A × FreeAddMagma A)) : FreeAddMagma A →ₙ+ PresentedEquidec A R :=
  (closedAddConGen R).mkAddHom
lemma mk_def (R : Set (FreeAddMagma A × FreeAddMagma A)) : mk R = (closedAddConGen R).mkAddHom :=
  rfl
/-- `PresentedEquidec.mk R` is surjective. -/
theorem mk_surjective (R : Set (FreeAddMagma A × FreeAddMagma A)) : Function.Surjective (mk R) :=
  Quotient.mk''_surjective

/-- Canonical generator map `A → PresentedEquidec A R`. -/
def of (R : Set (FreeAddMagma A × FreeAddMagma A)) (a : A) : PresentedEquidec A R :=
  mk R (_root_.FreeAddMagma.of a)
lemma of_def (R : Set (FreeAddMagma A × FreeAddMagma A)) (a : A) :
    of R a = mk R (_root_.FreeAddMagma.of a) := rfl
@[simp, grind =] theorem mk_of (R : Set (FreeAddMagma A × FreeAddMagma A)) (a : A) :
    mk R (_root_.FreeAddMagma.of a) = of R a := rfl
theorem mk_eq_mk_iff {R : Set (FreeAddMagma A × FreeAddMagma A)} {u v : FreeAddMagma A} :
    mk R u = mk R v ↔ closedAddConGen R u v := (closedAddConGen R).eq
/-- Every defining relation `(u, v) ∈ R` holds in `PresentedEquidec A R`. -/
theorem mk_eq_of_mem {R : Set (FreeAddMagma A × FreeAddMagma A)} {u v : FreeAddMagma A}
    (h : (u, v) ∈ R) : mk R u = mk R v :=
  mk_eq_mk_iff.mpr (mem_closedAddConGen_of_mem (p := (u, v)) h)
end Basic

section Lift
variable {A : Type u} {N : Type*} [Add N]

/-- Homomorphisms out of `PresentedEquidec A R` are determined by values on `of R a`. -/
@[ext] theorem hom_ext {R : Set (FreeAddMagma A × FreeAddMagma A)}
    {g₁ g₂ : PresentedEquidec A R →ₙ+ N} (h : ∀ a : A, g₁ (of R a) = g₂ (of R a)) : g₁ = g₂ :=
  AddCon.quotient_hom_ext (c := closedAddConGen R) (by ext a; exact h a)
/-- Universal property of `PresentedEquidec A R` into any equidecomposable magma `N`. -/
def lift [IsEquidecAddMagma N] (R : Set (FreeAddMagma A × FreeAddMagma A)) (f : A → N)
    (hf : ∀ p ∈ R, _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2) :
    PresentedEquidec A R →ₙ+ N :=
  closedAddConGenLift R (_root_.FreeAddMagma.lift f) hf
lemma lift_def [IsEquidecAddMagma N] (R : Set (FreeAddMagma A × FreeAddMagma A)) (f : A → N)
    (hf : ∀ p ∈ R, _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2) :
    lift R f hf = closedAddConGenLift R (_root_.FreeAddMagma.lift f) hf := rfl
@[simp, grind =] theorem lift_mk [IsEquidecAddMagma N] (R : Set (FreeAddMagma A × FreeAddMagma A))
    (f : A → N) (hf : ∀ p ∈ R, _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2)
    (x : FreeAddMagma A) : lift R f hf (mk R x) = _root_.FreeAddMagma.lift f x := rfl
@[simp, grind =] theorem lift_of [IsEquidecAddMagma N] (R : Set (FreeAddMagma A × FreeAddMagma A))
    (f : A → N) (hf : ∀ p ∈ R, _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2)
    (a : A) : lift R f hf (of R a) = f a := rfl
end Lift
end PresentedEquidec

/-- An additive magma `M` is finitely presented equidecomposable if `M ≃+ PresentedEquidec A R`
for some finite generator type `A` and finite relation set `R`. -/
def IsFinitelyPresentedEquidec (M : Type u) [Add M] : Prop :=
  ∃ (A : Type u) (_ : Finite A) (R : Set (FreeAddMagma A × FreeAddMagma A)),
    R.Finite ∧ Nonempty (M ≃+ AddMagma.PresentedEquidec A R)

lemma isFinitelyPresentedEquidec_def (M : Type u) [Add M] :
    IsFinitelyPresentedEquidec M ↔
      ∃ (A : Type u) (_ : Finite A) (R : Set (FreeAddMagma A × FreeAddMagma A)),
        R.Finite ∧ Nonempty (M ≃+ AddMagma.PresentedEquidec A R) := Iff.rfl

/-- Every finitely presented equidecomposable magma is equidecomposable. -/
theorem IsFinitelyPresentedEquidec.isEquidecAddMagma {M : Type u} [Add M]
    (hM : IsFinitelyPresentedEquidec M) : IsEquidecAddMagma M := by
  obtain ⟨_, _, _, _, ⟨e⟩⟩ := hM; exact AddEquiv.isEquidecAddMagma e

/-- `PresentedEquidec A R` is finitely presented whenever `A` and `R` are finite. -/
theorem PresentedEquidec.isFinitelyPresentedEquidec {A : Type u} [Finite A]
    {R : Set (FreeAddMagma A × FreeAddMagma A)} (hR : R.Finite) :
    IsFinitelyPresentedEquidec (PresentedEquidec A R) :=
  ⟨A, inferInstance, R, hR, ⟨AddEquiv.refl _⟩⟩

end AddMagma

/-- Invariance of `AddMagma.IsFinitelyPresentedEquidec` under additive magma isomorphism. -/
theorem AddEquiv.isFinitelyPresentedEquidec_iff {M N : Type u} [Add M] [Add N]
    (e : M ≃+ N) : AddMagma.IsFinitelyPresentedEquidec M ↔ AddMagma.IsFinitelyPresentedEquidec N :=
  ⟨fun ⟨A, hA, R, hR, ⟨eM⟩⟩ ↦ ⟨A, hA, R, hR, ⟨e.symm.trans eM⟩⟩,
    fun ⟨A, hA, R, hR, ⟨eN⟩⟩ ↦ ⟨A, hA, R, hR, ⟨e.trans eN⟩⟩⟩

namespace AddMagma

/-- Defining addition-table relations on `FreeAddMagma (M ⊕ N)` for `EquidecFreeProd M N`. -/
def equidecFreeProdRelSet (M N : Type u) [Add M] [Add N] :
    Set (FreeAddMagma (M ⊕ N) × FreeAddMagma (M ⊕ N)) :=
  (Set.range fun p : M × M ↦ (_root_.FreeAddMagma.of (Sum.inl (p.1 + p.2)),
    _root_.FreeAddMagma.of (Sum.inl p.1) + _root_.FreeAddMagma.of (Sum.inl p.2))) ∪
  (Set.range fun q : N × N ↦ (_root_.FreeAddMagma.of (Sum.inr (q.1 + q.2)),
    _root_.FreeAddMagma.of (Sum.inr q.1) + _root_.FreeAddMagma.of (Sum.inr q.2)))

/-- Intrinsic equidecomposable free product $M * N$ of two additive magmas `M` and `N`, defined as
`PresentedEquidec (M ⊕ N)` modulo the addition relations of `M` and `N`. -/
def EquidecFreeProd (M N : Type u) [Add M] [Add N] : Type u :=
  PresentedEquidec (M ⊕ N) (equidecFreeProdRelSet M N)

namespace EquidecFreeProd
section Basic
variable {M N M' N' : Type u} [Add M] [Add N] [Add M'] [Add N'] {Q : Type*} [Add Q]

/-- Magma addition on `EquidecFreeProd M N`. -/
instance instAdd : Add (EquidecFreeProd M N) :=
  inferInstanceAs (Add (PresentedEquidec (M ⊕ N) (equidecFreeProdRelSet M N)))

/-- `EquidecFreeProd M N` is always an equidecomposable magma. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma (EquidecFreeProd M N) :=
  inferInstanceAs (IsEquidecAddMagma (PresentedEquidec (M ⊕ N) (equidecFreeProdRelSet M N)))

/-- Left canonical homomorphism `M →ₙ+ EquidecFreeProd M N`. -/
def inl : M →ₙ+ EquidecFreeProd M N where
  toFun m := PresentedEquidec.of (equidecFreeProdRelSet M N) (Sum.inl m)
  map_add' m₁ m₂ := PresentedEquidec.mk_eq_of_mem (Or.inl ⟨(m₁, m₂), rfl⟩)

/-- Right canonical homomorphism `N →ₙ+ EquidecFreeProd M N`. -/
def inr : N →ₙ+ EquidecFreeProd M N where
  toFun n := PresentedEquidec.of (equidecFreeProdRelSet M N) (Sum.inr n)
  map_add' n₁ n₂ := PresentedEquidec.mk_eq_of_mem (Or.inr ⟨(n₁, n₂), rfl⟩)

/-- Homomorphisms out of `EquidecFreeProd M N` are determined by compositions with `inl`/`inr`. -/
@[ext] theorem hom_ext {φ ψ : EquidecFreeProd M N →ₙ+ Q}
    (hl : φ.comp inl = ψ.comp inl) (hr : φ.comp inr = ψ.comp inr) : φ = ψ :=
  PresentedEquidec.hom_ext fun s ↦ s.rec (DFunLike.congr_fun hl) (DFunLike.congr_fun hr)

/-- Universal coproduct property of `EquidecFreeProd M N` into any equidecomposable magma `Q`. -/
def lift [IsEquidecAddMagma Q] (f : M →ₙ+ Q) (g : N →ₙ+ Q) : EquidecFreeProd M N →ₙ+ Q :=
  PresentedEquidec.lift (equidecFreeProdRelSet M N) (Sum.elim f g) <| by
    rintro _ (⟨⟨m₁, m₂⟩, rfl⟩ | ⟨⟨n₁, n₂⟩, rfl⟩)
    · exact map_add f m₁ m₂
    · exact map_add g n₁ n₂

@[simp, grind =] theorem lift_inl [IsEquidecAddMagma Q] (f : M →ₙ+ Q) (g : N →ₙ+ Q) (m : M) :
    lift f g (inl m) = f m := rfl
@[simp, grind =] theorem lift_inr [IsEquidecAddMagma Q] (f : M →ₙ+ Q) (g : N →ₙ+ Q) (n : N) :
    lift f g (inr n) = g n := rfl
@[simp, grind =] theorem lift_comp_inl [IsEquidecAddMagma Q] (f : M →ₙ+ Q) (g : N →ₙ+ Q) :
    (lift f g).comp inl = f := by ext m; rfl
@[simp, grind =] theorem lift_comp_inr [IsEquidecAddMagma Q] (f : M →ₙ+ Q) (g : N →ₙ+ Q) :
    (lift f g).comp inr = g := by ext n; rfl

/-- Isomorphism congruence of `EquidecFreeProd` with respect to both factors. -/
def congr (eM : M ≃+ M') (eN : N ≃+ N') : EquidecFreeProd M N ≃+ EquidecFreeProd M' N' :=
  let toHom := lift (inl.comp eM.toAddHom) (inr.comp eN.toAddHom)
  let invHom := lift (inl.comp eM.symm.toAddHom) (inr.comp eN.symm.toAddHom)
  have hleft : invHom.comp toHom = AddHom.id _ := by
    apply hom_ext <;> ext x <;> simp [toHom, invHom]
  have hright : toHom.comp invHom = AddHom.id _ := by
    apply hom_ext <;> ext x <;> simp [toHom, invHom]
  { toFun := toHom, invFun := invHom, left_inv := fun q ↦ DFunLike.congr_fun hleft q,
    right_inv := fun q ↦ DFunLike.congr_fun hright q, map_add' := map_add toHom }

@[simp, grind =] theorem congr_inl (eM : M ≃+ M') (eN : N ≃+ N') (m : M) :
    congr eM eN (inl m) = inl (eM m) := rfl
@[simp, grind =] theorem congr_inr (eM : M ≃+ M') (eN : N ≃+ N') (n : N) :
    congr eM eN (inr n) = inr (eN n) := rfl
@[simp, grind =] theorem congr_symm (eM : M ≃+ M') (eN : N ≃+ N') :
    (congr eM eN).symm = congr eM.symm eN.symm := rfl

end Basic
end EquidecFreeProd

namespace PresentedEquidec

/-- Presentation description of the equidecomposable free product:
$\langle A \mid R \rangle_\boxminus * \langle B \mid S \rangle_\boxminus \cong
\langle A \oplus B \mid R \sqcup S \rangle_\boxminus$. -/
def freeProdEquiv (A : Type u) (R : Set (FreeAddMagma A × FreeAddMagma A))
    (B : Type u) (S : Set (FreeAddMagma B × FreeAddMagma B)) :
    AddMagma.EquidecFreeProd (AddMagma.PresentedEquidec A R) (AddMagma.PresentedEquidec B S) ≃+
      AddMagma.PresentedEquidec (A ⊕ B)
        (Prod.map (_root_.FreeAddMagma.map Sum.inl) (_root_.FreeAddMagma.map Sum.inl) '' R ∪
          Prod.map (_root_.FreeAddMagma.map Sum.inr) (_root_.FreeAddMagma.map Sum.inr) '' S) :=
  let T : Set (FreeAddMagma (A ⊕ B) × FreeAddMagma (A ⊕ B)) :=
    Prod.map (_root_.FreeAddMagma.map Sum.inl) (_root_.FreeAddMagma.map Sum.inl) '' R ∪
      Prod.map (_root_.FreeAddMagma.map Sum.inr) (_root_.FreeAddMagma.map Sum.inr) '' S
  have hφA : _root_.FreeAddMagma.lift (fun a : A ↦ of T (Sum.inl a)) =
      (mk T).comp (_root_.FreeAddMagma.map Sum.inl) := by ext a; rfl
  have hφB : _root_.FreeAddMagma.lift (fun b : B ↦ of T (Sum.inr b)) =
      (mk T).comp (_root_.FreeAddMagma.map Sum.inr) := by ext b; rfl
  let φA : PresentedEquidec A R →ₙ+ PresentedEquidec (A ⊕ B) T :=
    lift R (fun a ↦ of T (Sum.inl a)) fun ⟨u, v⟩ huv ↦ by
      rw [hφA]; exact mk_eq_of_mem (Or.inl ⟨(u, v), huv, rfl⟩)
  let φB : PresentedEquidec B S →ₙ+ PresentedEquidec (A ⊕ B) T :=
    lift S (fun b ↦ of T (Sum.inr b)) fun ⟨u, v⟩ huv ↦ by
      rw [hφB]; exact mk_eq_of_mem (Or.inr ⟨(u, v), huv, rfl⟩)
  let g : A ⊕ B → EquidecFreeProd (PresentedEquidec A R) (PresentedEquidec B S) :=
    Sum.elim (fun a ↦ EquidecFreeProd.inl (of R a)) (fun b ↦ EquidecFreeProd.inr (of S b))
  have hgL : (_root_.FreeAddMagma.lift g).comp (_root_.FreeAddMagma.map Sum.inl) =
      EquidecFreeProd.inl.comp (mk R) := by ext a; rfl
  have hgR : (_root_.FreeAddMagma.lift g).comp (_root_.FreeAddMagma.map Sum.inr) =
      EquidecFreeProd.inr.comp (mk S) := by ext b; rfl
  let ψ : PresentedEquidec (A ⊕ B) T →ₙ+
      EquidecFreeProd (PresentedEquidec A R) (PresentedEquidec B S) :=
    lift T g (by
      rintro _ (⟨⟨u, v⟩, huv, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩)
      · exact (DFunLike.congr_fun hgL u).trans <|
          (congrArg EquidecFreeProd.inl (mk_eq_of_mem huv)).trans (DFunLike.congr_fun hgL v).symm
      · exact (DFunLike.congr_fun hgR u).trans <|
          (congrArg EquidecFreeProd.inr (mk_eq_of_mem huv)).trans (DFunLike.congr_fun hgR v).symm)
  let φ := EquidecFreeProd.lift φA φB
  have hleft : ψ.comp φ = AddHom.id _ := by
    apply EquidecFreeProd.hom_ext <;> apply hom_ext <;> intro x <;> rfl
  have hright : φ.comp ψ = AddHom.id _ := by apply hom_ext; rintro (a | b) <;> rfl
  { toFun := φ, invFun := ψ, left_inv := fun q ↦ DFunLike.congr_fun hleft q,
    right_inv := fun q ↦ DFunLike.congr_fun hright q, map_add' := map_add φ }

section FreeProdEquivSimp
variable (A : Type u) (R : Set (FreeAddMagma A × FreeAddMagma A))
  (B : Type u) (S : Set (FreeAddMagma B × FreeAddMagma B))

@[simp, grind =] theorem freeProdEquiv_inl_of (a : A) :
    freeProdEquiv A R B S (EquidecFreeProd.inl (of R a)) = of _ (Sum.inl a) := rfl
@[simp, grind =] theorem freeProdEquiv_inr_of (b : B) :
    freeProdEquiv A R B S (EquidecFreeProd.inr (of S b)) = of _ (Sum.inr b) := rfl
@[simp, grind =] theorem freeProdEquiv_symm_of_inl (a : A) :
    (freeProdEquiv A R B S).symm (of _ (Sum.inl a)) = EquidecFreeProd.inl (of R a) := rfl
@[simp, grind =] theorem freeProdEquiv_symm_of_inr (b : B) :
    (freeProdEquiv A R B S).symm (of _ (Sum.inr b)) = EquidecFreeProd.inr (of S b) := rfl
end FreeProdEquivSimp

end PresentedEquidec
end AddMagma

namespace FreeAddMagma

open _root_.FreeAddMagma

section EForm
variable {A B : Type u}

/-- With respect to the top submagma `⊤`, `submagmaSupport ⊤ z` equals `of '' varSet z`. -/
@[simp, grind =] theorem submagmaSupport_top (z : FreeAddMagma A) :
    submagmaSupport ⊤ z = of '' varSet z := by
  induction z with
  | ih1 a => rw [submagmaSupport_of, varSet_of, Set.image_singleton]
  | ih2 x y ihx ihy =>
    rw [submagmaSupport_add_of_mem (AddSubsemigroup.mem_top x) (AddSubsemigroup.mem_top y),
      varSet_add, Set.image_union, ihx, ihy]

@[grind =] theorem of_mem_submagmaSupport_top_iff {a : A} {z : FreeAddMagma A} :
    of a ∈ submagmaSupport ⊤ z ↔ a ∈ varSet z := by
  rw [submagmaSupport_top, of_injective.mem_set_image]

/-- A mapping `φ : A → FreeAddMagma A` is in E-form if `φ` is injective and `a ∈ varSet (φ a)` for
every `a : A`. -/
def IsEForm (φ : A → FreeAddMagma A) : Prop :=
  Function.Injective φ ∧ ∀ a : A, a ∈ varSet (φ a)

lemma isEForm_def (φ : A → FreeAddMagma A) :
    IsEForm φ ↔ Function.Injective φ ∧ ∀ a : A, a ∈ varSet (φ a) := Iff.rfl

/-- Characterization of `FreeAddMagma.IsEForm` via `FreeAddMagma.submagmaSupport ⊤`. -/
theorem isEForm_iff_submagmaSupport (φ : A → FreeAddMagma A) :
    IsEForm φ ↔
      Function.Injective φ ∧ ∀ a : A, of a ∈ submagmaSupport ⊤ (φ a) := by
  simp only [isEForm_def, of_mem_submagmaSupport_top_iff]

/-- Disjoint sum $\varphi \sqcup \psi : A \oplus B \to \mathbb{M}_{A \oplus B}$ of two mappings. -/
def sumMap (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) : A ⊕ B → FreeAddMagma (A ⊕ B) :=
  Sum.elim (map Sum.inl ∘ φ) (map Sum.inr ∘ ψ)

lemma sumMap_def (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) :
    sumMap φ ψ = Sum.elim (map Sum.inl ∘ φ) (map Sum.inr ∘ ψ) := rfl
@[simp, grind =] theorem sumMap_inl (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) (a : A) :
    sumMap φ ψ (Sum.inl a) = map Sum.inl (φ a) := rfl
@[simp, grind =] theorem sumMap_inr (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) (b : B) :
    sumMap φ ψ (Sum.inr b) = map Sum.inr (ψ b) := rfl

private lemma map_injective {α β : Type u} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y hxy
  induction x generalizing y with
  | ih1 a =>
    induction y with
    | ih1 _ => exact congrArg of (hf (of_injective hxy))
    | ih2 _ _ _ _ => rw [map_of, map_add] at hxy; exact (of_ne_add (f a) _ _ hxy).elim
  | ih2 _ _ ih₁ ih₂ =>
    induction y with
    | ih1 b => rw [map_add, map_of] at hxy; exact (add_ne_of _ _ (f b) hxy).elim
    | ih2 _ _ _ _ =>
      rw [map_add, map_add, add_eq_add_iff] at hxy; exact congrArg₂ (· + ·) (ih₁ hxy.1) (ih₂ hxy.2)

private lemma map_inl_ne_map_inr (x : FreeAddMagma A) (y : FreeAddMagma B) :
    map Sum.inl x ≠ map Sum.inr y := by
  intro h; obtain ⟨a, ha⟩ := varSet_nonempty x
  have hmem : Sum.inl a ∈ varSet (map Sum.inr y) := by
    rw [← h, varSet_map]; exact ⟨a, ha, rfl⟩
  rw [varSet_map] at hmem; obtain ⟨_, -, hab⟩ := hmem; exact Sum.inl_ne_inr hab.symm

/-- If `φ` and `ψ` are in E-form, then `FreeAddMagma.sumMap φ ψ` is also in E-form. -/
theorem IsEForm.sumMap {φ : A → FreeAddMagma A} {ψ : B → FreeAddMagma B}
    (hφ : IsEForm φ) (hψ : IsEForm ψ) : IsEForm (sumMap φ ψ) := by
  refine ⟨?_, ?_⟩
  · rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (hφ.1 (map_injective Sum.inl_injective h))
    · exact (map_inl_ne_map_inr (φ a₁) (ψ b₂) h).elim
    · exact (map_inl_ne_map_inr (φ a₂) (ψ b₁) h.symm).elim
    · exact congrArg Sum.inr (hψ.1 (map_injective Sum.inr_injective h))
  · rintro (a | b) <;> simp only [sumMap_inl, sumMap_inr, varSet_map]
    · exact ⟨a, hφ.2 a, rfl⟩
    · exact ⟨b, hψ.2 b, rfl⟩

/-- On `Unit`, every constant mapping `fun _ : Unit ↦ x` into `CyclicFreeAddMagma` is in E-form. -/
theorem isEForm_const_unit (x : CyclicFreeAddMagma) : IsEForm (fun _ : Unit ↦ x) := by
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := varSet_nonempty x; exact Subsingleton.elim b a ▸ hb

end EForm
end FreeAddMagma

namespace AddMagma

/-- The $\mathbb{E}$-magma $\mathbb{E}(\varphi) = \mathbb{M}_A / \boxminus(\varphi)$ associated to
a mapping `φ : A → FreeAddMagma A`, presented by `of a ≈ φ a` for `a : A`. -/
def EMagma {A : Type u} (φ : A → FreeAddMagma A) : Type u :=
  AddMagma.PresentedEquidec A (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a))

namespace EMagma
section Basic
variable {A : Type u}

/-- Magma addition on `EMagma φ`. -/
instance instAdd (φ : A → FreeAddMagma A) : Add (EMagma φ) :=
  inferInstanceAs
    (Add (PresentedEquidec A (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a))))
/-- Every $\mathbb{E}$-magma `EMagma φ` is equidecomposable. -/
instance instIsEquidecAddMagma (φ : A → FreeAddMagma A) : IsEquidecAddMagma (EMagma φ) :=
  inferInstanceAs (IsEquidecAddMagma
    (PresentedEquidec A (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a))))
/-- Canonical surjective projection `FreeAddMagma A →ₙ+ EMagma φ`. -/
def proj (φ : A → FreeAddMagma A) : FreeAddMagma A →ₙ+ EMagma φ :=
  PresentedEquidec.mk (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a))
lemma proj_def (φ : A → FreeAddMagma A) :
    proj φ = PresentedEquidec.mk (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a)) := rfl
/-- Canonical generator assignment `A → EMagma φ`. -/
def gen (φ : A → FreeAddMagma A) (a : A) : EMagma φ :=
  PresentedEquidec.of (Set.range fun b : A ↦ (_root_.FreeAddMagma.of b, φ b)) a
lemma gen_def (φ : A → FreeAddMagma A) (a : A) : gen φ a = proj φ (_root_.FreeAddMagma.of a) := rfl
theorem proj_of (φ : A → FreeAddMagma A) (a : A) : proj φ (_root_.FreeAddMagma.of a) = gen φ a :=
  rfl
/-- Fundamental defining relation `[a] = [\varphi(a)]` in `EMagma φ`. -/
@[simp, grind =] theorem gen_eq_proj_apply (φ : A → FreeAddMagma A) (a : A) :
    gen φ a = proj φ (φ a) := PresentedEquidec.mk_eq_of_mem ⟨a, rfl⟩
end Basic

section Lift
variable {A : Type u} {N : Type*} [Add N]
/-- Homomorphisms out of `EMagma φ` are uniquely determined by their values on `EMagma.gen φ`. -/
@[ext] theorem hom_ext {φ : A → FreeAddMagma A} {g₁ g₂ : EMagma φ →ₙ+ N}
    (h : ∀ a : A, g₁ (gen φ a) = g₂ (gen φ a)) : g₁ = g₂ := PresentedEquidec.hom_ext h
/-- Universal property of `EMagma φ` into any equidecomposable magma `N`. -/
def lift [IsEquidecAddMagma N] (φ : A → FreeAddMagma A) (f : A → N)
    (hf : ∀ a : A, f a = _root_.FreeAddMagma.lift f (φ a)) : EMagma φ →ₙ+ N :=
  PresentedEquidec.lift (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a)) f <| by
    rintro _ ⟨a, rfl⟩; exact hf a
lemma lift_def [IsEquidecAddMagma N] (φ : A → FreeAddMagma A) (f : A → N)
    (hf : ∀ a : A, f a = _root_.FreeAddMagma.lift f (φ a)) :
    lift φ f hf = PresentedEquidec.lift
      (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a)) f
      (by rintro _ ⟨a, rfl⟩; exact hf a) := rfl
@[simp, grind =] theorem lift_proj [IsEquidecAddMagma N] (φ : A → FreeAddMagma A) (f : A → N)
    (hf : ∀ a : A, f a = _root_.FreeAddMagma.lift f (φ a)) (x : FreeAddMagma A) :
    lift φ f hf (proj φ x) = _root_.FreeAddMagma.lift f x := rfl
theorem lift_gen [IsEquidecAddMagma N] (φ : A → FreeAddMagma A) (f : A → N)
    (hf : ∀ a : A, f a = _root_.FreeAddMagma.lift f (φ a)) (a : A) :
    lift φ f hf (gen φ a) = f a := rfl
end Lift

/-- The equidecomposable free product $\mathbb{E}(\varphi) * \mathbb{E}(\psi)$ is canonically
isomorphic to $\mathbb{E}(\varphi \sqcup \psi)$. -/
def freeProdEquiv {A B : Type u} (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) :
    EquidecFreeProd (EMagma φ) (EMagma ψ) ≃+ EMagma (FreeAddMagma.sumMap φ ψ) :=
  have hrel :
      Prod.map (_root_.FreeAddMagma.map Sum.inl) (_root_.FreeAddMagma.map Sum.inl) ''
          (Set.range fun a : A ↦ (_root_.FreeAddMagma.of a, φ a)) ∪
        Prod.map (_root_.FreeAddMagma.map Sum.inr) (_root_.FreeAddMagma.map Sum.inr) ''
          (Set.range fun b : B ↦ (_root_.FreeAddMagma.of b, ψ b)) =
      Set.range (fun s : A ⊕ B ↦ (_root_.FreeAddMagma.of s, FreeAddMagma.sumMap φ ψ s)) := by
    ext p; constructor
    · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
    · rintro ⟨a | b, rfl⟩
      · exact Or.inl ⟨(_root_.FreeAddMagma.of a, φ a), ⟨a, rfl⟩, rfl⟩
      · exact Or.inr ⟨(_root_.FreeAddMagma.of b, ψ b), ⟨b, rfl⟩, rfl⟩
  (PresentedEquidec.freeProdEquiv A _ B _).trans (_root_.AddCon.congr (.refl _) (by rw [hrel]; rfl))
end EMagma

/-- The cyclic equidecomposable magma $\mathcal{C}_x = \mathbb{E}(1 \approx x)$ associated to an
element `x : CyclicFreeAddMagma`. -/
def CyclicEquidecMagma (x : CyclicFreeAddMagma) : Type := AddMagma.EMagma (fun _ : Unit ↦ x)

namespace CyclicEquidecMagma
/-- Magma addition on `CyclicEquidecMagma x`. -/
instance instAdd (x : CyclicFreeAddMagma) : Add (CyclicEquidecMagma x) :=
  inferInstanceAs (Add (EMagma (fun _ : Unit ↦ x)))
/-- Every cyclic equidecomposable magma `CyclicEquidecMagma x` is equidecomposable. -/
instance instIsEquidecAddMagma (x : CyclicFreeAddMagma) :
    IsEquidecAddMagma (CyclicEquidecMagma x) :=
  inferInstanceAs (IsEquidecAddMagma (EMagma (fun _ : Unit ↦ x)))
/-- Canonical projection `CyclicFreeAddMagma →ₙ+ CyclicEquidecMagma x`. -/
def proj (x : CyclicFreeAddMagma) : CyclicFreeAddMagma →ₙ+ CyclicEquidecMagma x :=
  EMagma.proj (fun _ : Unit ↦ x)
lemma proj_def (x : CyclicFreeAddMagma) : proj x = EMagma.proj (fun _ : Unit ↦ x) := rfl
/-- Distinguished generator `[1]` of `CyclicEquidecMagma x`. -/
def gen (x : CyclicFreeAddMagma) : CyclicEquidecMagma x := EMagma.gen (fun _ : Unit ↦ x) ()
lemma gen_def (x : CyclicFreeAddMagma) : gen x = EMagma.gen (fun _ : Unit ↦ x) () := rfl
@[simp, grind =] theorem gen_eq_proj_self (x : CyclicFreeAddMagma) : gen x = proj x x :=
  EMagma.gen_eq_proj_apply (fun _ : Unit ↦ x) ()
end CyclicEquidecMagma
end AddMagma

end Papers.arxiv_2407_17698

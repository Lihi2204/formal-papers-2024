module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Harding, Joseph McDonald, Miguel
   Peinado, "Monadic ortholattices: completions and duality", arXiv:2406.06917,
   https://arxiv.org/abs/2406.06917v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Topology.Spectral.QuantifierAlgebra
public import Mathlib.Order.Closure

/-!
# Preliminaries on Monadic Ortholattices, Orthoframes, and Bi-Orthogonally Closed Sets

This module formalizes Section 2 ("Preliminaries") of John Harding, Joseph McDonald, and Miguel
Peinado, *Monadic ortholattices: completions and duality* (`arXiv:2406.06917`), in Lean with
standard axioms: complete ortholattices and generalized De Morgan laws, ortholattice and monadic
ortholattice morphisms and isomorphisms, closure-operator calculus and finite join preservation for
`MonadicOrtholattice`, the Halmos `MonadicBooleanAlgebra` bridge, a twelve-element non-orthomodular
witness `BenzeneBoolMOL`, orthoframes, MacLaren and Goldblatt frames (`MacLarenFrame`,
`ProperFilter`, `GoldblattFrame`, `pfilterGen`), the complete ortholattice $\mathcal{B}(X)$ of
bi-orthogonally closed subsets (`BiorthClosed`), the MacLaren and Goldblatt embeddings, monadic
orthoframes (`MonadicOrthoframe`), the induced quantifier $\exists A = R[A]^{\perp\perp}$ on
$\mathcal{B}(X)$, and the MacLaren monadic embedding (`macLarenMonadicEmb`).

## Main declarations

- `Papers.arxiv_2406_06917.CompleteOrtholattice`,
  `Papers.arxiv_2406_06917.ortholatticeComplOrderIso`, `Papers.arxiv_2406_06917.compl_sSup`,
  `Papers.arxiv_2406_06917.compl_sInf`, `Papers.arxiv_2406_06917.OrtholatticeHom`,
  `Papers.arxiv_2406_06917.OrtholatticeIso`.
- `Papers.arxiv_2406_06917.MonadicOrtholattice`,
  `Papers.arxiv_2406_06917.MonadicOrtholatticeHom`,
  `Papers.arxiv_2406_06917.MonadicOrtholatticeIso`, `Papers.arxiv_2406_06917.BenzeneBoolMOL`.
- `Papers.arxiv_2406_06917.Orthoframe`, `Papers.arxiv_2406_06917.MacLarenFrame`,
  `Papers.arxiv_2406_06917.ProperFilter`, `Papers.arxiv_2406_06917.GoldblattFrame`,
  `Papers.arxiv_2406_06917.pfilterGen`, `Papers.arxiv_2406_06917.orthSet`,
  `Papers.arxiv_2406_06917.biorthSet`, `Papers.arxiv_2406_06917.IsBiorthClosed`,
  `Papers.arxiv_2406_06917.BiorthClosed`.
- `Papers.arxiv_2406_06917.macLarenEmb`, `Papers.arxiv_2406_06917.goldblattEmb`,
  `Papers.arxiv_2406_06917.relImage`, `Papers.arxiv_2406_06917.MonadicOrthoframe`,
  `Papers.arxiv_2406_06917.macLarenMonadicEmb`.

## Source correspondence

Section 2 ("Preliminaries", lines 113–160 of `AUsample.tex` in `arXiv:2406.06917v1`):
- Definition 2.1: `Ortholattice`, `MonadicOrtholattice`, `MonadicOrtholattice.closureOperator`,
  `MonadicOrtholatticeHom`, `MonadicOrtholatticeIso`, `BenzeneBoolMOL`.
- Defs. 2.2–2.3: `Orthoframe`, `MacLarenFrame`, `ProperFilter`, `GoldblattFrame`, `pfilterGen`.
- Definition 2.4: `orthSet`, `biorthSet`, `biorthClosure`, `IsBiorthClosed`, `BiorthClosed`.
- Proposition 2.5: `macLarenEmb`, `goldblattEmb`, `IsBiorthClosed.mem_of_le`.
- Definition 2.6: `relImage`, `MonadicOrthoframe`.
- Propositions 2.7–2.8: `BiorthClosed.instMonadicOrtholattice`,
  `MacLarenFrame.instMonadicOrthoframe`, `macLarenMonadicEmb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06917

/-! ### Generalized De Morgan laws and ortholattice morphisms -/

/-- Orthocomplementation on an ortholattice `L` defines an order isomorphism `L ≃o Lᵒᵈ`. -/
def ortholatticeComplOrderIso (L : Type*) [Ortholattice L] : L ≃o Lᵒᵈ where
  toFun a := OrderDual.toDual aᶜ
  invFun a := (OrderDual.ofDual a)ᶜ
  left_inv a := Ortholattice.compl_compl a
  right_inv a := congrArg OrderDual.toDual (Ortholattice.compl_compl (OrderDual.ofDual a))
  map_rel_iff' := Ortholattice.compl_le_compl_iff

/-- Forward evaluation of `ortholatticeComplOrderIso`. -/
@[simp, grind =] theorem ortholatticeComplOrderIso_apply {L : Type*} [Ortholattice L] (a : L) :
    ortholatticeComplOrderIso L a = OrderDual.toDual aᶜ := rfl
/-- Inverse evaluation of `ortholatticeComplOrderIso`. -/
@[simp, grind =] theorem ortholatticeComplOrderIso_symm_apply {L : Type*} [Ortholattice L]
    (a : Lᵒᵈ) : (ortholatticeComplOrderIso L).symm a = (OrderDual.ofDual a)ᶜ := rfl

/-- A complete ortholattice is a complete lattice equipped with a compatible ortholattice
complementation sharing the same underlying lattice and bounded order. -/
class CompleteOrtholattice (L : Type*) extends CompleteLattice L, Ortholattice L

/-- Every complete Boolean algebra is a complete ortholattice. -/
instance (priority := 100) completeBooleanAlgebraToCompleteOrtholattice
    {B : Type*} [CompleteBooleanAlgebra B] : CompleteOrtholattice B where
  __ := (inferInstance : CompleteLattice B)
  __ := BooleanAlgebra.toOrtholattice

/-- Generalized De Morgan law for indexed meets: `(⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ`. -/
theorem compl_iInf {ι : Sort*} {L : Type*} [CompleteOrtholattice L] (f : ι → L) :
    (⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ :=
  le_antisymm
    (Ortholattice.compl_le_iff_compl_le.mpr <|
      le_iInf fun i ↦ Ortholattice.compl_le_iff_compl_le.mpr <| le_iSup (fun j ↦ (f j)ᶜ) i)
    (iSup_le fun i ↦ Ortholattice.compl_anti (iInf_le f i))

/-- Generalized De Morgan law for indexed joins: `(⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ`. -/
theorem compl_iSup {ι : Sort*} {L : Type*} [CompleteOrtholattice L] (f : ι → L) :
    (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ := by
  apply Ortholattice.compl_injective
  rw [Ortholattice.compl_compl, compl_iInf]; simp only [Ortholattice.compl_compl]

/-- Generalized De Morgan law for set infima: `(sInf S)ᶜ = ⨆ a ∈ S, aᶜ`. -/
theorem compl_sInf {L : Type*} [CompleteOrtholattice L] (S : Set L) :
    (sInf S)ᶜ = ⨆ a ∈ S, aᶜ := by simp only [sInf_eq_iInf, compl_iInf]
/-- Generalized De Morgan law for set suprema: `(sSup S)ᶜ = ⨅ a ∈ S, aᶜ`. -/
theorem compl_sSup {L : Type*} [CompleteOrtholattice L] (S : Set L) :
    (sSup S)ᶜ = ⨅ a ∈ S, aᶜ := by simp only [sSup_eq_iSup, compl_iSup]
/-- Set-image generalized De Morgan law for `sInf`: `(sInf S)ᶜ = sSup (Compl.compl '' S)`. -/
theorem compl_sInf_image {L : Type*} [CompleteOrtholattice L] (S : Set L) :
    (sInf S)ᶜ = sSup (Compl.compl '' S) := (compl_sInf S).trans sSup_image.symm
/-- Set-image generalized De Morgan law for `sSup`: `(sSup S)ᶜ = sInf (Compl.compl '' S)`. -/
theorem compl_sSup_image {L : Type*} [CompleteOrtholattice L] (S : Set L) :
    (sSup S)ᶜ = sInf (Compl.compl '' S) := (compl_sSup S).trans sInf_image.symm

/-- The cartesian product of two ortholattices is an ortholattice under componentwise operations. -/
instance instOrtholatticeProd {L M : Type*} [Ortholattice L] [Ortholattice M] :
    Ortholattice (L × M) where
  compl_compl x := Prod.ext (Ortholattice.compl_compl x.1) (Ortholattice.compl_compl x.2)
  compl_anti h := ⟨Ortholattice.compl_anti h.1, Ortholattice.compl_anti h.2⟩
  inf_compl_eq_bot x :=
    Prod.ext (Ortholattice.inf_compl_eq_bot x.1) (Ortholattice.inf_compl_eq_bot x.2)
  sup_compl_eq_top x :=
    Prod.ext (Ortholattice.sup_compl_eq_top x.1) (Ortholattice.sup_compl_eq_top x.2)

/-- A homomorphism of ortholattices is a bounded lattice homomorphism commuting with `ᶜ`. -/
structure OrtholatticeHom (L M : Type*) [Ortholattice L] [Ortholattice M]
    extends BoundedLatticeHom L M where
  /-- Ortholattice homomorphisms commute with `ᶜ`. -/
  map_compl' : ∀ a : L, toFun aᶜ = (toFun a)ᶜ

namespace OrtholatticeHom

variable {L M N P : Type*} [Ortholattice L] [Ortholattice M] [Ortholattice N] [Ortholattice P]

/-- `FunLike` instance for `OrtholatticeHom`. -/
instance instFunLike : FunLike (OrtholatticeHom L M) L M where
  coe f := f.toBoundedLatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact BoundedLatticeHom.ext (congrFun h)
/-- `BoundedLatticeHomClass` instance for `OrtholatticeHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (OrtholatticeHom L M) L M where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'; map_top f := f.map_top'; map_bot f := f.map_bot'
/-- Pointwise extensionality for `OrtholatticeHom`. -/
@[ext] theorem ext {f g : OrtholatticeHom L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h
/-- Coercing `f.toBoundedLatticeHom` to `L → M` agrees with `f`. -/
@[simp] theorem coe_toBoundedLatticeHom (f : OrtholatticeHom L M) :
    (f.toBoundedLatticeHom : L → M) = f := rfl
/-- Evaluating `f.toBoundedLatticeHom` at `a` agrees with `f a`. -/
@[simp] theorem toBoundedLatticeHom_apply (f : OrtholatticeHom L M) (a : L) :
    f.toBoundedLatticeHom a = f a := rfl
/-- Every `OrtholatticeHom` preserves orthocomplementation. -/
@[simp, grind =] theorem map_compl (f : OrtholatticeHom L M) (a : L) : f aᶜ = (f a)ᶜ :=
  f.map_compl' a
/-- Every `OrtholatticeHom` is monotone. -/
theorem monotone (f : OrtholatticeHom L M) : Monotone f := OrderHomClass.mono f
/-- An injective `OrtholatticeHom` reflects and preserves the lattice order. -/
theorem map_le_map_iff_of_injective {f : OrtholatticeHom L M} (hf : Function.Injective f)
    {a b : L} : f a ≤ f b ↔ a ≤ b := by rw [← inf_eq_left, ← map_inf, hf.eq_iff, inf_eq_left]
/-- Construct an `OrtholatticeHom` from a map preserving binary meets and orthocomplementation;
preservation of `⊥`, `⊤`, and binary joins follows from De Morgan's laws. -/
def ofMapInfCompl (toFun : L → M) (map_inf' : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b)
    (map_compl' : ∀ a : L, toFun aᶜ = (toFun a)ᶜ) : OrtholatticeHom L M where
  toFun := toFun; map_inf' := map_inf'; map_compl' := map_compl'
  map_bot' := by
    calc toFun ⊥ = toFun ((⊥ : L) ⊓ (⊥ : L)ᶜ) :=
          congrArg toFun (Ortholattice.inf_compl_eq_bot ⊥).symm
      _ = ⊥ := by rw [map_inf', map_compl', Ortholattice.inf_compl_eq_bot]
  map_top' := by
    have hbot : toFun ⊥ = ⊥ := by
      calc toFun ⊥ = toFun ((⊥ : L) ⊓ (⊥ : L)ᶜ) :=
            congrArg toFun (Ortholattice.inf_compl_eq_bot ⊥).symm
        _ = ⊥ := by rw [map_inf', map_compl', Ortholattice.inf_compl_eq_bot]
    rw [← Ortholattice.compl_bot, map_compl', hbot, Ortholattice.compl_bot]
  map_sup' a b := by
    have hdm : a ⊔ b = (aᶜ ⊓ bᶜ)ᶜ := by
      rw [Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl]
    rw [hdm, map_compl', map_inf', map_compl', map_compl', Ortholattice.compl_inf,
      Ortholattice.compl_compl, Ortholattice.compl_compl]
/-- Coercing `OrtholatticeHom.ofMapInfCompl` yields `toFun`. -/
@[simp, grind =] theorem coe_ofMapInfCompl (toFun : L → M)
    (hinf : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b)
    (hcompl : ∀ a : L, toFun aᶜ = (toFun a)ᶜ) :
    (ofMapInfCompl toFun hinf hcompl : L → M) = toFun := rfl
/-- Evaluating `OrtholatticeHom.ofMapInfCompl` at `a` returns `toFun a`. -/
@[simp, grind =] theorem ofMapInfCompl_apply (toFun : L → M)
    (hinf : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b)
    (hcompl : ∀ a : L, toFun aᶜ = (toFun a)ᶜ) (a : L) :
    ofMapInfCompl toFun hinf hcompl a = toFun a := rfl
variable (L) in
/-- Identity `OrtholatticeHom` on `L`. -/
protected def id : OrtholatticeHom L L := ⟨BoundedLatticeHom.id L, fun _ ↦ rfl⟩
/-- Coercion of `OrtholatticeHom.id L` to `L → L`. -/
@[simp] theorem coe_id : (OrtholatticeHom.id L : L → L) = _root_.id := rfl
/-- Pointwise evaluation of `OrtholatticeHom.id L`. -/
@[simp, grind =] theorem id_apply (a : L) : OrtholatticeHom.id L a = a := rfl
/-- Composition of `OrtholatticeHom`s. -/
def comp (g : OrtholatticeHom M N) (f : OrtholatticeHom L M) : OrtholatticeHom L N :=
  ⟨g.toBoundedLatticeHom.comp f.toBoundedLatticeHom, fun a ↦ by simp⟩
/-- Coercion of `OrtholatticeHom.comp` is function composition. -/
@[simp] theorem coe_comp (g : OrtholatticeHom M N) (f : OrtholatticeHom L M) :
    (g.comp f : L → N) = g ∘ f := rfl
/-- Pointwise evaluation of `OrtholatticeHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : OrtholatticeHom M N) (f : OrtholatticeHom L M) (a : L) :
    g.comp f a = g (f a) := rfl
/-- Associativity of composition for `OrtholatticeHom`. -/
theorem comp_assoc (h : OrtholatticeHom N P) (g : OrtholatticeHom M N) (f : OrtholatticeHom L M) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- Right identity law for `OrtholatticeHom.comp`. -/
@[simp] theorem comp_id (f : OrtholatticeHom L M) : f.comp (OrtholatticeHom.id L) = f := rfl
/-- Left identity law for `OrtholatticeHom.comp`. -/
@[simp] theorem id_comp (f : OrtholatticeHom L M) : (OrtholatticeHom.id M).comp f = f := rfl

end OrtholatticeHom

/-- An isomorphism of ortholattices is an order isomorphism commuting with orthocomplementation. -/
structure OrtholatticeIso (L M : Type*) [Ortholattice L] [Ortholattice M] extends L ≃o M where
  /-- Ortholattice isomorphisms commute with `ᶜ`. -/
  map_compl' : ∀ a : L, toFun aᶜ = (toFun a)ᶜ

namespace OrtholatticeIso

variable {L M N : Type*} [Ortholattice L] [Ortholattice M] [Ortholattice N]

/-- `EquivLike` instance for `OrtholatticeIso`. -/
instance instEquivLike : EquivLike (OrtholatticeIso L M) L M where
  coe e := e.toRelIso; inv e := e.toRelIso.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact OrderIso.ext h
/-- `OrderIsoClass` instance for `OrtholatticeIso`. -/
instance instOrderIsoClass : OrderIsoClass (OrtholatticeIso L M) L M where
  map_le_map_iff e _ _ := e.map_rel_iff'
/-- Pointwise extensionality for `OrtholatticeIso`. -/
@[ext] theorem ext {e₁ e₂ : OrtholatticeIso L M} (h : ∀ a : L, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Coercing `e.toRelIso` to `L → M` agrees with `e`. -/
@[simp] theorem coe_toRelIso (e : OrtholatticeIso L M) : (e.toRelIso : L → M) = e := rfl
/-- Evaluating `e.toRelIso` at `a` agrees with `e a`. -/
@[simp] theorem toRelIso_apply (e : OrtholatticeIso L M) (a : L) : e.toRelIso a = e a := rfl
/-- Every `OrtholatticeIso` preserves orthocomplementation. -/
@[simp, grind =] theorem map_compl (e : OrtholatticeIso L M) (a : L) : e aᶜ = (e a)ᶜ :=
  e.map_compl' a
/-- View an `OrtholatticeIso` as an `OrtholatticeHom`. -/
def toOrtholatticeHom (e : OrtholatticeIso L M) : OrtholatticeHom L M := ⟨e.toRelIso, e.map_compl⟩
/-- Coercing `e.toOrtholatticeHom` to `L → M` agrees with `e`. -/
@[simp] theorem coe_toOrtholatticeHom (e : OrtholatticeIso L M) :
    (e.toOrtholatticeHom : L → M) = e := rfl
/-- Evaluating `e.toOrtholatticeHom` at `a` agrees with `e a`. -/
@[simp, grind =] theorem toOrtholatticeHom_apply (e : OrtholatticeIso L M) (a : L) :
    e.toOrtholatticeHom a = e a := rfl
variable (L) in
/-- Identity `OrtholatticeIso` on `L`. -/
protected def refl : OrtholatticeIso L L := ⟨OrderIso.refl L, fun _ ↦ rfl⟩
/-- Coercion of `OrtholatticeIso.refl L` to `L → L`. -/
@[simp] theorem coe_refl : (OrtholatticeIso.refl L : L → L) = _root_.id := rfl
/-- Pointwise evaluation of `OrtholatticeIso.refl L`. -/
@[simp, grind =] theorem refl_apply (a : L) : OrtholatticeIso.refl L a = a := rfl
/-- Inverse of an `OrtholatticeIso`. -/
def symm (e : OrtholatticeIso L M) : OrtholatticeIso M L :=
  ⟨e.toRelIso.symm, fun b ↦ e.toRelIso.injective <| by
    have hb : ∀ y : M, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
    change e (e.toRelIso.symm bᶜ) = e (e.toRelIso.symm b)ᶜ; rw [hb, e.map_compl, hb]⟩
/-- Left inverse cancellation `e.symm (e a) = a`. -/
@[simp, grind =] theorem symm_apply_apply (e : OrtholatticeIso L M) (a : L) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a
/-- Right inverse cancellation `e (e.symm b) = b`. -/
@[simp, grind =] theorem apply_symm_apply (e : OrtholatticeIso L M) (b : M) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b
/-- Involution of `OrtholatticeIso.symm`. -/
@[simp] theorem symm_symm (e : OrtholatticeIso L M) : e.symm.symm = e := rfl
/-- Transitivity composition of `OrtholatticeIso`s. -/
def trans (e₁ : OrtholatticeIso L M) (e₂ : OrtholatticeIso M N) : OrtholatticeIso L N :=
  ⟨e₁.toRelIso.trans e₂.toRelIso, fun a ↦ by
    change e₂ (e₁ aᶜ) = (e₂ (e₁ a))ᶜ; rw [e₁.map_compl, e₂.map_compl]⟩
/-- Coercion of `OrtholatticeIso.trans` is function composition. -/
@[simp] theorem coe_trans (e₁ : OrtholatticeIso L M) (e₂ : OrtholatticeIso M N) :
    (e₁.trans e₂ : L → N) = e₂ ∘ e₁ := rfl
/-- Pointwise evaluation of `OrtholatticeIso.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : OrtholatticeIso L M) (e₂ : OrtholatticeIso M N) (a : L) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl
/-- Promote a bijective `OrtholatticeHom` to an `OrtholatticeIso`. -/
noncomputable def ofBijective (f : OrtholatticeHom L M) (hf : Function.Bijective f) :
    OrtholatticeIso L M where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' := f.map_le_map_iff_of_injective hf.1; map_compl' := f.map_compl
/-- Coercing `OrtholatticeIso.ofBijective f hf` yields `f`. -/
@[simp, grind =] theorem coe_ofBijective (f : OrtholatticeHom L M) (hf : Function.Bijective f) :
    (ofBijective f hf : L → M) = f := rfl
/-- Pointwise evaluation of `OrtholatticeIso.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : OrtholatticeHom L M) (hf : Function.Bijective f)
    (a : L) : ofBijective f hf a = f a := rfl
/-- Underlying `OrtholatticeHom` of `OrtholatticeIso.ofBijective f hf` is `f`. -/
@[simp] theorem toOrtholatticeHom_ofBijective (f : OrtholatticeHom L M)
    (hf : Function.Bijective f) : (ofBijective f hf).toOrtholatticeHom = f := by ext a; rfl

end OrtholatticeIso

/-! ### Monadic ortholattices, morphisms, isomorphisms, and non-orthomodular witness -/

/-- A monadic ortholattice is an ortholattice equipped with a quantifier `quant : L → L`, i.e., a
closure operator whose closed elements are closed under orthocomplementation. -/
class MonadicOrtholattice (L : Type*) extends Ortholattice L where
  /-- The unary existential quantifier operation `∃ : L → L`. -/
  quant : L → L
  /-- Extensiveness of the quantifier: `a ≤ quant a`. -/
  le_quant : ∀ a : L, a ≤ quant a
  /-- Monotonicity of the quantifier: `a ≤ b → quant a ≤ quant b`. -/
  quant_mono : Monotone quant
  /-- Idempotence of the quantifier: `quant (quant a) = quant a`. -/
  quant_idem : ∀ a : L, quant (quant a) = quant a
  /-- Orthocomplement stability of closed elements: if `quant a = a`, then `quant aᶜ = aᶜ`. -/
  quant_compl_closed : ∀ {a : L}, quant a = a → quant aᶜ = aᶜ

export MonadicOrtholattice (quant le_quant quant_mono quant_idem quant_compl_closed)
attribute [simp, grind =] quant_idem

namespace MonadicOrtholattice

variable {L : Type*} [MonadicOrtholattice L]

variable (L) in
/-- The quantifier of a monadic ortholattice `L` bundled as a `ClosureOperator L`. -/
def closureOperator : ClosureOperator L where
  toFun := quant; monotone' := quant_mono; le_closure' := le_quant; idempotent' := quant_idem
/-- Coercing `MonadicOrtholattice.closureOperator L` yields `quant`. -/
@[simp, grind =] theorem coe_closureOperator : (closureOperator L : L → L) = quant := rfl
/-- Evaluating `MonadicOrtholattice.closureOperator L` at `a` yields `quant a`. -/
@[simp, grind =] theorem closureOperator_apply (a : L) : closureOperator L a = quant a := rfl
/-- An element is closed for `MonadicOrtholattice.closureOperator L` iff `quant a = a`. -/
@[simp, grind =] theorem isClosed_closureOperator_iff {a : L} :
    (closureOperator L).IsClosed a ↔ quant a = a := Iff.rfl
/-- Normalization of `quant` at the top element: `quant ⊤ = ⊤`. -/
@[simp, grind =] theorem quant_top : quant (⊤ : L) = ⊤ := top_unique (le_quant ⊤)
/-- Normalization of `quant` at the bottom element: `quant ⊥ = ⊥`. -/
@[simp, grind =] theorem quant_bot : quant (⊥ : L) = ⊥ := by
  simpa only [Ortholattice.compl_top] using quant_compl_closed (quant_top (L := L))
/-- Orthocomplements of quantified elements are closed: `quant (quant a)ᶜ = (quant a)ᶜ`. -/
@[simp, grind =] theorem quant_compl_quant (a : L) : quant (quant a)ᶜ = (quant a)ᶜ :=
  quant_compl_closed (quant_idem a)
/-- For an idempotent unary operation `q : M → M`, orthocomplement stability on fixed points
(`q a = a → q aᶜ = aᶜ`) is equivalent to the equational identity `∀ a, q (q a)ᶜ = (q a)ᶜ`. -/
theorem quant_compl_closed_iff_forall_quant_compl_quant {M : Type*} [Compl M] (q : M → M)
    (hq_idem : ∀ a : M, q (q a) = q a) :
    (∀ {a : M}, q a = a → q aᶜ = aᶜ) ↔ ∀ a : M, q (q a)ᶜ = (q a)ᶜ :=
  ⟨fun h a ↦ h (hq_idem a), fun h _ ha ↦ ha ▸ h _⟩
/-- `quant a = ⊥` holds if and only if `a = ⊥`. -/
@[simp, grind =] theorem quant_eq_bot_iff {a : L} : quant a = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp (h ▸ le_quant a), fun h ↦ by subst h; exact quant_bot⟩
/-- The fixed-point locus `{a : L | quant a = a}` contains `⊥`. -/
theorem quant_closed_bot : (⊥ : L) ∈ {a : L | quant a = a} := quant_bot
/-- The fixed-point locus `{a : L | quant a = a}` contains `⊤`. -/
theorem quant_closed_top : (⊤ : L) ∈ {a : L | quant a = a} := quant_top
/-- The fixed-point locus `{a : L | quant a = a}` is closed under orthocomplementation. -/
theorem quant_closed_compl {a : L} (ha : a ∈ {x : L | quant x = x}) :
    aᶜ ∈ {x : L | quant x = x} := quant_compl_closed ha
/-- Closed elements of `quant` are closed under binary meets. -/
theorem quant_closed_inf {a b : L} (ha : quant a = a) (hb : quant b = b) :
    quant (a ⊓ b) = a ⊓ b :=
  le_antisymm
    (le_inf ((quant_mono inf_le_left).trans_eq ha) ((quant_mono inf_le_right).trans_eq hb))
    (le_quant (a ⊓ b))
/-- Closed elements of `quant` are closed under binary joins. -/
theorem quant_closed_sup {a b : L} (ha : quant a = a) (hb : quant b = b) :
    quant (a ⊔ b) = a ⊔ b := by
  have hc : quant (aᶜ ⊓ bᶜ)ᶜ = (aᶜ ⊓ bᶜ)ᶜ :=
    quant_compl_closed (quant_closed_inf (quant_compl_closed ha) (quant_compl_closed hb))
  simpa only [Ortholattice.compl_inf, Ortholattice.compl_compl] using hc
/-- Finite additivity of the quantifier on any monadic ortholattice:
`quant (a ⊔ b) = quant a ⊔ quant b`. -/
@[simp, grind =] theorem quant_sup (a b : L) : quant (a ⊔ b) = quant a ⊔ quant b := by
  refine le_antisymm ?_ (sup_le (quant_mono le_sup_left) (quant_mono le_sup_right))
  have hclosed : quant (quant a ⊔ quant b) = quant a ⊔ quant b :=
    quant_closed_sup (quant_idem a) (quant_idem b)
  have hle : a ⊔ b ≤ quant a ⊔ quant b :=
    sup_le ((le_quant a).trans le_sup_left) ((le_quant b).trans le_sup_right)
  exact (quant_mono hle).trans_eq hclosed

end MonadicOrtholattice

export MonadicOrtholattice (quant_top quant_bot quant_compl_quant quant_eq_bot_iff quant_sup)

namespace MonadicBooleanAlgebra

/-- Every Halmos monadic Boolean algebra is a monadic ortholattice with `quant := existsOp`. -/
instance (priority := 100) toMonadicOrtholattice {B : Type*} [MonadicBooleanAlgebra B] :
    MonadicOrtholattice B where
  __ := BooleanAlgebra.toOrtholattice
  quant := existsOp; le_quant := le_existsOp
  quant_mono := existsOp_mono; quant_idem := existsOp_idem
  quant_compl_closed {a} ha := by
    calc existsOp aᶜ = existsOp (existsOp a)ᶜ := by rw [ha]
      _ = (existsOp a)ᶜ := existsOp_compl a
      _ = aᶜ := by rw [ha]

/-- On a `MonadicBooleanAlgebra`, `quant` agrees definitionally with `existsOp`. -/
@[simp, grind =] theorem quant_eq_existsOp {B : Type*} [MonadicBooleanAlgebra B] (a : B) :
    quant a = existsOp a := rfl

end MonadicBooleanAlgebra

/-- Simple `{⊥, ⊤}`-valued quantifier on the six-element benzene ortholattice `BenzeneO6`. -/
def benzeneQuant (x : BenzeneO6) : BenzeneO6 := if x = .bot then .bot else .top

private theorem le_benzeneQuant (x : BenzeneO6) : x ≤ benzeneQuant x := by cases x <;> rfl
private theorem benzeneQuant_mono {x y : BenzeneO6} (h : x ≤ y) :
    benzeneQuant x ≤ benzeneQuant y := by
  rw [BenzeneO6.le_iff_leBool_eq_true] at h ⊢; revert h; cases x <;> cases y <;> decide
private theorem benzeneQuant_idem (x : BenzeneO6) :
    benzeneQuant (benzeneQuant x) = benzeneQuant x := by cases x <;> rfl
private theorem benzeneQuant_compl_closed {x : BenzeneO6} (hx : benzeneQuant x = x) :
    benzeneQuant xᶜ = xᶜ := by revert hx; cases x <;> decide

/-- Concrete twelve-element product carrier `BenzeneO6 × Bool` equipped with `(benzeneQuant, id)`,
providing a genuine non-orthomodular monadic ortholattice witness. -/
def BenzeneBoolMOL : Type := BenzeneO6 × Bool

namespace BenzeneBoolMOL

/-- Construct a pair in `BenzeneBoolMOL`. -/
def mk (x : BenzeneO6) (b : Bool) : BenzeneBoolMOL := (x, b)
/-- First projection of `BenzeneBoolMOL`. -/
def fst (u : BenzeneBoolMOL) : BenzeneO6 := u.1
/-- Second projection of `BenzeneBoolMOL`. -/
def snd (u : BenzeneBoolMOL) : Bool := u.2
/-- `BenzeneBoolMOL` is nontrivial. -/
instance instNontrivial : Nontrivial BenzeneBoolMOL :=
  inferInstanceAs (Nontrivial (BenzeneO6 × Bool))
/-- Product ortholattice instance on `BenzeneBoolMOL`. -/
noncomputable instance instOrtholattice : Ortholattice BenzeneBoolMOL :=
  inferInstanceAs (Ortholattice (BenzeneO6 × Bool))

/-- Monadic ortholattice structure on `BenzeneBoolMOL` applying `benzeneQuant` on `BenzeneO6` and
the identity quantifier on `Bool`. -/
noncomputable instance instMonadicOrtholattice : MonadicOrtholattice BenzeneBoolMOL where
  quant u := (benzeneQuant u.1, u.2)
  le_quant u := by exact ⟨le_benzeneQuant u.1, le_rfl⟩
  quant_mono _ _ huv := by exact ⟨benzeneQuant_mono huv.1, huv.2⟩
  quant_idem u := by exact Prod.ext (benzeneQuant_idem u.1) rfl
  quant_compl_closed hu := by exact Prod.ext (benzeneQuant_compl_closed (congrArg Prod.fst hu)) rfl

/-- Explicit coordinate formula for `quant` on `BenzeneBoolMOL`. -/
@[simp, grind =] theorem quant_mk (x : BenzeneO6) (b : Bool) :
    quant (mk x b) = mk (benzeneQuant x) b := rfl
/-- `BenzeneBoolMOL` fails Husimi's orthomodular law. -/
theorem not_orthomodular : ¬ ∀ ⦃u v : BenzeneBoolMOL⦄, u ≤ v → v = u ⊔ (v ⊓ uᶜ) := by
  intro hom; apply Ortholattice.not_orthomodular_benzeneO6; intro x y hxy
  exact congrArg Prod.fst (hom (u := mk x false) (v := mk y false) ⟨hxy, le_rfl⟩)
/-- The quantifier on `BenzeneBoolMOL` is not the identity map. -/
theorem exists_quant_ne_self : ∃ u : BenzeneBoolMOL, quant u ≠ u := by
  refine ⟨mk .a false, fun h ↦ ?_⟩
  have h1 : BenzeneO6.top = BenzeneO6.a := congrArg BenzeneBoolMOL.fst h; nomatch h1
/-- The quantifier on `BenzeneBoolMOL` is not two-valued (`∃ u, quant u ≠ ⊥ ∧ quant u ≠ ⊤`). -/
theorem exists_quant_ne_bot_and_ne_top :
    ∃ u : BenzeneBoolMOL, quant u ≠ ⊥ ∧ quant u ≠ ⊤ := by
  refine ⟨mk .a false, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h1 : BenzeneO6.top = BenzeneO6.bot := congrArg BenzeneBoolMOL.fst h; nomatch h1
  · have h2 : false = true := congrArg BenzeneBoolMOL.snd h; nomatch h2

end BenzeneBoolMOL

/-- A homomorphism of monadic ortholattices is an ortholattice homomorphism commuting with `quant`.
-/
structure MonadicOrtholatticeHom (L M : Type*) [MonadicOrtholattice L] [MonadicOrtholattice M]
    extends OrtholatticeHom L M where
  /-- Monadic ortholattice homomorphisms commute with `quant`. -/
  map_quant' : ∀ a : L, toFun (quant a) = quant (toFun a)

namespace MonadicOrtholatticeHom

variable {L M N P : Type*} [MonadicOrtholattice L] [MonadicOrtholattice M]
  [MonadicOrtholattice N] [MonadicOrtholattice P]

/-- `FunLike` instance for `MonadicOrtholatticeHom`. -/
instance instFunLike : FunLike (MonadicOrtholatticeHom L M) L M where
  coe f := f.toOrtholatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact OrtholatticeHom.ext (congrFun h)
/-- `BoundedLatticeHomClass` instance for `MonadicOrtholatticeHom`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (MonadicOrtholatticeHom L M) L M where
  map_sup f := map_sup f.toOrtholatticeHom; map_inf f := map_inf f.toOrtholatticeHom
  map_top f := map_top f.toOrtholatticeHom; map_bot f := map_bot f.toOrtholatticeHom
/-- Pointwise extensionality for `MonadicOrtholatticeHom`. -/
@[ext] theorem ext {f g : MonadicOrtholatticeHom L M} (h : ∀ a : L, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- Coercing `f.toOrtholatticeHom` to `L → M` agrees with `f`. -/
@[simp] theorem coe_toOrtholatticeHom (f : MonadicOrtholatticeHom L M) :
    (f.toOrtholatticeHom : L → M) = f := rfl
/-- Evaluating `f.toOrtholatticeHom` at `a` agrees with `f a`. -/
@[simp] theorem toOrtholatticeHom_apply (f : MonadicOrtholatticeHom L M) (a : L) :
    f.toOrtholatticeHom a = f a := rfl
/-- Every `MonadicOrtholatticeHom` commutes with `quant`. -/
@[simp, grind =] theorem map_quant (f : MonadicOrtholatticeHom L M) (a : L) :
    f (quant a) = quant (f a) := f.map_quant' a
/-- Every `MonadicOrtholatticeHom` commutes with orthocomplementation. -/
@[simp, grind =] theorem map_compl (f : MonadicOrtholatticeHom L M) (a : L) :
    f aᶜ = (f a)ᶜ := f.toOrtholatticeHom.map_compl a
/-- Every `MonadicOrtholatticeHom` is monotone. -/
theorem monotone (f : MonadicOrtholatticeHom L M) : Monotone f := OrderHomClass.mono f
/-- An injective `MonadicOrtholatticeHom` reflects and preserves the lattice order. -/
theorem map_le_map_iff_of_injective {f : MonadicOrtholatticeHom L M} (hf : Function.Injective f)
    {a b : L} : f a ≤ f b ↔ a ≤ b := f.toOrtholatticeHom.map_le_map_iff_of_injective hf
variable (L) in
/-- Identity `MonadicOrtholatticeHom` on `L`. -/
protected def id : MonadicOrtholatticeHom L L := ⟨OrtholatticeHom.id L, fun _ ↦ rfl⟩
/-- Coercion of `MonadicOrtholatticeHom.id L` to `L → L`. -/
@[simp] theorem coe_id : (MonadicOrtholatticeHom.id L : L → L) = _root_.id := rfl
/-- Pointwise evaluation of `MonadicOrtholatticeHom.id L`. -/
@[simp, grind =] theorem id_apply (a : L) : MonadicOrtholatticeHom.id L a = a := rfl
/-- Composition of `MonadicOrtholatticeHom`s. -/
def comp (g : MonadicOrtholatticeHom M N) (f : MonadicOrtholatticeHom L M) :
    MonadicOrtholatticeHom L N := ⟨g.toOrtholatticeHom.comp f.toOrtholatticeHom, fun a ↦ by simp⟩
/-- Coercion of `MonadicOrtholatticeHom.comp` is function composition. -/
@[simp] theorem coe_comp (g : MonadicOrtholatticeHom M N) (f : MonadicOrtholatticeHom L M) :
    (g.comp f : L → N) = g ∘ f := rfl
/-- Pointwise evaluation of `MonadicOrtholatticeHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : MonadicOrtholatticeHom M N)
    (f : MonadicOrtholatticeHom L M) (a : L) : g.comp f a = g (f a) := rfl
/-- Associativity of `MonadicOrtholatticeHom.comp`. -/
theorem comp_assoc (h : MonadicOrtholatticeHom N P) (g : MonadicOrtholatticeHom M N)
    (f : MonadicOrtholatticeHom L M) : (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- Right identity law for `MonadicOrtholatticeHom.comp`. -/
@[simp] theorem comp_id (f : MonadicOrtholatticeHom L M) :
    f.comp (MonadicOrtholatticeHom.id L) = f := rfl
/-- Left identity law for `MonadicOrtholatticeHom.comp`. -/
@[simp] theorem id_comp (f : MonadicOrtholatticeHom L M) :
    (MonadicOrtholatticeHom.id M).comp f = f := rfl

end MonadicOrtholatticeHom

/-- A monadic ortholattice isomorphism is an ortholattice isomorphism commuting with `quant`. -/
structure MonadicOrtholatticeIso (L M : Type*) [MonadicOrtholattice L] [MonadicOrtholattice M]
    extends OrtholatticeIso L M where
  /-- Monadic ortholattice isomorphisms commute with `quant`. -/
  map_quant' : ∀ a : L, toFun (quant a) = quant (toFun a)

namespace MonadicOrtholatticeIso

variable {L M N : Type*} [MonadicOrtholattice L] [MonadicOrtholattice M] [MonadicOrtholattice N]

/-- `EquivLike` instance for `MonadicOrtholatticeIso`. -/
instance instEquivLike : EquivLike (MonadicOrtholatticeIso L M) L M where
  coe e := e.toOrtholatticeIso; inv e := e.toOrtholatticeIso.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact OrtholatticeIso.ext (congrFun h)
/-- `OrderIsoClass` instance for `MonadicOrtholatticeIso`. -/
instance instOrderIsoClass : OrderIsoClass (MonadicOrtholatticeIso L M) L M where
  map_le_map_iff e _ _ := e.map_rel_iff'
/-- Pointwise extensionality for `MonadicOrtholatticeIso`. -/
@[ext] theorem ext {e₁ e₂ : MonadicOrtholatticeIso L M} (h : ∀ a : L, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Coercing `e.toOrtholatticeIso` to `L → M` agrees with `e`. -/
@[simp] theorem coe_toOrtholatticeIso (e : MonadicOrtholatticeIso L M) :
    (e.toOrtholatticeIso : L → M) = e := rfl
/-- Evaluating `e.toOrtholatticeIso` at `a` agrees with `e a`. -/
@[simp] theorem toOrtholatticeIso_apply (e : MonadicOrtholatticeIso L M) (a : L) :
    e.toOrtholatticeIso a = e a := rfl
/-- Every `MonadicOrtholatticeIso` commutes with `quant`. -/
@[simp, grind =] theorem map_quant (e : MonadicOrtholatticeIso L M) (a : L) :
    e (quant a) = quant (e a) := e.map_quant' a
/-- Every `MonadicOrtholatticeIso` commutes with orthocomplementation. -/
@[simp, grind =] theorem map_compl (e : MonadicOrtholatticeIso L M) (a : L) :
    e aᶜ = (e a)ᶜ := e.toOrtholatticeIso.map_compl a
/-- View a `MonadicOrtholatticeIso` as a `MonadicOrtholatticeHom`. -/
def toMonadicOrtholatticeHom (e : MonadicOrtholatticeIso L M) : MonadicOrtholatticeHom L M :=
  ⟨e.toOrtholatticeIso.toOrtholatticeHom, e.map_quant⟩
/-- Coercing `e.toMonadicOrtholatticeHom` to `L → M` agrees with `e`. -/
@[simp] theorem coe_toMonadicOrtholatticeHom (e : MonadicOrtholatticeIso L M) :
    (e.toMonadicOrtholatticeHom : L → M) = e := rfl
/-- Evaluating `e.toMonadicOrtholatticeHom` at `a` agrees with `e a`. -/
@[simp, grind =] theorem toMonadicOrtholatticeHom_apply (e : MonadicOrtholatticeIso L M) (a : L) :
    e.toMonadicOrtholatticeHom a = e a := rfl
variable (L) in
/-- Identity `MonadicOrtholatticeIso` on `L`. -/
protected def refl : MonadicOrtholatticeIso L L := ⟨OrtholatticeIso.refl L, fun _ ↦ rfl⟩
/-- Coercion of `MonadicOrtholatticeIso.refl L` to `L → L`. -/
@[simp] theorem coe_refl : (MonadicOrtholatticeIso.refl L : L → L) = _root_.id := rfl
/-- Pointwise evaluation of `MonadicOrtholatticeIso.refl L`. -/
@[simp, grind =] theorem refl_apply (a : L) : MonadicOrtholatticeIso.refl L a = a := rfl
/-- Inverse of a `MonadicOrtholatticeIso`. -/
def symm (e : MonadicOrtholatticeIso L M) : MonadicOrtholatticeIso M L :=
  ⟨e.toOrtholatticeIso.symm, fun b ↦ e.toRelIso.injective <| by
    have hb : ∀ y : M, e (e.toOrtholatticeIso.symm y) = y := e.toOrtholatticeIso.apply_symm_apply
    change e (e.toOrtholatticeIso.symm (quant b)) = e (quant (e.toOrtholatticeIso.symm b))
    rw [hb, e.map_quant, hb]⟩
/-- Left inverse cancellation `e.symm (e a) = a`. -/
@[simp, grind =] theorem symm_apply_apply (e : MonadicOrtholatticeIso L M) (a : L) :
    e.symm (e a) = a := e.toOrtholatticeIso.symm_apply_apply a
/-- Right inverse cancellation `e (e.symm b) = b`. -/
@[simp, grind =] theorem apply_symm_apply (e : MonadicOrtholatticeIso L M) (b : M) :
    e (e.symm b) = b := e.toOrtholatticeIso.apply_symm_apply b
/-- Involution of `MonadicOrtholatticeIso.symm`. -/
@[simp] theorem symm_symm (e : MonadicOrtholatticeIso L M) : e.symm.symm = e := rfl
/-- Transitivity composition of `MonadicOrtholatticeIso`s. -/
def trans (e₁ : MonadicOrtholatticeIso L M) (e₂ : MonadicOrtholatticeIso M N) :
    MonadicOrtholatticeIso L N :=
  ⟨e₁.toOrtholatticeIso.trans e₂.toOrtholatticeIso, fun a ↦ by
    change e₂ (e₁ (quant a)) = quant (e₂ (e₁ a)); rw [e₁.map_quant, e₂.map_quant]⟩
/-- Coercion of `MonadicOrtholatticeIso.trans` is function composition. -/
@[simp] theorem coe_trans (e₁ : MonadicOrtholatticeIso L M) (e₂ : MonadicOrtholatticeIso M N) :
    (e₁.trans e₂ : L → N) = e₂ ∘ e₁ := rfl
/-- Pointwise evaluation of `MonadicOrtholatticeIso.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : MonadicOrtholatticeIso L M)
    (e₂ : MonadicOrtholatticeIso M N) (a : L) : e₁.trans e₂ a = e₂ (e₁ a) := rfl
/-- Promote a bijective `MonadicOrtholatticeHom` to a `MonadicOrtholatticeIso`. -/
noncomputable def ofBijective (f : MonadicOrtholatticeHom L M) (hf : Function.Bijective f) :
    MonadicOrtholatticeIso L M :=
  ⟨OrtholatticeIso.ofBijective f.toOrtholatticeHom hf, f.map_quant⟩
/-- Coercing `MonadicOrtholatticeIso.ofBijective f hf` yields `f`. -/
@[simp, grind =] theorem coe_ofBijective (f : MonadicOrtholatticeHom L M)
    (hf : Function.Bijective f) : (ofBijective f hf : L → M) = f := rfl
/-- Pointwise evaluation of `MonadicOrtholatticeIso.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : MonadicOrtholatticeHom L M)
    (hf : Function.Bijective f) (a : L) : ofBijective f hf a = f a := rfl
/-- Underlying `MonadicOrtholatticeHom` of `MonadicOrtholatticeIso.ofBijective f hf` is `f`. -/
@[simp] theorem toMonadicOrtholatticeHom_ofBijective (f : MonadicOrtholatticeHom L M)
    (hf : Function.Bijective f) : (ofBijective f hf).toMonadicOrtholatticeHom = f := by ext a; rfl

end MonadicOrtholatticeIso

/-! ### Orthoframes, MacLaren's orthoframe, proper filters, and Goldblatt's orthoframe -/

/-- An orthoframe `(X, ⊥)` is a type equipped with an irreflexive, symmetric relation `orth`. -/
class Orthoframe (X : Type*) where
  /-- The binary orthogonality relation on `X`. -/
  orth : X → X → Prop
  /-- Irreflexivity of `orth`: `¬ orth x x`. -/
  orth_irrefl : ∀ x : X, ¬ orth x x
  /-- Symmetry of `orth`: `orth x y → orth y x`. -/
  orth_symm : ∀ {x y : X}, orth x y → orth y x

export Orthoframe (orth orth_irrefl orth_symm)

/-- Symmetry equivalence `orth x y ↔ orth y x` in an orthoframe. -/
theorem orth_comm {X : Type*} [Orthoframe X] {x y : X} : orth x y ↔ orth y x :=
  ⟨orth_symm, orth_symm⟩
/-- No element of an orthoframe is orthogonal to itself. -/
@[simp] theorem not_orth_self {X : Type*} [Orthoframe X] (x : X) : ¬ orth x x := orth_irrefl x
/-- Orthogonal elements of an orthoframe are distinct. -/
theorem ne_of_orth {X : Type*} [Orthoframe X] {x y : X} (h : orth x y) : x ≠ y :=
  fun hxy ↦ orth_irrefl x (hxy ▸ h)

/-- MacLaren's orthoframe carrier $L^* = \{a \in L \mid a \neq \bot\}$ of nonzero elements. -/
def MacLarenFrame (L : Type*) [Ortholattice L] : Type _ := {a : L // a ≠ ⊥}

namespace MacLarenFrame

variable {L : Type*} [Ortholattice L]

/-- Underlying nonzero element in `L` of a point of `MacLarenFrame L`. -/
@[coe] def val (a : MacLarenFrame L) : L := a.1
/-- `CoeOut` instance from `MacLarenFrame L` to `L`. -/
instance instCoeOut : CoeOut (MacLarenFrame L) L := ⟨val⟩
/-- Every element of `MacLarenFrame L` is nonzero (`≠ ⊥`) in `L`. -/
@[simp] theorem coe_ne_bot (a : MacLarenFrame L) : (a : L) ≠ ⊥ := a.2
/-- Constructor for `MacLarenFrame L`. -/
def mk (a : L) (ha : a ≠ ⊥) : MacLarenFrame L := ⟨a, ha⟩
/-- Coercing `MacLarenFrame.mk a ha` returns `a`. -/
@[simp, grind =] theorem coe_mk (a : L) (ha : a ≠ ⊥) : ((mk a ha : MacLarenFrame L) : L) = a := rfl
/-- Reconstructing `a : MacLarenFrame L` from its coercion yields `a`. -/
@[simp] theorem mk_coe (a : MacLarenFrame L) : mk (a : L) a.coe_ne_bot = a := rfl
/-- Extensionality for `MacLarenFrame L`. -/
@[ext] theorem ext {a b : MacLarenFrame L} (h : (a : L) = (b : L)) : a = b := Subtype.ext h
/-- Coercion from `MacLarenFrame L` to `L` is injective. -/
@[simp, grind =] theorem coe_inj {a b : MacLarenFrame L} : (a : L) = (b : L) ↔ a = b :=
  Subtype.coe_inj
/-- On a nontrivial ortholattice `L`, `MacLarenFrame L` is nonempty (witnessed by `⊤`). -/
instance instNonempty [Nontrivial L] : Nonempty (MacLarenFrame L) := ⟨mk ⊤ top_ne_bot⟩
/-- MacLaren's orthoframe structure on $L^*$, with $a \perp b \iff a \le b'$. -/
instance instOrthoframe : Orthoframe (MacLarenFrame L) where
  orth a b := (a : L) ≤ (b : L)ᶜ
  orth_irrefl a ha := a.coe_ne_bot <|
    ((inf_eq_left.mpr ha).symm.trans (Ortholattice.inf_compl_eq_bot (a : L)))
  orth_symm {_ _} hab := Ortholattice.le_compl_iff_le_compl.mp hab
/-- Definitional formula for orthogonality in `MacLarenFrame L`. -/
theorem orth_def (a b : MacLarenFrame L) : orth a b = ((a : L) ≤ (b : L)ᶜ) := rfl
/-- Characterization of orthogonality `orth a b` in `MacLarenFrame L` as `(a : L) ≤ (b : L)ᶜ`. -/
@[simp, grind =] theorem orth_iff {a b : MacLarenFrame L} :
    orth a b ↔ (a : L) ≤ (b : L)ᶜ := Iff.rfl

end MacLarenFrame

/-- Constructive order filter on an ortholattice `L` generated by a subset `S : Set L`. -/
def pfilterGen {L : Type*} [Ortholattice L] (S : Set L) : Order.PFilter L :=
  (Order.IsPFilter.of_def (F := {b : L | ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.inf id ≤ b})
    ⟨⊤, ∅, by simp, le_top⟩
    (fun b₁ ⟨F₁, hF₁, hb₁⟩ b₂ ⟨F₂, hF₂, hb₂⟩ ↦ by
      classical
      refine ⟨b₁ ⊓ b₂, ⟨F₁ ∪ F₂, ?_, ?_⟩, inf_le_left, inf_le_right⟩
      · rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂
      · rw [Finset.inf_union]; exact inf_le_inf hb₁ hb₂)
    (fun hbc ⟨F, hF, hb⟩ ↦ ⟨F, hF, hb.trans hbc⟩)).toPFilter

/-- Underlying carrier set of `pfilterGen S`. -/
theorem pfilterGen_def {L : Type*} [Ortholattice L] (S : Set L) :
    (pfilterGen S : Set L) = {b : L | ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.inf id ≤ b} := rfl
/-- Membership in `pfilterGen S` is witnessed by a finite subset `F ⊆ S` with `F.inf id ≤ b`. -/
@[simp, grind =] theorem mem_pfilterGen_iff {L : Type*} [Ortholattice L] {S : Set L} {b : L} :
    b ∈ pfilterGen S ↔ ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.inf id ≤ b := Iff.rfl
/-- Every generating subset `S` is contained in `pfilterGen S`. -/
theorem subset_pfilterGen {L : Type*} [Ortholattice L] (S : Set L) :
    S ⊆ (pfilterGen S : Set L) := fun a ha ↦
  ⟨{a}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using ha, by simp⟩
/-- Any element `a ∈ S` belongs to `pfilterGen S`. -/
theorem mem_pfilterGen_of_mem {L : Type*} [Ortholattice L] {S : Set L} {a : L} (ha : a ∈ S) :
    a ∈ pfilterGen S := subset_pfilterGen S ha
/-- Every filter `G : Order.PFilter L` is closed under finite meets `F.inf id` of subsets of `G`. -/
theorem finset_inf_mem_pfilter {L : Type*} [Ortholattice L] {F : Finset L} {G : Order.PFilter L}
    (hF : (F : Set L) ⊆ (G : Set L)) : F.inf id ∈ G := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hF
    rw [Finset.inf_insert]; exact G.inf_mem hF.1 (ih hF.2)
/-- Galois property of `pfilterGen`: `pfilterGen S ≤ G` if and only if `S ⊆ G`. -/
@[simp] theorem pfilterGen_le_iff {L : Type*} [Ortholattice L] {S : Set L} {G : Order.PFilter L} :
    pfilterGen S ≤ G ↔ S ⊆ (G : Set L) :=
  ⟨fun h ↦ (subset_pfilterGen S).trans h,
    fun hS _ ⟨_, hFS, hb⟩ ↦ G.mem_of_le hb (finset_inf_mem_pfilter (hFS.trans hS))⟩
/-- Monotonicity of `pfilterGen` with respect to subset inclusion. -/
theorem pfilterGen_mono {L : Type*} [Ortholattice L] {S T : Set L} (h : S ⊆ T) :
    pfilterGen S ≤ pfilterGen T := pfilterGen_le_iff.mpr (h.trans (subset_pfilterGen T))
/-- `pfilterGen S` is proper iff every finite subset `F ⊆ S` has `F.inf id ≠ ⊥`. -/
theorem isProper_pfilterGen_iff {L : Type*} [Ortholattice L] {S : Set L} :
    (pfilterGen S).IsProper ↔ ∀ F : Finset L, (F : Set L) ⊆ S → F.inf id ≠ ⊥ := by
  rw [Order.PFilter.isProper_iff_bot_notMem, mem_pfilterGen_iff]
  simp only [le_bot_iff]; push Not; rfl

/-- When `S : Set L` is nonempty and downward-directed, `pfilterGen S` coincides with its upset. -/
theorem mem_pfilterGen_iff_of_directed {L : Type*} [Ortholattice L] {S : Set L}
    (hne : S.Nonempty) (hdir : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, c ≤ a ⊓ b) {b : L} :
    b ∈ pfilterGen S ↔ ∃ a ∈ S, a ≤ b := by
  refine ⟨fun ⟨F, hFS, hb⟩ ↦ ?_,
    fun ⟨a, haS, hab⟩ ↦ (pfilterGen S).mem_of_le hab (mem_pfilterGen_of_mem haS)⟩
  classical
  have hsub : ∀ G : Finset L, (G : Set L) ⊆ S → ∃ a ∈ S, a ≤ G.inf id := fun G ↦ by
    induction G using Finset.induction_on with
    | empty => intro _; obtain ⟨a₀, ha₀⟩ := hne; exact ⟨a₀, ha₀, le_top⟩
    | insert a s _ ih =>
      intro hGS; rw [Finset.coe_insert, Set.insert_subset_iff] at hGS
      obtain ⟨c, hcS, hcs⟩ := ih hGS.2; obtain ⟨d, hdS, hdac⟩ := hdir a hGS.1 c hcS
      refine ⟨d, hdS, hdac.trans ?_⟩; rw [Finset.inf_insert]; exact inf_le_inf_left a hcs
  obtain ⟨a, haS, haF⟩ := hsub F hFS; exact ⟨a, haS, haF.trans hb⟩

/-- The poset $\mathcal{F}(L)$ of proper, nonempty filters of an ortholattice `L`, ordered by set
inclusion. -/
def ProperFilter (L : Type*) [Ortholattice L] : Type _ := {F : Order.PFilter L // F.IsProper}
/-- Goldblatt's orthoframe $\mathcal{F}(L)$ of proper filters of an ortholattice `L`. -/
abbrev GoldblattFrame (L : Type*) [Ortholattice L] : Type _ := ProperFilter L

namespace ProperFilter

variable {L M : Type*} [Ortholattice L] [Ortholattice M]

/-- `SetLike` instance viewing a proper filter `x : ProperFilter L` as a subset of `L`. -/
instance instSetLike : SetLike (ProperFilter L) L where
  coe x := (x.1 : Set L); coe_injective _ _ h := Subtype.ext (SetLike.ext' h)
/-- Inclusion partial order on `ProperFilter L`. -/
instance instPartialOrder : PartialOrder (ProperFilter L) :=
  PartialOrder.ofSetLike (ProperFilter L)
/-- Underlying `Order.PFilter L` of a `ProperFilter L`. -/
@[coe] def toPFilter (x : ProperFilter L) : Order.PFilter L := x.1
/-- `CoeOut` instance from `ProperFilter L` to `Order.PFilter L`. -/
instance instCoeOutPFilter : CoeOut (ProperFilter L) (Order.PFilter L) := ⟨toPFilter⟩
/-- Membership in `(x : Order.PFilter L)` agrees with membership in `x`. -/
@[simp] theorem mem_toPFilter {x : ProperFilter L} {a : L} :
    a ∈ (x : Order.PFilter L) ↔ a ∈ x := Iff.rfl
/-- Carrier set of `(x : Order.PFilter L)` agrees with `(x : Set L)`. -/
@[simp] theorem coe_toPFilter (x : ProperFilter L) :
    ((x : Order.PFilter L) : Set L) = (x : Set L) := rfl
/-- The underlying `Order.PFilter L` of `x : ProperFilter L` is proper. -/
@[simp] theorem isProper_toPFilter (x : ProperFilter L) : (x : Order.PFilter L).IsProper := x.2
/-- Construct a `ProperFilter L` from `F : Order.PFilter L` and `hF : F.IsProper`. -/
def mk (F : Order.PFilter L) (hF : F.IsProper) : ProperFilter L := ⟨F, hF⟩
/-- Membership in `ProperFilter.mk F hF`. -/
@[simp, grind =] theorem mem_mk (F : Order.PFilter L) (hF : F.IsProper) (a : L) :
    a ∈ mk F hF ↔ a ∈ F := Iff.rfl
/-- Underlying set of `ProperFilter.mk F hF`. -/
@[simp] theorem coe_mk (F : Order.PFilter L) (hF : F.IsProper) :
    ((mk F hF : ProperFilter L) : Set L) = (F : Set L) := rfl
/-- Underlying `Order.PFilter L` of `ProperFilter.mk F hF`. -/
@[simp] theorem toPFilter_mk (F : Order.PFilter L) (hF : F.IsProper) :
    ((mk F hF : ProperFilter L) : Order.PFilter L) = F := rfl

/-- Construct a `ProperFilter L` directly from a subset `S : Set L` containing `⊤`, omitting `⊥`,
closed under binary meets, and upward closed. -/
def ofSet (S : Set L) (htop : (⊤ : L) ∈ S) (hbot : (⊥ : L) ∉ S)
    (hinf : ∀ {a b : L}, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hup : ∀ {a b : L}, a ≤ b → a ∈ S → b ∈ S) : ProperFilter L :=
  mk ((Order.IsPFilter.of_def ⟨⊤, htop⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, hinf ha hb, inf_le_left, inf_le_right⟩)
    (fun hab ha ↦ hup hab ha)).toPFilter) (Order.PFilter.isProper_iff_bot_notMem.mpr hbot)
/-- Membership in `ProperFilter.ofSet`. -/
@[simp, grind =] theorem mem_ofSet (S : Set L) (htop : (⊤ : L) ∈ S) (hbot : (⊥ : L) ∉ S)
    (hinf : ∀ {a b : L}, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hup : ∀ {a b : L}, a ≤ b → a ∈ S → b ∈ S) {a : L} :
    a ∈ ofSet S htop hbot hinf hup ↔ a ∈ S := Iff.rfl

/-- Pointwise extensionality for `ProperFilter L`. -/
@[ext] theorem ext {x y : ProperFilter L} (h : ∀ a : L, a ∈ x ↔ a ∈ y) : x = y := SetLike.ext h
/-- Order comparison on `ProperFilter L` is set inclusion. -/
theorem le_iff_subset {x y : ProperFilter L} : x ≤ y ↔ (x : Set L) ⊆ (y : Set L) := Iff.rfl
/-- Pointwise characterization of `x ≤ y` on `ProperFilter L`. -/
theorem le_iff {x y : ProperFilter L} : x ≤ y ↔ ∀ ⦃a : L⦄, a ∈ x → a ∈ y := Iff.rfl
/-- Every proper filter contains `⊤`. -/
@[simp] theorem top_mem (x : ProperFilter L) : (⊤ : L) ∈ x := (x : Order.PFilter L).top_mem
/-- No proper filter contains `⊥`. -/
@[simp] theorem bot_notMem (x : ProperFilter L) : (⊥ : L) ∉ x :=
  Order.PFilter.isProper_iff_bot_notMem.mp x.isProper_toPFilter
/-- Every element of a proper filter is nonzero (`≠ ⊥`). -/
theorem ne_bot_of_mem {x : ProperFilter L} {a : L} (ha : a ∈ x) : a ≠ ⊥ :=
  fun h ↦ x.bot_notMem (h ▸ ha)
/-- Proper filters are upward closed. -/
theorem mem_of_le {x : ProperFilter L} {a b : L} (hab : a ≤ b) (ha : a ∈ x) : b ∈ x :=
  (x : Order.PFilter L).mem_of_le hab ha
/-- Proper filters are closed under binary meets. -/
theorem inf_mem {x : ProperFilter L} {a b : L} (ha : a ∈ x) (hb : b ∈ x) : a ⊓ b ∈ x :=
  (x : Order.PFilter L).inf_mem ha hb
/-- Meet membership characterization `a ⊓ b ∈ x ↔ a ∈ x ∧ b ∈ x` in a proper filter. -/
@[simp] theorem inf_mem_iff {x : ProperFilter L} {a b : L} : a ⊓ b ∈ x ↔ a ∈ x ∧ b ∈ x :=
  ⟨fun h ↦ ⟨x.mem_of_le inf_le_left h, x.mem_of_le inf_le_right h⟩, fun ⟨ha, hb⟩ ↦ x.inf_mem ha hb⟩
/-- A proper filter cannot contain both `a` and `aᶜ`. -/
theorem compl_notMem_of_mem {x : ProperFilter L} {a : L} (ha : a ∈ x) : aᶜ ∉ x :=
  fun hac ↦ x.bot_notMem (Ortholattice.inf_compl_eq_bot a ▸ x.inf_mem ha hac)

/-- Pullback `f⁻¹(y)` of a proper filter `y : ProperFilter M` along `f : OrtholatticeHom L M`. -/
def comap (f : OrtholatticeHom L M) (y : ProperFilter M) : ProperFilter L :=
  ofSet {a : L | f a ∈ y}
    (by change f ⊤ ∈ y; rw [map_top]; exact y.top_mem)
    (by change f ⊥ ∉ y; rw [map_bot]; exact y.bot_notMem)
    (fun ha hb ↦ by change f (_ ⊓ _) ∈ y; rw [map_inf]; exact y.inf_mem ha hb)
    (fun hab ha ↦ y.mem_of_le (f.monotone hab) ha)
/-- Membership in `ProperFilter.comap f y`. -/
@[simp, grind =] theorem mem_comap {f : OrtholatticeHom L M} {y : ProperFilter M} {a : L} :
    a ∈ comap f y ↔ f a ∈ y := Iff.rfl

/-- The principal proper filter `↑a = {b : L | a ≤ b}` generated by a nonzero element `a ≠ ⊥`. -/
def principal {a : L} (ha : a ≠ ⊥) : ProperFilter L :=
  mk (Order.PFilter.principal a) (Order.PFilter.isProper_principal_iff.mpr ha)
/-- Membership in `ProperFilter.principal ha` is `a ≤ b`. -/
@[simp, grind =] theorem mem_principal_iff {a b : L} (ha : a ≠ ⊥) :
    b ∈ principal ha ↔ a ≤ b := Order.PFilter.mem_principal
/-- Every nonzero element `a` belongs to `ProperFilter.principal ha`. -/
theorem mem_principal_self {a : L} (ha : a ≠ ⊥) : a ∈ principal ha := le_rfl
/-- `ProperFilter.principal ha ≤ x` holds if and only if `a ∈ x`. -/
@[simp] theorem principal_le_iff {a : L} (ha : a ≠ ⊥) {x : ProperFilter L} :
    principal ha ≤ x ↔ a ∈ x :=
  ⟨fun h ↦ h (mem_principal_self ha),
    fun hax _ hb ↦ x.mem_of_le ((mem_principal_iff ha).mp hb) hax⟩
/-- On a nontrivial ortholattice `L`, `ProperFilter L` is nonempty. -/
instance instNonempty [Nontrivial L] : Nonempty (ProperFilter L) := ⟨principal top_ne_bot⟩

/-- Goldblatt's orthoframe structure on $\mathcal{F}(L)$: $x \perp y$ iff there exists $a \in L^*$
with $a \in x$ and $a' \in y$. -/
instance instOrthoframe : Orthoframe (ProperFilter L) where
  orth x y := ∃ a : L, a ≠ ⊥ ∧ a ∈ x ∧ aᶜ ∈ y
  orth_irrefl x := by rintro ⟨a, _, hax, hacx⟩; exact x.compl_notMem_of_mem hax hacx
  orth_symm := by
    rintro x y ⟨a, _, hax, hacy⟩
    exact ⟨aᶜ, y.ne_bot_of_mem hacy, hacy, by simpa only [Ortholattice.compl_compl] using hax⟩

/-- Definitional formula for orthogonality on `ProperFilter L`. -/
theorem orth_def (x y : ProperFilter L) : orth x y = (∃ a : L, a ≠ ⊥ ∧ a ∈ x ∧ aᶜ ∈ y) := rfl
/-- Unfolding characterization of orthogonality on `ProperFilter L` with explicit `a ≠ ⊥`. -/
@[grind =] theorem orth_iff {x y : ProperFilter L} :
    orth x y ↔ ∃ a : L, a ≠ ⊥ ∧ a ∈ x ∧ aᶜ ∈ y := Iff.rfl
/-- Simplified characterization of orthogonality on `ProperFilter L`. -/
@[simp] theorem orth_iff_exists {x y : ProperFilter L} : orth x y ↔ ∃ a : L, a ∈ x ∧ aᶜ ∈ y :=
  ⟨fun ⟨a, _, ha, hac⟩ ↦ ⟨a, ha, hac⟩, fun ⟨a, ha, hac⟩ ↦ ⟨a, x.ne_bot_of_mem ha, ha, hac⟩⟩
/-- Upward persistence of orthogonality on the left in `ProperFilter L`. -/
theorem orth_of_le_left {x y z : ProperFilter L} (hxz : orth x z) (hxy : x ≤ y) : orth y z := by
  obtain ⟨a, ha, hax, hacz⟩ := hxz; exact ⟨a, ha, hxy hax, hacz⟩
/-- Upward persistence of orthogonality on the right in `ProperFilter L`. -/
theorem orth_of_le_right {x y z : ProperFilter L} (hxy : orth x y) (hyz : y ≤ z) : orth x z :=
  orth_symm (orth_of_le_left (orth_symm hxy) hyz)

end ProperFilter

/-! ### Bi-orthogonally closed subsets $\mathcal{B}(X)$ as a complete ortholattice -/

section OrthoframeSets

variable {X : Type*} [Orthoframe X]

/-- The orthogonal subset $S^\perp = \{y \in X \mid \forall x \in S,\; x \perp y\}$ of `S : Set X`.
-/
def orthSet (S : Set X) : Set X := {y : X | ∀ x ∈ S, orth x y}
/-- The bi-orthogonal closure $S^{\perp\perp} = (S^\perp)^\perp$ of `S : Set X`. -/
def biorthSet (S : Set X) : Set X := orthSet (orthSet S)
/-- Definitional formula for `orthSet`. -/
theorem orthSet_def (S : Set X) : orthSet S = {y : X | ∀ x ∈ S, orth x y} := rfl
/-- Definitional formula for `biorthSet`. -/
theorem biorthSet_def (S : Set X) : biorthSet S = orthSet (orthSet S) := rfl
/-- Membership characterization for `orthSet S`. -/
@[simp, grind =] theorem mem_orthSet_iff {S : Set X} {y : X} :
    y ∈ orthSet S ↔ ∀ x ∈ S, orth x y := Iff.rfl
/-- Membership characterization for `biorthSet S`. -/
theorem mem_biorthSet_iff {S : Set X} {x : X} :
    x ∈ biorthSet S ↔ ∀ y ∈ orthSet S, orth y x := Iff.rfl
/-- Symmetric Galois law `S ⊆ orthSet T ↔ T ⊆ orthSet S`. -/
theorem subset_orthSet_iff {S T : Set X} : S ⊆ orthSet T ↔ T ⊆ orthSet S :=
  ⟨fun h _ hy _ hx ↦ orth_symm (h hx _ hy), fun h _ hx _ hy ↦ orth_symm (h hy _ hx)⟩
/-- Orthogonal complement of the empty set is `Set.univ`. -/
@[simp] theorem orthSet_empty : orthSet (∅ : Set X) = Set.univ := by ext y; simp
/-- Orthogonal complement of `Set.univ` is `∅` by irreflexivity of `orth`. -/
@[simp] theorem orthSet_univ : orthSet (Set.univ : Set X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ orth_irrefl y (hy y trivial)
/-- Bi-orthogonal closure of `∅` is `∅`. -/
@[simp] theorem biorthSet_empty : biorthSet (∅ : Set X) = ∅ := by
  rw [biorthSet_def, orthSet_empty, orthSet_univ]
/-- Bi-orthogonal closure of `Set.univ` is `Set.univ`. -/
@[simp] theorem biorthSet_univ : biorthSet (Set.univ : Set X) = Set.univ := by
  rw [biorthSet_def, orthSet_univ, orthSet_empty]
/-- `orthSet` reverses subset inclusion. -/
theorem orthSet_anti : Antitone (orthSet : Set X → Set X) := fun _ _ h _ hy x hx ↦ hy x (h hx)
/-- `biorthSet` preserves subset inclusion. -/
theorem biorthSet_mono : Monotone (biorthSet : Set X → Set X) :=
  fun _ _ h ↦ orthSet_anti (orthSet_anti h)
/-- Every subset `S : Set X` is contained in its bi-orthogonal closure `biorthSet S`. -/
theorem subset_biorthSet (S : Set X) : S ⊆ biorthSet S := subset_orthSet_iff.mpr Set.Subset.rfl
/-- Threefold orthogonal stabilization `(S^{\perp\perp})^\perp = S^\perp`. -/
@[simp] theorem orthSet_biorthSet (S : Set X) : orthSet (biorthSet S) = orthSet S :=
  Set.Subset.antisymm (orthSet_anti (subset_biorthSet S)) (subset_biorthSet (orthSet S))
/-- Every orthogonal set `orthSet S` is fixed by `biorthSet`. -/
@[simp] theorem biorthSet_orthSet (S : Set X) : biorthSet (orthSet S) = orthSet S :=
  orthSet_biorthSet S
/-- Idempotence of bi-orthogonal closure: `(S^{\perp\perp})^{\perp\perp} = S^{\perp\perp}`. -/
@[simp] theorem biorthSet_biorthSet (S : Set X) : biorthSet (biorthSet S) = biorthSet S :=
  biorthSet_orthSet (orthSet S)
/-- `orthSet` turns binary unions into intersections. -/
theorem orthSet_union (S T : Set X) : orthSet (S ∪ T) = orthSet S ∩ orthSet T := by
  ext y; simp only [mem_orthSet_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨hS, hT⟩ x hx ↦ hx.elim (hS x) (hT x)⟩
/-- `orthSet` turns arbitrary set unions `⋃₀ 𝒜` into intersections. -/
theorem orthSet_sUnion (𝒜 : Set (Set X)) : orthSet (⋃₀ 𝒜) = ⋂ S ∈ 𝒜, orthSet S := by
  ext y; simp only [mem_orthSet_iff, Set.mem_sUnion, Set.mem_iInter]
  exact ⟨fun h S hS x hx ↦ h x ⟨S, hS, hx⟩, fun h x ⟨S, hS, hx⟩ ↦ h S hS x hx⟩
/-- `orthSet` turns indexed unions `⋃ i, f i` into indexed intersections. -/
theorem orthSet_iUnion {ι : Sort*} (f : ι → Set X) :
    orthSet (⋃ i, f i) = ⋂ i, orthSet (f i) := by
  ext y; simp only [mem_orthSet_iff, Set.mem_iUnion, Set.mem_iInter]
  exact ⟨fun h i x hx ↦ h x ⟨i, hx⟩, fun h x ⟨i, hx⟩ ↦ h i x hx⟩
/-- Closure absorption on the left of a union. -/
theorem biorthSet_union_biorthSet_left (S T : Set X) :
    biorthSet (biorthSet S ∪ T) = biorthSet (S ∪ T) := by
  rw [biorthSet_def, orthSet_union, orthSet_biorthSet, ← orthSet_union, ← biorthSet_def]
/-- Closure absorption on the right of a union. -/
theorem biorthSet_union_biorthSet_right (S T : Set X) :
    biorthSet (S ∪ biorthSet T) = biorthSet (S ∪ T) := by
  rw [biorthSet_def, orthSet_union, orthSet_biorthSet, ← orthSet_union, ← biorthSet_def]
/-- Closure absorption across indexed unions. -/
theorem biorthSet_iUnion_biorthSet {ι : Sort*} (f : ι → Set X) :
    biorthSet (⋃ i, biorthSet (f i)) = biorthSet (⋃ i, f i) := by
  rw [biorthSet_def, orthSet_iUnion]; simp only [orthSet_biorthSet]
  rw [← orthSet_iUnion, ← biorthSet_def]
/-- Every subset is disjoint from its orthogonal complement: `S ∩ orthSet S = ∅`. -/
@[simp] theorem inter_orthSet_self (S : Set X) : S ∩ orthSet S = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxO⟩ ↦ orth_irrefl x (hxO x hxS)
/-- Commuted disjointness `orthSet S ∩ S = ∅`. -/
@[simp] theorem orthSet_inter_self (S : Set X) : orthSet S ∩ S = ∅ := by
  rw [Set.inter_comm, inter_orthSet_self]

/-- A subset `S : Set X` of an orthoframe is bi-orthogonally closed if `biorthSet S = S`. -/
def IsBiorthClosed (S : Set X) : Prop := biorthSet S = S
/-- Definitional characterization of `IsBiorthClosed`. -/
@[simp, grind =] theorem isBiorthClosed_iff {S : Set X} :
    IsBiorthClosed S ↔ biorthSet S = S := Iff.rfl
/-- Rewrite helper `h.biorthSet_eq : biorthSet S = S` for `h : IsBiorthClosed S`. -/
theorem IsBiorthClosed.biorthSet_eq {S : Set X} (h : IsBiorthClosed S) : biorthSet S = S := h
/-- Least closed superset property: if `T` is bi-orthogonally closed and `S ⊆ T`, then
`biorthSet S ⊆ T`. -/
theorem IsBiorthClosed.biorthSet_subset_of_subset {S T : Set X} (hT : IsBiorthClosed T)
    (h : S ⊆ T) : biorthSet S ⊆ T := hT.biorthSet_eq ▸ biorthSet_mono h
/-- The empty subset of an orthoframe is bi-orthogonally closed. -/
theorem isBiorthClosed_empty : IsBiorthClosed (∅ : Set X) := biorthSet_empty
/-- The universal subset `Set.univ` of an orthoframe is bi-orthogonally closed. -/
theorem isBiorthClosed_univ : IsBiorthClosed (Set.univ : Set X) := biorthSet_univ
/-- Every orthogonal subset `orthSet S` is bi-orthogonally closed. -/
theorem isBiorthClosed_orthSet (S : Set X) : IsBiorthClosed (orthSet S) := biorthSet_orthSet S
/-- Every bi-orthogonal closure `biorthSet S` is bi-orthogonally closed. -/
theorem isBiorthClosed_biorthSet (S : Set X) : IsBiorthClosed (biorthSet S) := biorthSet_biorthSet S
/-- Binary intersections of bi-orthogonally closed sets are bi-orthogonally closed. -/
theorem IsBiorthClosed.inter {S T : Set X} (hS : IsBiorthClosed S) (hT : IsBiorthClosed T) :
    IsBiorthClosed (S ∩ T) :=
  Set.Subset.antisymm
    (Set.subset_inter (hS.biorthSet_subset_of_subset Set.inter_subset_left)
      (hT.biorthSet_subset_of_subset Set.inter_subset_right))
    (subset_biorthSet (S ∩ T))
/-- Arbitrary intersections `⋂₀ 𝒜` of bi-orthogonally closed sets are bi-orthogonally closed. -/
theorem isBiorthClosed_sInter {𝒜 : Set (Set X)} (h𝒜 : ∀ S ∈ 𝒜, IsBiorthClosed S) :
    IsBiorthClosed (⋂₀ 𝒜) :=
  Set.Subset.antisymm
    (Set.subset_sInter fun S hS ↦
      (h𝒜 S hS).biorthSet_subset_of_subset (Set.sInter_subset_of_mem hS))
    (subset_biorthSet (⋂₀ 𝒜))
/-- Indexed intersections `⋂ i, f i` of bi-orthogonally closed sets are bi-orthogonally closed. -/
theorem isBiorthClosed_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsBiorthClosed (f i)) :
    IsBiorthClosed (⋂ i, f i) :=
  Set.Subset.antisymm
    (Set.subset_iInter fun i ↦ (hf i).biorthSet_subset_of_subset (Set.iInter_subset f i))
    (subset_biorthSet (⋂ i, f i))

variable (X) in
/-- Bi-orthogonal closure `S ↦ S^{\perp\perp}` bundled as a `ClosureOperator (Set X)`. -/
def biorthClosure : ClosureOperator (Set X) where
  toFun := biorthSet; monotone' := biorthSet_mono; le_closure' := subset_biorthSet
  idempotent' := biorthSet_biorthSet; IsClosed := IsBiorthClosed; isClosed_iff := Iff.rfl
/-- Coercing `biorthClosure X` yields `biorthSet`. -/
@[simp, grind =] theorem coe_biorthClosure : (biorthClosure X : Set X → Set X) = biorthSet := rfl
/-- Evaluating `biorthClosure X` at `S` yields `biorthSet S`. -/
@[simp, grind =] theorem biorthClosure_apply (S : Set X) : biorthClosure X S = biorthSet S := rfl
/-- Closedness for `biorthClosure X` coincides with `IsBiorthClosed`. -/
@[simp, grind =] theorem isClosed_biorthClosure_iff {S : Set X} :
    (biorthClosure X).IsClosed S ↔ IsBiorthClosed S := Iff.rfl
/-- Transfer of bi-orthogonal membership along orthogonality persistence. -/
theorem biorthSet_mem_of_forall_orth {S : Set X} {x y : X} (hx : x ∈ biorthSet S)
    (hxy : ∀ z : X, orth x z → orth y z) : y ∈ biorthSet S :=
  fun z hz ↦ orth_symm (hxy z (orth_symm (hx z hz)))

end OrthoframeSets

/-- On `ProperFilter L`, every bi-orthogonal closure `biorthSet S` is upward closed. -/
theorem biorthSet_mem_of_le {L : Type*} [Ortholattice L] {S : Set (ProperFilter L)}
    {x y : ProperFilter L} (hx : x ∈ biorthSet S) (hxy : x ≤ y) : y ∈ biorthSet S :=
  biorthSet_mem_of_forall_orth hx fun _ hxz ↦ ProperFilter.orth_of_le_left hxz hxy
/-- Every bi-orthogonally closed subset of Goldblatt's orthoframe `ProperFilter L` is an upset. -/
theorem IsBiorthClosed.mem_of_le {L : Type*} [Ortholattice L] {S : Set (ProperFilter L)}
    (hS : IsBiorthClosed S) {x y : ProperFilter L} (hx : x ∈ S) (hxy : x ≤ y) : y ∈ S := by
  rw [← hS.biorthSet_eq] at hx ⊢; exact biorthSet_mem_of_le hx hxy

/-- The complete ortholattice $\mathcal{B}(X)$ of bi-orthogonally closed subsets of `X`. -/
def BiorthClosed (X : Type*) [Orthoframe X] : Type _ := {S : Set X // IsBiorthClosed S}

namespace BiorthClosed

variable {X : Type*} [Orthoframe X]

/-- `SetLike` instance viewing `A : BiorthClosed X` as a subset of `X`. -/
instance instSetLike : SetLike (BiorthClosed X) X where
  coe A := A.1; coe_injective _ _ h := Subtype.ext h
/-- Subset-inclusion partial order on `BiorthClosed X`. -/
instance instPartialOrder : PartialOrder (BiorthClosed X) :=
  PartialOrder.ofSetLike (BiorthClosed X)
/-- Every `A : BiorthClosed X` is bi-orthogonally closed as a subset of `X`. -/
theorem isBiorthClosed_coe (A : BiorthClosed X) : IsBiorthClosed (A : Set X) := A.2
/-- Bi-orthogonal closure fixes `(A : Set X)`. -/
@[simp, grind =] theorem biorthSet_coe (A : BiorthClosed X) :
    biorthSet (A : Set X) = (A : Set X) := A.2
/-- Constructor for `BiorthClosed X`. -/
def mk (S : Set X) (hS : IsBiorthClosed S) : BiorthClosed X := ⟨S, hS⟩
/-- Coercing `BiorthClosed.mk S hS` to `Set X` returns `S`. -/
@[simp, grind =] theorem coe_mk (S : Set X) (hS : IsBiorthClosed S) :
    ((mk S hS : BiorthClosed X) : Set X) = S := rfl
/-- Membership in `BiorthClosed.mk S hS`. -/
@[simp, grind =] theorem mem_mk {S : Set X} (hS : IsBiorthClosed S) {x : X} :
    x ∈ mk S hS ↔ x ∈ S := Iff.rfl
/-- Pointwise extensionality for `BiorthClosed X`. -/
@[ext] theorem ext {A B : BiorthClosed X} (h : ∀ x : X, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h
/-- Subset characterization of `A ≤ B` on `BiorthClosed X`. -/
@[grind =] theorem coe_le_coe {A B : BiorthClosed X} : (A : Set X) ⊆ (B : Set X) ↔ A ≤ B :=
  SetLike.coe_subset_coe

/-- Complete lattice structure on $\mathcal{B}(X)$: meets are intersections, joins are
bi-orthogonal closures of unions, `⊥` is `∅`, and `⊤` is `Set.univ`. -/
instance instCompleteLattice : CompleteLattice (BiorthClosed X) where
  sup A B := mk (biorthSet ((A : Set X) ∪ (B : Set X))) (isBiorthClosed_biorthSet _)
  le_sup_left _ _ := Set.Subset.trans Set.subset_union_left (subset_biorthSet _)
  le_sup_right _ _ := Set.Subset.trans Set.subset_union_right (subset_biorthSet _)
  sup_le _ _ C hAC hBC := C.isBiorthClosed_coe.biorthSet_subset_of_subset (Set.union_subset hAC hBC)
  inf A B := mk ((A : Set X) ∩ (B : Set X)) (A.isBiorthClosed_coe.inter B.isBiorthClosed_coe)
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := mk Set.univ isBiorthClosed_univ; le_top _ := Set.subset_univ _
  bot := mk ∅ isBiorthClosed_empty; bot_le _ := Set.empty_subset _
  sSup 𝒜 := mk (biorthSet (⋃ A ∈ 𝒜, (A : Set X))) (isBiorthClosed_biorthSet _)
  isLUB_sSup _ :=
    ⟨fun _ hA ↦ (Set.subset_biUnion_of_mem hA).trans (subset_biorthSet _),
      fun C hC ↦ C.isBiorthClosed_coe.biorthSet_subset_of_subset (Set.iUnion₂_subset hC)⟩
  sInf 𝒜 := mk (⋂ A ∈ 𝒜, (A : Set X))
    (isBiorthClosed_iInter fun A ↦ isBiorthClosed_iInter fun _ ↦ A.isBiorthClosed_coe)
  isGLB_sInf _ := ⟨fun _ hA ↦ Set.biInter_subset_of_mem hA, fun _ hC ↦ Set.subset_iInter₂ hC⟩

/-- Ortholattice structure on $\mathcal{B}(X)$ with orthocomplement $A^\perp = \mathrm{orthSet}(A)$.
-/
instance instOrtholattice : Ortholattice (BiorthClosed X) where
  compl A := mk (orthSet (A : Set X)) (isBiorthClosed_orthSet _)
  compl_compl A := SetLike.coe_injective A.biorthSet_coe
  compl_anti h := orthSet_anti h
  inf_compl_eq_bot A := SetLike.coe_injective (inter_orthSet_self (A : Set X))
  sup_compl_eq_top A := SetLike.coe_injective <| by
    change biorthSet ((A : Set X) ∪ orthSet (A : Set X)) = Set.univ
    rw [biorthSet_def, orthSet_union, inter_orthSet_self (orthSet (A : Set X)), orthSet_empty]

/-- Complete ortholattice instance on $\mathcal{B}(X)$. -/
instance instCompleteOrtholattice : CompleteOrtholattice (BiorthClosed X) := {}
/-- Coercion of `⊥ : BiorthClosed X` to `Set X`. -/
@[simp, grind =] theorem coe_bot : ((⊥ : BiorthClosed X) : Set X) = ∅ := rfl
/-- No element belongs to `⊥ : BiorthClosed X`. -/
@[simp] theorem notMem_bot (x : X) : x ∉ (⊥ : BiorthClosed X) := Set.notMem_empty x
/-- Coercion of `⊤ : BiorthClosed X` to `Set X`. -/
@[simp, grind =] theorem coe_top : ((⊤ : BiorthClosed X) : Set X) = Set.univ := rfl
/-- Every element of `X` belongs to `⊤ : BiorthClosed X`. -/
@[simp] theorem mem_top (x : X) : x ∈ (⊤ : BiorthClosed X) := trivial
/-- Coercion of `A ⊓ B` in `BiorthClosed X` is set intersection. -/
@[simp, grind =] theorem coe_inf (A B : BiorthClosed X) :
    ((A ⊓ B : BiorthClosed X) : Set X) = (A : Set X) ∩ (B : Set X) := rfl
/-- Membership in `A ⊓ B` in `BiorthClosed X`. -/
@[simp, grind =] theorem mem_inf_iff {A B : BiorthClosed X} {x : X} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
/-- Coercion of `A ⊔ B` in `BiorthClosed X` is `biorthSet ((A : Set X) ∪ (B : Set X))`. -/
@[simp, grind =] theorem coe_sup (A B : BiorthClosed X) :
    ((A ⊔ B : BiorthClosed X) : Set X) = biorthSet ((A : Set X) ∪ (B : Set X)) := rfl
/-- Coercion of `sInf 𝒜` in `BiorthClosed X` is `⋂ A ∈ 𝒜, (A : Set X)`. -/
@[simp, grind =] theorem coe_sInf (𝒜 : Set (BiorthClosed X)) :
    ((sInf 𝒜 : BiorthClosed X) : Set X) = ⋂ A ∈ 𝒜, (A : Set X) := rfl
/-- Membership in `sInf 𝒜` in `BiorthClosed X`. -/
@[simp, grind =] theorem mem_sInf_iff {𝒜 : Set (BiorthClosed X)} {x : X} :
    x ∈ sInf 𝒜 ↔ ∀ A ∈ 𝒜, x ∈ A := Set.mem_iInter₂
/-- Coercion of `⨅ i, f i` in `BiorthClosed X` is `⋂ i, (f i : Set X)`. -/
@[simp, grind =] theorem coe_iInf {ι : Sort*} (f : ι → BiorthClosed X) :
    ((⨅ i, f i : BiorthClosed X) : Set X) = ⋂ i, (f i : Set X) := by
  rw [iInf, coe_sInf, Set.biInter_range]
/-- Membership in `⨅ i, f i` in `BiorthClosed X`. -/
@[simp, grind =] theorem mem_iInf_iff {ι : Sort*} {f : ι → BiorthClosed X} {x : X} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl
/-- Coercion of `sSup 𝒜` in `BiorthClosed X` is `biorthSet (⋃ A ∈ 𝒜, (A : Set X))`. -/
@[simp, grind =] theorem coe_sSup (𝒜 : Set (BiorthClosed X)) :
    ((sSup 𝒜 : BiorthClosed X) : Set X) = biorthSet (⋃ A ∈ 𝒜, (A : Set X)) := rfl
/-- Coercion of `⨆ i, f i` in `BiorthClosed X` is `biorthSet (⋃ i, (f i : Set X))`. -/
@[simp, grind =] theorem coe_iSup {ι : Sort*} (f : ι → BiorthClosed X) :
    ((⨆ i, f i : BiorthClosed X) : Set X) = biorthSet (⋃ i, (f i : Set X)) := by
  rw [iSup, coe_sSup, Set.biUnion_range]
/-- Coercion of `Aᶜ` in `BiorthClosed X` is `orthSet (A : Set X)`. -/
@[simp, grind =] theorem coe_compl (A : BiorthClosed X) :
    ((Aᶜ : BiorthClosed X) : Set X) = orthSet (A : Set X) := rfl
/-- Membership in `Aᶜ` in `BiorthClosed X`. -/
@[simp, grind =] theorem mem_compl_iff {A : BiorthClosed X} {y : X} :
    y ∈ Aᶜ ↔ ∀ x ∈ A, orth x y := Iff.rfl
/-- Every element of `BiorthClosed (ProperFilter L)` is upward closed in `ProperFilter L`. -/
theorem mem_of_le {L : Type*} [Ortholattice L] {A : BiorthClosed (ProperFilter L)}
    {x y : ProperFilter L} (hx : x ∈ A) (hxy : x ≤ y) : y ∈ A :=
  A.isBiorthClosed_coe.mem_of_le hx hxy

end BiorthClosed

/-! ### MacLaren and Goldblatt ortholattice embeddings -/

section Embeddings

variable {L : Type*} [Ortholattice L]

/-- Principal lower subset $g(a) = \{b \in L^* \mid b \le a\}$ in MacLaren's orthoframe. -/
def macLarenSet (a : L) : Set (MacLarenFrame L) := {b : MacLarenFrame L | (b : L) ≤ a}
/-- Definitional formula for `macLarenSet`. -/
theorem macLarenSet_def (a : L) : macLarenSet a = {b : MacLarenFrame L | (b : L) ≤ a} := rfl
/-- Membership in `macLarenSet a`. -/
@[simp, grind =] theorem mem_macLarenSet_iff {a : L} {b : MacLarenFrame L} :
    b ∈ macLarenSet a ↔ (b : L) ≤ a := Iff.rfl
/-- `macLarenSet ⊥` is empty since elements of `MacLarenFrame L` are nonzero. -/
@[simp] theorem macLarenSet_bot : macLarenSet (⊥ : L) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ b.coe_ne_bot (le_bot_iff.mp hb)
/-- `macLarenSet ⊤` is `Set.univ`. -/
@[simp] theorem macLarenSet_top : macLarenSet (⊤ : L) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ le_top
/-- `macLarenSet` preserves binary meets as intersections. -/
@[simp] theorem macLarenSet_inf (a₁ a₂ : L) :
    macLarenSet (a₁ ⊓ a₂) = macLarenSet a₁ ∩ macLarenSet a₂ := by ext b; exact le_inf_iff
/-- Orthogonal complement of `macLarenSet a` in `MacLarenFrame L` equals `macLarenSet aᶜ`. -/
@[simp] theorem orthSet_macLarenSet (a : L) : orthSet (macLarenSet a) = macLarenSet aᶜ := by
  ext c; simp only [mem_orthSet_iff, mem_macLarenSet_iff, MacLarenFrame.orth_iff]
  refine ⟨fun h ↦ ?_, fun hc b hb ↦ hb.trans (Ortholattice.le_compl_iff_le_compl.mp hc)⟩
  by_cases ha : a = ⊥
  · simp [ha]
  · exact Ortholattice.le_compl_iff_le_compl.mp (h (MacLarenFrame.mk a ha) le_rfl)
/-- Every `macLarenSet a` is bi-orthogonally closed in `MacLarenFrame L`. -/
theorem isBiorthClosed_macLarenSet (a : L) : IsBiorthClosed (macLarenSet a) := by
  rw [isBiorthClosed_iff, biorthSet_def, orthSet_macLarenSet, orthSet_macLarenSet,
    Ortholattice.compl_compl]

/-- MacLaren's ortholattice embedding $g : L \to \mathcal{B}(L^*, \perp)$. -/
def macLarenEmb : OrtholatticeHom L (BiorthClosed (MacLarenFrame L)) :=
  OrtholatticeHom.ofMapInfCompl
    (fun a ↦ BiorthClosed.mk (macLarenSet a) (isBiorthClosed_macLarenSet a))
    (fun a₁ a₂ ↦ SetLike.coe_injective (macLarenSet_inf a₁ a₂))
    (fun a ↦ SetLike.coe_injective (orthSet_macLarenSet a).symm)
/-- Underlying set of `macLarenEmb a` is `macLarenSet a`. -/
@[simp, grind =] theorem coe_macLarenEmb (a : L) :
    ((macLarenEmb a : BiorthClosed (MacLarenFrame L)) : Set (MacLarenFrame L)) =
      macLarenSet a := rfl
/-- Membership in `macLarenEmb a` is `(b : L) ≤ a`. -/
@[simp, grind =] theorem mem_macLarenEmb_iff {a : L} {b : MacLarenFrame L} :
    b ∈ macLarenEmb a ↔ (b : L) ≤ a := Iff.rfl
/-- `macLarenEmb` is an order embedding: `macLarenEmb a₁ ≤ macLarenEmb a₂ ↔ a₁ ≤ a₂`. -/
@[simp, grind =] theorem macLarenEmb_le_iff {a₁ a₂ : L} :
    macLarenEmb a₁ ≤ macLarenEmb a₂ ↔ a₁ ≤ a₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ macLarenEmb.monotone h⟩
  by_cases ha₁ : a₁ = ⊥
  · simp [ha₁]
  · have hmem : MacLarenFrame.mk a₁ ha₁ ∈ macLarenEmb a₁ := mem_macLarenEmb_iff.mpr le_rfl
    exact mem_macLarenEmb_iff.mp (h hmem)
/-- `macLarenEmb` is injective. -/
theorem macLarenEmb_injective : Function.Injective (macLarenEmb (L := L)) :=
  fun _ _ h ↦ le_antisymm (macLarenEmb_le_iff.mp h.le) (macLarenEmb_le_iff.mp h.ge)

/-- Goldblatt's subset $h(a) = \{x \in \mathcal{F}(L) \mid a \in x\}$ of proper filters. -/
def goldblattSet (a : L) : Set (ProperFilter L) := {x : ProperFilter L | a ∈ x}
/-- Definitional formula for `goldblattSet`. -/
theorem goldblattSet_def (a : L) : goldblattSet a = {x : ProperFilter L | a ∈ x} := rfl
/-- Membership in `goldblattSet a` is `a ∈ x`. -/
@[simp, grind =] theorem mem_goldblattSet_iff {a : L} {x : ProperFilter L} :
    x ∈ goldblattSet a ↔ a ∈ x := Iff.rfl
/-- `goldblattSet ⊥` is empty since proper filters exclude `⊥`. -/
@[simp] theorem goldblattSet_bot : goldblattSet (⊥ : L) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x ↦ x.bot_notMem
/-- `goldblattSet ⊤` is `Set.univ` since proper filters contain `⊤`. -/
@[simp] theorem goldblattSet_top : goldblattSet (⊤ : L) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ x.top_mem
/-- `goldblattSet` preserves binary meets as intersections. -/
@[simp] theorem goldblattSet_inf (a₁ a₂ : L) :
    goldblattSet (a₁ ⊓ a₂) = goldblattSet a₁ ∩ goldblattSet a₂ := by ext x; exact x.inf_mem_iff
/-- Orthogonal complement of `goldblattSet a` in `ProperFilter L` equals `goldblattSet aᶜ`. -/
@[simp] theorem orthSet_goldblattSet (a : L) : orthSet (goldblattSet a) = goldblattSet aᶜ := by
  ext y; simp only [mem_orthSet_iff, mem_goldblattSet_iff, ProperFilter.orth_iff_exists]
  refine ⟨fun h ↦ ?_, fun hac x hax ↦ ⟨a, hax, hac⟩⟩
  by_cases ha : a = ⊥
  · subst ha; simpa only [Ortholattice.compl_bot] using y.top_mem
  · obtain ⟨b, hab, hbcy⟩ := h (ProperFilter.principal ha) (ProperFilter.mem_principal_self ha)
    rw [ProperFilter.mem_principal_iff] at hab
    exact y.mem_of_le (Ortholattice.compl_anti hab) hbcy
/-- Every `goldblattSet a` is bi-orthogonally closed in `ProperFilter L`. -/
theorem isBiorthClosed_goldblattSet (a : L) : IsBiorthClosed (goldblattSet a) := by
  rw [isBiorthClosed_iff, biorthSet_def, orthSet_goldblattSet, orthSet_goldblattSet,
    Ortholattice.compl_compl]

/-- Goldblatt's ortholattice embedding $h : L \to \mathcal{B}(\mathcal{F}(L), \perp)$. -/
def goldblattEmb : OrtholatticeHom L (BiorthClosed (ProperFilter L)) :=
  OrtholatticeHom.ofMapInfCompl
    (fun a ↦ BiorthClosed.mk (goldblattSet a) (isBiorthClosed_goldblattSet a))
    (fun a₁ a₂ ↦ SetLike.coe_injective (goldblattSet_inf a₁ a₂))
    (fun a ↦ SetLike.coe_injective (orthSet_goldblattSet a).symm)
/-- Underlying set of `goldblattEmb a` is `goldblattSet a`. -/
@[simp, grind =] theorem coe_goldblattEmb (a : L) :
    ((goldblattEmb a : BiorthClosed (ProperFilter L)) : Set (ProperFilter L)) =
      goldblattSet a := rfl
/-- Membership in `goldblattEmb a` is `a ∈ x`. -/
@[simp, grind =] theorem mem_goldblattEmb_iff {a : L} {x : ProperFilter L} :
    x ∈ goldblattEmb a ↔ a ∈ x := Iff.rfl
/-- `goldblattEmb` is an order embedding: `goldblattEmb a₁ ≤ goldblattEmb a₂ ↔ a₁ ≤ a₂`. -/
@[simp, grind =] theorem goldblattEmb_le_iff {a₁ a₂ : L} :
    goldblattEmb a₁ ≤ goldblattEmb a₂ ↔ a₁ ≤ a₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ goldblattEmb.monotone h⟩
  by_cases ha₁ : a₁ = ⊥
  · simp [ha₁]
  · have hmem : ProperFilter.principal ha₁ ∈ goldblattEmb a₁ :=
      mem_goldblattEmb_iff.mpr (ProperFilter.mem_principal_self ha₁)
    exact (ProperFilter.mem_principal_iff ha₁).mp (mem_goldblattEmb_iff.mp (h hmem))
/-- `goldblattEmb` is injective. -/
theorem goldblattEmb_injective : Function.Injective (goldblattEmb (L := L)) :=
  fun _ _ h ↦ le_antisymm (goldblattEmb_le_iff.mp h.le) (goldblattEmb_le_iff.mp h.ge)

end Embeddings

/-! ### Relational image calculus, monadic orthoframes, and MacLaren's monadic embedding -/

section RelImage

variable {X : Type*}

/-- Relational forward image $R[A] = \{y \in X \mid \exists x \in A,\; x\,R\,y\}$ of `A : Set X`. -/
def relImage (R : X → X → Prop) (A : Set X) : Set X := {y : X | ∃ x ∈ A, R x y}
/-- Definitional formula for `relImage`. -/
theorem relImage_def (R : X → X → Prop) (A : Set X) :
    relImage R A = {y : X | ∃ x ∈ A, R x y} := rfl
/-- Membership characterization for `relImage R A`. -/
@[simp, grind =] theorem mem_relImage_iff {R : X → X → Prop} {A : Set X} {y : X} :
    y ∈ relImage R A ↔ ∃ x ∈ A, R x y := Iff.rfl
/-- Relational image of the empty set is empty. -/
@[simp] theorem relImage_empty (R : X → X → Prop) : relImage R ∅ = ∅ := by ext y; simp
/-- Relational image of a singleton `{x}` is `{y | R x y}`. -/
theorem relImage_singleton (R : X → X → Prop) (x : X) : relImage R {x} = {y : X | R x y} := by
  ext y; simp
/-- `relImage R` is monotone in its set argument. -/
theorem relImage_mono {R : X → X → Prop} {A B : Set X} (h : A ⊆ B) :
    relImage R A ⊆ relImage R B := fun _ ⟨x, hxA, hxy⟩ ↦ ⟨x, h hxA, hxy⟩
/-- `relImage` is monotone in its relation argument. -/
theorem relImage_mono_rel {R S : X → X → Prop} (hRS : ∀ x y : X, R x y → S x y) (A : Set X) :
    relImage R A ⊆ relImage S A := fun y ⟨x, hxA, hxy⟩ ↦ ⟨x, hxA, hRS x y hxy⟩
/-- `relImage R` distributes over binary unions. -/
theorem relImage_union (R : X → X → Prop) (A B : Set X) :
    relImage R (A ∪ B) = relImage R A ∪ relImage R B := by
  ext y; simp only [mem_relImage_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hxy⟩) (fun h ↦ Or.inr ⟨x, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inl hx, hxy⟩)
      (fun ⟨x, hx, hxy⟩ ↦ ⟨x, Or.inr hx, hxy⟩)⟩
/-- `relImage R` distributes over indexed unions. -/
theorem relImage_iUnion {ι : Sort*} (R : X → X → Prop) (f : ι → Set X) :
    relImage R (⋃ i, f i) = ⋃ i, relImage R (f i) := by
  ext y; simp only [mem_relImage_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hx⟩, hxy⟩ ↦ ⟨i, x, hx, hxy⟩, fun ⟨i, x, hx, hxy⟩ ↦ ⟨x, ⟨i, hx⟩, hxy⟩⟩
/-- `relImage R` distributes over set unions `⋃₀ 𝒜`. -/
theorem relImage_sUnion (R : X → X → Prop) (𝒜 : Set (Set X)) :
    relImage R (⋃₀ 𝒜) = ⋃ A ∈ 𝒜, relImage R A := by
  ext y; simp only [mem_relImage_iff, Set.mem_sUnion, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨A, hA, hx⟩, hxy⟩ ↦ ⟨A, hA, x, hx, hxy⟩,
    fun ⟨A, hA, x, hx, hxy⟩ ↦ ⟨x, ⟨A, hA, hx⟩, hxy⟩⟩
/-- If `R` is reflexive, every subset `A` is contained in `relImage R A`. -/
theorem subset_relImage_of_refl {R : X → X → Prop} (hrefl : ∀ x : X, R x x) (A : Set X) :
    A ⊆ relImage R A := fun x hx ↦ ⟨x, hx, hrefl x⟩
/-- If `R` is transitive, `relImage R (relImage R A) ⊆ relImage R A`. -/
theorem relImage_relImage_subset_of_trans {R : X → X → Prop}
    (htrans : ∀ {x y z : X}, R x y → R y z → R x z) (A : Set X) :
    relImage R (relImage R A) ⊆ relImage R A :=
  fun _ ⟨_, ⟨x, hxA, hxy⟩, hyz⟩ ↦ ⟨x, hxA, htrans hxy hyz⟩

end RelImage

/-- A monadic orthoframe `(X, ⊥, R)` is an orthoframe equipped with a reflexive, transitive binary
relation `rel` satisfying $R[R[\{x\}]^\perp] \subseteq R[\{x\}]^\perp$ for every $x \in X$. -/
class MonadicOrthoframe (X : Type*) extends Orthoframe X where
  /-- The reflexive, transitive binary relation `R` of a monadic orthoframe. -/
  rel : X → X → Prop
  /-- Reflexivity of `rel`: `rel x x`. -/
  rel_refl : ∀ x : X, rel x x
  /-- Transitivity of `rel`: `rel x y → rel y z → rel x z`. -/
  rel_trans : ∀ {x y z : X}, rel x y → rel y z → rel x z
  /-- Relational stability on orthogonal complements of singleton images. -/
  relImage_orthSet_singleton_subset :
    ∀ x : X, relImage rel (orthSet (relImage rel {x})) ⊆ orthSet (relImage rel {x})

export MonadicOrthoframe (rel rel_refl rel_trans relImage_orthSet_singleton_subset)

section MonadicOrthoframeCalculus

variable {X : Type*} [MonadicOrthoframe X]

/-- In a monadic orthoframe, every subset `U` is contained in `relImage rel U`. -/
theorem subset_relImage_rel (U : Set X) : U ⊆ relImage rel U :=
  subset_relImage_of_refl rel_refl U
/-- In a monadic orthoframe, `relImage rel` is idempotent on subsets. -/
@[simp] theorem relImage_rel_idem (U : Set X) : relImage rel (relImage rel U) = relImage rel U :=
  Set.Subset.antisymm (relImage_relImage_subset_of_trans (@MonadicOrthoframe.rel_trans X _) U)
    (subset_relImage_rel _)
/-- For every subset `U` of a monadic orthoframe, $R[R[U]^\perp] \subseteq R[U]^\perp$. -/
theorem relImage_orthSet_relImage_subset (U : Set X) :
    relImage rel (orthSet (relImage rel U)) ⊆ orthSet (relImage rel U) := by
  rintro z ⟨y, hy, hyz⟩ w ⟨x, hxU, hxw⟩
  have hyx : y ∈ orthSet (relImage rel {x}) :=
    orthSet_anti (relImage_mono (Set.singleton_subset_iff.mpr hxU)) hy
  exact relImage_orthSet_singleton_subset x ⟨y, hyx, hyz⟩ w ⟨x, rfl, hxw⟩
/-- Equality form $R[R[U]^\perp] = R[U]^\perp$ in a monadic orthoframe. -/
@[simp] theorem relImage_orthSet_relImage_eq (U : Set X) :
    relImage rel (orthSet (relImage rel U)) = orthSet (relImage rel U) :=
  Set.Subset.antisymm (relImage_orthSet_relImage_subset U) (subset_relImage_rel _)
/-- For every subset `U` of a monadic orthoframe,
$R[R[U]^{\perp\perp}] \subseteq R[U]^{\perp\perp}$. -/
theorem relImage_biorthSet_relImage_subset (U : Set X) :
    relImage rel (biorthSet (relImage rel U)) ⊆ biorthSet (relImage rel U) := by
  let V : Set X := orthSet (relImage rel U)
  have hV : relImage rel V = V := relImage_orthSet_relImage_eq U
  have h := relImage_orthSet_relImage_subset V; rwa [hV] at h
/-- Equality form $R[R[U]^{\perp\perp}] = R[U]^{\perp\perp}$ in a monadic orthoframe. -/
@[simp] theorem relImage_biorthSet_relImage_eq (U : Set X) :
    relImage rel (biorthSet (relImage rel U)) = biorthSet (relImage rel U) :=
  Set.Subset.antisymm (relImage_biorthSet_relImage_subset U) (subset_relImage_rel _)
/-- Bi-orthogonal closure semi-commutation $R[U^{\perp\perp}] \subseteq R[U]^{\perp\perp}$ in a
monadic orthoframe. -/
theorem relImage_biorthSet_subset (U : Set X) :
    relImage rel (biorthSet U) ⊆ biorthSet (relImage rel U) :=
  (relImage_mono (biorthSet_mono (subset_relImage_rel U))).trans
    (relImage_biorthSet_relImage_subset U)

end MonadicOrthoframeCalculus

namespace BiorthClosed

/-- For a monadic orthoframe `X`, its complete ortholattice $\mathcal{B}(X)$ of bi-orthogonally
closed subsets forms a monadic ortholattice under the quantifier $\exists A = R[A]^{\perp\perp}$. -/
instance instMonadicOrtholattice {X : Type*} [MonadicOrthoframe X] :
    MonadicOrtholattice (BiorthClosed X) where
  __ := instOrtholattice
  quant A := mk (biorthSet (relImage rel (A : Set X))) (isBiorthClosed_biorthSet _)
  le_quant A := (subset_relImage_rel (A : Set X)).trans (subset_biorthSet _)
  quant_mono _ _ hAB := biorthSet_mono (relImage_mono hAB)
  quant_idem A := SetLike.coe_injective <| by
    change biorthSet (relImage rel (biorthSet (relImage rel (A : Set X)))) =
      biorthSet (relImage rel (A : Set X))
    rw [relImage_biorthSet_relImage_eq, biorthSet_biorthSet]
  quant_compl_closed {A} hA := SetLike.coe_injective <| by
    have hcoe : biorthSet (relImage rel (A : Set X)) = (A : Set X) := congrArg SetLike.coe hA
    have hrelA : relImage rel (A : Set X) = (A : Set X) :=
      Set.Subset.antisymm ((subset_biorthSet _).trans_eq hcoe) (subset_relImage_rel (A : Set X))
    change biorthSet (relImage rel (orthSet (A : Set X))) = orthSet (A : Set X)
    rw [← hrelA, relImage_orthSet_relImage_eq, biorthSet_orthSet]

/-- Underlying set of `quant A` in `BiorthClosed X` is `biorthSet (relImage rel (A : Set X))`. -/
@[simp, grind =] theorem coe_quant {X : Type*} [MonadicOrthoframe X] (A : BiorthClosed X) :
    ((quant A : BiorthClosed X) : Set X) = biorthSet (relImage rel (A : Set X)) := rfl

end BiorthClosed

namespace MacLarenFrame

/-- For a monadic ortholattice `L`, equipping MacLaren's orthoframe $L^*$ with the relation
$a\,R\,b \iff b \le \exists a$ yields a monadic orthoframe. -/
instance instMonadicOrthoframe {L : Type*} [MonadicOrtholattice L] :
    MonadicOrthoframe (MacLarenFrame L) where
  __ := instOrthoframe
  rel a b := (b : L) ≤ quant (a : L)
  rel_refl a := le_quant (a : L)
  rel_trans {_ _ _} hab hbc := hbc.trans ((quant_mono hab).trans_eq (quant_idem _))
  relImage_orthSet_singleton_subset x := by
    rintro z ⟨y, hy, hyz⟩ w ⟨x', hx', hwx⟩
    rw [Set.mem_singleton_iff] at hx'; rw [hx'] at hwx
    have hqx_ne : quant (x : L) ≠ ⊥ := quant_eq_bot_iff.not.mpr x.coe_ne_bot
    have hqx_le : quant (x : L) ≤ (y : L)ᶜ := hy (mk (quant (x : L)) hqx_ne) ⟨x, rfl, le_rfl⟩
    have hy_le : (y : L) ≤ (quant (x : L))ᶜ := Ortholattice.le_compl_iff_le_compl.mp hqx_le
    have hz_le : (z : L) ≤ (quant (x : L))ᶜ :=
      hyz.trans ((quant_mono hy_le).trans_eq (quant_compl_quant (x : L)))
    exact orth_iff.mpr (hwx.trans (Ortholattice.le_compl_iff_le_compl.mp hz_le))

/-- Definitional formula for `rel` on `MacLarenFrame L`. -/
theorem rel_def {L : Type*} [MonadicOrtholattice L] (a b : MacLarenFrame L) :
    rel a b = ((b : L) ≤ quant (a : L)) := rfl
/-- Characterization of `rel a b` on `MacLarenFrame L` as `(b : L) ≤ quant (a : L)`. -/
@[simp, grind =] theorem rel_iff {L : Type*} [MonadicOrtholattice L] {a b : MacLarenFrame L} :
    rel a b ↔ (b : L) ≤ quant (a : L) := Iff.rfl

end MacLarenFrame

/-- On `MacLarenFrame L` for a monadic ortholattice `L`, the relational image of `macLarenSet a`
equals `macLarenSet (quant a)`. -/
@[simp] theorem relImage_macLarenSet {L : Type*} [MonadicOrtholattice L] (a : L) :
    relImage rel (macLarenSet a) = macLarenSet (quant a) := by
  ext b; simp only [mem_relImage_iff, mem_macLarenSet_iff, MacLarenFrame.rel_iff]
  refine ⟨fun ⟨c, hca, hbc⟩ ↦ hbc.trans (quant_mono hca), fun hbq ↦ ?_⟩
  by_cases ha : a = ⊥
  · subst ha; rw [quant_bot, le_bot_iff] at hbq; exact (b.coe_ne_bot hbq).elim
  · exact ⟨MacLarenFrame.mk a ha, le_rfl, hbq⟩

/-- MacLaren's monadic ortholattice embedding $g : L \to \mathcal{B}(L^*, \perp, R)$. -/
def macLarenMonadicEmb {L : Type*} [MonadicOrtholattice L] :
    MonadicOrtholatticeHom L (BiorthClosed (MacLarenFrame L)) where
  toOrtholatticeHom := macLarenEmb
  map_quant' a := SetLike.coe_injective <| by
    change macLarenSet (quant a) = biorthSet (relImage rel (macLarenSet a))
    rw [relImage_macLarenSet, (isBiorthClosed_macLarenSet (quant a)).biorthSet_eq]

/-- Coercing `macLarenMonadicEmb` to a function yields `macLarenEmb`. -/
@[simp] theorem coe_macLarenMonadicEmb {L : Type*} [MonadicOrtholattice L] :
    (macLarenMonadicEmb : L → BiorthClosed (MacLarenFrame L)) = macLarenEmb := rfl
/-- Underlying `OrtholatticeHom` of `macLarenMonadicEmb` is `macLarenEmb`. -/
@[simp] theorem toOrtholatticeHom_macLarenMonadicEmb {L : Type*} [MonadicOrtholattice L] :
    (macLarenMonadicEmb (L := L)).toOrtholatticeHom = macLarenEmb := rfl
/-- Pointwise evaluation of `macLarenMonadicEmb` agrees with `macLarenEmb`. -/
@[grind =] theorem macLarenMonadicEmb_apply {L : Type*} [MonadicOrtholattice L] (a : L) :
    macLarenMonadicEmb a = macLarenEmb a := rfl
/-- `macLarenMonadicEmb` is an order embedding. -/
@[grind =] theorem macLarenMonadicEmb_le_iff {L : Type*} [MonadicOrtholattice L]
    {a₁ a₂ : L} : macLarenMonadicEmb a₁ ≤ macLarenMonadicEmb a₂ ↔ a₁ ≤ a₂ := macLarenEmb_le_iff
/-- `macLarenMonadicEmb` is injective. -/
theorem macLarenMonadicEmb_injective {L : Type*} [MonadicOrtholattice L] :
    Function.Injective (macLarenMonadicEmb (L := L)) := macLarenEmb_injective

/-- On the concrete witness `BenzeneBoolMOL`, the MacLaren monadic orthoframe relation `rel` is a
non-symmetric preorder (`∃ u v, rel u v ∧ ¬ rel v u`), confirming that `MonadicOrthoframe` strictly
generalizes equivalence-relation Kripke frames. -/
theorem exists_rel_not_symm_macLarenFrame_benzeneBoolMOL :
    ∃ u v : MacLarenFrame BenzeneBoolMOL, rel u v ∧ ¬ rel v u := by
  have ha : BenzeneBoolMOL.mk .a true ≠ ⊥ := fun h ↦ by
    have h1 : BenzeneO6.a = BenzeneO6.bot := congrArg BenzeneBoolMOL.fst h; nomatch h1
  have hb : BenzeneBoolMOL.mk .bot true ≠ ⊥ := fun h ↦ by
    have h2 : true = false := congrArg BenzeneBoolMOL.snd h; nomatch h2
  refine ⟨MacLarenFrame.mk _ ha, MacLarenFrame.mk _ hb, ?_, ?_⟩
  · rw [MacLarenFrame.rel_iff, MacLarenFrame.coe_mk, MacLarenFrame.coe_mk, BenzeneBoolMOL.quant_mk]
    exact ⟨bot_le, le_rfl⟩
  · rw [MacLarenFrame.rel_iff, MacLarenFrame.coe_mk, MacLarenFrame.coe_mk, BenzeneBoolMOL.quant_mk]
    intro h; have h1 : BenzeneO6.a ≤ BenzeneO6.bot := h.1; nomatch h1

end Papers.arxiv_2406_06917

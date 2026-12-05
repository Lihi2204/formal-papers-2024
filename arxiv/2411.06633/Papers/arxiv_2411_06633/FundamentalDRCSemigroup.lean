module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Mathlib.GroupTheory.Congruence.Defs
public import Papers.arxiv_2411_06633.FreeDRCSemigroup

/-!
# Fundamental Projection-Generated DRC-Semigroups

Formalization of Section 8.3 of `DRC.tex`: DRC-congruences `DRCCongruence`,
quotient DRC-semigroups, the first isomorphism theorem `quotKerDRCEquiv`, projection-separating
congruences `IsProjSeparating`, the maximum projection-separating congruence `muCongruence`
($\mu_S$), fundamental DRC-semigroups `IsDRCFundamental`, the characterization of $\mu_S$ via
`thMap`/`deMap` and `vtMap`/`vdMap` (`prop:muS`), the action of projection products on `thMap` and
`deMap` (`lem:Thppp`), the uniqueness theorem `FundDRC P ≃ (muCongruence (FreeDRC P)).Quotient ≃ S`
for projection-generated fundamental DRC-semigroups (`thm:fund`), and a finite non-Ehresmann
witness on `RectBandTwo`.

## Main declarations

- **DRC-congruences and quotients**: `DRCCongruence`, `DRCCongruence.Quotient`,
  `DRCCongruence.toQuotient`, `DRCCongruence.instDRCSemigroupQuotient`,
  `DRCCongruence.mkDRCHom`, `kerDRCCongruence`, `liftDRCHom`, `quotKerDRCEquiv`,
  `quotEquivOfEq`.
- **Maximum projection-separating congruence and fundamentality**: `IsProjSeparating`, `muRel`,
  `muCongruence`, `isProjSeparating_muCongruence`, `le_muCongruence_of_isProjSeparating`,
  `muCongruence_isMaximal_projSeparating`, `IsDRCFundamental`, `isDRCFundamental_quotient_mu`.
- **Characterizations of $\mu_S$ (`prop:muS`)**: `eq_d_r_of_thMap_eq_deMap_eq`,
  `muCongruence_iff_thMap_eq_and_deMap_eq`, `muCongruence_imp_vtMap_heq_and_vdMap_heq`,
  `muCongruence_iff_vtMap_heq_and_vdMap_heq`, `vtPFun`, `vdPFun`,
  `muCongruence_iff_vtPFun_eq_and_vdPFun_eq`, `muCongruence_iff_vtMap_apply_and_vdMap_apply`.
- **Projection products and uniqueness (`lem:Thppp`, `thm:fund`)**: `thMap_foldl_proj`,
  `deMap_foldl_proj`, `isDRCFundamental_fundDRC`, `kerDRCCongruence_freeDRCLift_eq_mu`,
  `freeDRCLift_surjective_of_isProjGenerated`, `drcEquivFreeQuotMu`,
  `kerDRCCongruence_psiDRCHom_eq_mu`, `fundDRCEquivFreeQuotMu`, `drcEquivFundDRC`,
  `existsUnique_drcEquiv_fundDRC`, `exists_drcEquiv_of_isProjGenerated_isDRCFundamental`.
- **Witness on `RectBandTwo`**: `RectBandTwo.isProjGenerated_rectBandTwo`,
  `RectBandTwo.isDRCFundamental_rectBandTwo`, `RectBandTwo.nontrivial_freeDRC_rectBandTwo`,
  `RectBandTwo.nontrivial_fundDRC_rectBandTwo`, `RectBandTwo.drcEquivFundDRCRectBandTwo`,
  `RectBandTwo.exists_nontrivial_fundamental_rectBandTwo`.

## Source correspondence

- `DRC.tex`, Section 8.3 (`\label{subsect:fund}`,
  lines 2719–2832):
  - Lines 2723–2731: `DRCCongruence`, `IsProjSeparating`, `muCongruence` ($\mu_S$),
    `isProjSeparating_muCongruence`, `le_muCongruence_of_isProjSeparating`, `IsDRCFundamental`,
    `isDRCFundamental_quotient_mu`.
  - Lines 2733–2774 (`\label{prop:muS}`, `\eqref{eq:DapDbp3}`, `\eqref{eq:ThaThb}`):
    `eq_d_r_of_thMap_eq_deMap_eq`, `muCongruence_iff_thMap_eq_and_deMap_eq`,
    `muCongruence_iff_vtMap_heq_and_vdMap_heq`, `muCongruence_iff_vtPFun_eq_and_vdPFun_eq`,
    `muCongruence_iff_vtMap_apply_and_vdMap_apply`.
  - Lines 2779–2788: `thMap_foldl_proj`, `deMap_foldl_proj`.
  - Lines 2793–2827: `isDRCFundamental_fundDRC`,
    `kerDRCCongruence_psiDRCHom_eq_mu`, `fundDRCEquivFreeQuotMu`, `drcEquivFundDRC`,
    `existsUnique_drcEquiv_fundDRC`, `exists_drcEquiv_of_isProjGenerated_isDRCFundamental`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open ProjectionAlgebra (th de)

universe u v

/-! ### 1. DRC-congruences, quotients, and first isomorphism theorem (`subsect:fund`) -/

/-- A DRC-congruence on a DRC-semigroup `S`: a semigroup congruence preserving `d` and `r`. -/
structure DRCCongruence (S : Type u) [DRCSemigroup S] extends Con S where
  /-- Compatibility with `d`. -/
  map_d : ∀ {a b : S}, r a b → r (DRCSemigroup.d a) (DRCSemigroup.d b)
  /-- Compatibility with `r`. -/
  map_r : ∀ {a b : S}, r a b → r (DRCSemigroup.r a) (DRCSemigroup.r b)

namespace DRCCongruence

section Basic
variable {S : Type u} [DRCSemigroup S]

/-- Coercion from a DRC-congruence to its underlying binary relation. -/
instance instFunLike : FunLike (DRCCongruence S) S (S → Prop) where
  coe c := c.toCon
  coe_injective c₁ c₂ h := by
    cases c₁ with | mk con₁ _ _ =>
    cases c₂ with | mk con₂ _ _ =>
    have hc : con₁ = con₂ := DFunLike.coe_injective h
    subst hc; rfl

/-- Extensionality for `DRCCongruence`. -/
@[ext] theorem ext {c₁ c₂ : DRCCongruence S} (h : ∀ a b : S, c₁ a b ↔ c₂ a b) : c₁ = c₂ :=
  DFunLike.coe_injective (funext fun a ↦ funext fun b ↦ propext (h a b))

lemma toCon_injective : Function.Injective (DRCCongruence.toCon (S := S)) := fun c₁ c₂ h ↦ by
  cases c₁; cases c₂; cases h; rfl

@[simp] lemma coe_toCon (c : DRCCongruence S) : (c.toCon : S → S → Prop) = c := rfl

protected lemma refl (c : DRCCongruence S) (a : S) : c a a := c.toCon.refl a

protected lemma symm {c : DRCCongruence S} {a b : S} (h : c a b) : c b a := c.toCon.symm h

protected lemma trans {c : DRCCongruence S} {a b d : S} (h₁ : c a b) (h₂ : c b d) : c a d :=
  c.toCon.trans h₁ h₂

protected lemma mul {c : DRCCongruence S} {a b x y : S} (h₁ : c a b) (h₂ : c x y) :
    c (a * x) (b * y) :=
  c.toCon.mul h₁ h₂

protected lemma map_d' {c : DRCCongruence S} {a b : S} (h : c a b) :
    c (DRCSemigroup.d a) (DRCSemigroup.d b) :=
  c.map_d h

protected lemma map_r' {c : DRCCongruence S} {a b : S} (h : c a b) :
    c (DRCSemigroup.r a) (DRCSemigroup.r b) :=
  c.map_r h

/-- Inclusion order on `DRCCongruence S`. -/
instance instLE : LE (DRCCongruence S) where
  le c₁ c₂ := ∀ ⦃a b : S⦄, c₁ a b → c₂ a b

lemma le_def {c₁ c₂ : DRCCongruence S} : c₁ ≤ c₂ ↔ ∀ ⦃a b : S⦄, c₁ a b → c₂ a b := Iff.rfl

/-- Infimum of a set of DRC-congruences on `S`. -/
instance instInfSet : InfSet (DRCCongruence S) where
  sInf s :=
    { r := fun a b ↦ ∀ c ∈ s, c a b
      iseqv := ⟨fun a _ _ ↦ DRCCongruence.refl _ a, fun h c hc ↦ c.symm (h c hc),
        fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩
      mul' := fun h₁ h₂ c hc ↦ c.mul (h₁ c hc) (h₂ c hc)
      map_d := fun h c hc ↦ c.map_d (h c hc)
      map_r := fun h c hc ↦ c.map_r (h c hc) }

/-- Partial order on `DRCCongruence S`. -/
instance instPartialOrder : PartialOrder (DRCCongruence S) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ hab := h₂ (h₁ hab)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Complete lattice structure on `DRCCongruence S`. -/
instance instCompleteLattice : CompleteLattice (DRCCongruence S) where
  __ := completeLatticeOfInf (DRCCongruence S) fun _s ↦
    ⟨fun _c hc _ _ h ↦ h _ hc, fun _c hc _ _ h _c' hc' ↦ hc hc' h⟩
  inf c₁ c₂ :=
    { toCon := c₁.toCon ⊓ c₂.toCon
      map_d := fun h ↦ ⟨c₁.map_d h.1, c₂.map_d h.2⟩
      map_r := fun h ↦ ⟨c₁.map_r h.1, c₂.map_r h.2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ hab := ⟨h₁ hab, h₂ hab⟩
  top :=
    { toCon := ⊤
      map_d := fun _ ↦ trivial
      map_r := fun _ ↦ trivial }
  le_top _ _ _ _ := trivial
  bot :=
    { toCon := ⊥
      map_d := fun h ↦ h ▸ rfl
      map_r := fun h ↦ h ▸ rfl }
  bot_le c _ _ h := h ▸ c.refl _

/-- Default `Inhabited` instance for `DRCCongruence S` given by `⊥`. -/
instance instInhabited : Inhabited (DRCCongruence S) := ⟨⊥⟩

@[simp] lemma bot_apply {a b : S} : (⊥ : DRCCongruence S) a b ↔ a = b := Iff.rfl

@[simp] lemma top_apply {a b : S} : (⊤ : DRCCongruence S) a b ↔ True := Iff.rfl

lemma eq_bot_iff {c : DRCCongruence S} : c = ⊥ ↔ ∀ ⦃a b : S⦄, c a b → a = b :=
  ⟨fun h _ _ hab ↦ by rwa [h] at hab,
   fun h ↦ ext fun _ _ ↦ ⟨fun hab ↦ h hab, fun hab ↦ hab ▸ c.refl _⟩⟩

end Basic

section QuotientAPI
variable {S : Type u} [DRCSemigroup S]

/-- Carrier type of the quotient of a DRC-semigroup `S` by a DRC-congruence `c`. -/
protected def Quotient (c : DRCCongruence S) : Type u := c.toCon.Quotient

/-- Canonical projection `S → c.Quotient`. -/
def toQuotient (c : DRCCongruence S) (a : S) : c.Quotient := (a : c.toCon.Quotient)

/-- Semigroup structure on `c.Quotient`. -/
instance instSemigroupQuotient (c : DRCCongruence S) : Semigroup c.Quotient := c.toCon.semigroup

@[simp] lemma toQuotient_mul (c : DRCCongruence S) (a b : S) :
    toQuotient c (a * b) = toQuotient c a * toQuotient c b := rfl

@[simp] lemma toQuotient_eq_iff (c : DRCCongruence S) {a b : S} :
    toQuotient c a = toQuotient c b ↔ c a b :=
  Con.eq c.toCon

/-- Surjectivity of `DRCCongruence.toQuotient c`. -/
theorem toQuotient_surjective (c : DRCCongruence S) : Function.Surjective (toQuotient c) :=
  Quotient.mk''_surjective

/-- Induced DRC-semigroup structure on `c.Quotient`. -/
instance instDRCSemigroupQuotient (c : DRCCongruence S) : DRCSemigroup c.Quotient where
  d x := Quotient.liftOn' x (fun a ↦ toQuotient c (DRCSemigroup.d a))
    (fun _ _ h ↦ (toQuotient_eq_iff c).mpr (c.map_d h))
  r x := Quotient.liftOn' x (fun a ↦ toQuotient c (DRCSemigroup.r a))
    (fun _ _ h ↦ (toQuotient_eq_iff c).mpr (c.map_r h))
  d_mul x := Quotient.inductionOn' x fun a ↦ congrArg (toQuotient c) (DRCSemigroup.d_mul a)
  mul_r x := Quotient.inductionOn' x fun a ↦ congrArg (toQuotient c) (DRCSemigroup.mul_r a)
  d_mul_eq x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (toQuotient c) (DRCSemigroup.d_mul_eq a b)
  r_mul_eq x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (toQuotient c) (DRCSemigroup.r_mul_eq a b)
  d_mul_sandwich x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (toQuotient c) (DRCSemigroup.d_mul_sandwich a b)
  r_mul_sandwich x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (toQuotient c) (DRCSemigroup.r_mul_sandwich a b)
  r_d x := Quotient.inductionOn' x fun a ↦ congrArg (toQuotient c) (DRCSemigroup.r_d a)
  d_r x := Quotient.inductionOn' x fun a ↦ congrArg (toQuotient c) (DRCSemigroup.d_r a)

@[simp, grind =] lemma toQuotient_d (c : DRCCongruence S) (a : S) :
    toQuotient c (DRCSemigroup.d a) = DRCSemigroup.d (toQuotient c a) := rfl

@[simp, grind =] lemma toQuotient_r (c : DRCCongruence S) (a : S) :
    toQuotient c (DRCSemigroup.r a) = DRCSemigroup.r (toQuotient c a) := rfl

/-- Canonical quotient DRC-morphism `S → c.Quotient`. -/
def mkDRCHom (c : DRCCongruence S) : DRCHom S c.Quotient where
  toFun := toQuotient c
  map_mul _ _ := rfl
  map_d _ := rfl
  map_r _ := rfl

@[simp, grind =] lemma mkDRCHom_apply (c : DRCCongruence S) (a : S) :
    mkDRCHom c a = toQuotient c a := rfl

/-- Surjectivity of `mkDRCHom c`. -/
theorem mkDRCHom_surjective (c : DRCCongruence S) : Function.Surjective (mkDRCHom c) :=
  toQuotient_surjective c

end QuotientAPI
end DRCCongruence

section KernelAndIsomorphism
variable {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]

/-- The kernel DRC-congruence of a DRC-morphism `f : DRCHom S T`. -/
def kerDRCCongruence (f : DRCHom S T) : DRCCongruence S where
  r a b := f a = f b
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' h₁ h₂ := by rw [f.map_mul', h₁, h₂, f.map_mul']
  map_d h := by rw [f.map_d', h, f.map_d']
  map_r h := by rw [f.map_r', h, f.map_r']

@[simp, grind =] lemma kerDRCCongruence_apply (f : DRCHom S T) (a b : S) :
    kerDRCCongruence f a b ↔ f a = f b := Iff.rfl

/-- Factor a DRC-morphism `f : DRCHom S T` through `c.Quotient` when `c ≤ kerDRCCongruence f`. -/
def liftDRCHom (c : DRCCongruence S) (f : DRCHom S T) (hc : c ≤ kerDRCCongruence f) :
    DRCHom c.Quotient T where
  toFun x := Quotient.liftOn' x f (fun _ _ h ↦ hc h)
  map_mul x y := Quotient.inductionOn₂' x y fun a b ↦ f.map_mul' a b
  map_d x := Quotient.inductionOn' x fun a ↦ f.map_d' a
  map_r x := Quotient.inductionOn' x fun a ↦ f.map_r' a

@[simp, grind =] lemma liftDRCHom_toQuotient (c : DRCCongruence S) (f : DRCHom S T)
    (hc : c ≤ kerDRCCongruence f) (a : S) :
    liftDRCHom c f hc (DRCCongruence.toQuotient c a) = f a := rfl

/-- First isomorphism theorem for DRC-semigroups: any surjective DRC-morphism `f : DRCHom S T`
induces a DRC-isomorphism `(kerDRCCongruence f).Quotient ≃ T`. -/
noncomputable def quotKerDRCEquiv (f : DRCHom S T) (hf : Function.Surjective f) :
    DRCEquiv (kerDRCCongruence f).Quotient T :=
  let liftHom := liftDRCHom (kerDRCCongruence f) f (le_refl _)
  { toEquiv := Equiv.ofBijective liftHom
      ⟨fun x y h ↦ Quotient.inductionOn₂' x y
        (fun _ _ hab ↦ (DRCCongruence.toQuotient_eq_iff (kerDRCCongruence f)).mpr hab) h,
       fun t ↦ let ⟨a, ha⟩ := hf t; ⟨DRCCongruence.toQuotient (kerDRCCongruence f) a, ha⟩⟩
    map_mul' := liftHom.map_mul'
    map_d' := liftHom.map_d'
    map_r' := liftHom.map_r' }

@[simp, grind =] lemma quotKerDRCEquiv_toQuotient (f : DRCHom S T) (hf : Function.Surjective f)
    (a : S) :
    quotKerDRCEquiv f hf (DRCCongruence.toQuotient (kerDRCCongruence f) a) = f a := rfl

/-- Canonical DRC-isomorphism between quotients by equal DRC-congruences. -/
def quotEquivOfEq {c₁ c₂ : DRCCongruence S} (h : c₁ = c₂) :
    DRCEquiv c₁.Quotient c₂.Quotient where
  toFun := liftDRCHom c₁ (DRCCongruence.mkDRCHom c₂) (fun a b hab ↦ by
    rw [kerDRCCongruence_apply, DRCCongruence.mkDRCHom_apply, DRCCongruence.mkDRCHom_apply,
      DRCCongruence.toQuotient_eq_iff, ← h]
    exact hab)
  invFun := liftDRCHom c₂ (DRCCongruence.mkDRCHom c₁) (fun a b hab ↦ by
    rw [kerDRCCongruence_apply, DRCCongruence.mkDRCHom_apply, DRCCongruence.mkDRCHom_apply,
      DRCCongruence.toQuotient_eq_iff, h]
    exact hab)
  left_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  right_inv y := Quotient.inductionOn' y fun _ ↦ rfl
  map_mul' x y := Quotient.inductionOn₂' x y fun _ _ ↦ rfl
  map_d' x := Quotient.inductionOn' x fun _ ↦ rfl
  map_r' x := Quotient.inductionOn' x fun _ ↦ rfl

@[simp, grind =] lemma quotEquivOfEq_toQuotient {c₁ c₂ : DRCCongruence S} (h : c₁ = c₂) (a : S) :
    quotEquivOfEq h (DRCCongruence.toQuotient c₁ a) = DRCCongruence.toQuotient c₂ a := rfl

end KernelAndIsomorphism

/-! ### 2. Projection-separating congruences, $\mu_S$, and fundamental DRC-semigroups -/

section FundamentalDefs

/-- A DRC-congruence `c` on `S` is projection-separating if `c p q → p = q` for all projections
`p, q ∈ projSet S`. -/
def IsProjSeparating {S : Type u} [DRCSemigroup S] (c : DRCCongruence S) : Prop :=
  ∀ ⦃p q : S⦄, p ∈ projSet S → q ∈ projSet S → c p q → p = q

lemma isProjSeparating_def {S : Type u} [DRCSemigroup S] (c : DRCCongruence S) :
    IsProjSeparating c = (∀ ⦃p q : S⦄, p ∈ projSet S → q ∈ projSet S → c p q → p = q) := rfl

@[simp] lemma isProjSeparating_iff {S : Type u} [DRCSemigroup S] {c : DRCCongruence S} :
    IsProjSeparating c ↔ ∀ ⦃p q : S⦄, p ∈ projSet S → q ∈ projSet S → c p q → p = q := Iff.rfl

/-- Explicit relation defining the maximum projection-separating DRC-congruence $\mu_S$:
$D(a) = D(b)$, $R(a) = R(b)$, and $D(ap) = D(bp)$, $R(pa) = R(pb)$ for all projections
$p \in \mathbf{P}(S)$. -/
def muRel (S : Type u) [DRCSemigroup S] (a b : S) : Prop :=
  DRCSemigroup.d a = DRCSemigroup.d b ∧ DRCSemigroup.r a = DRCSemigroup.r b ∧
    ∀ p : Proj S, DRCSemigroup.d (a * p.1) = DRCSemigroup.d (b * p.1) ∧
      DRCSemigroup.r (p.1 * a) = DRCSemigroup.r (p.1 * b)

lemma muRel_def {S : Type u} [DRCSemigroup S] (a b : S) :
    muRel S a b = (DRCSemigroup.d a = DRCSemigroup.d b ∧ DRCSemigroup.r a = DRCSemigroup.r b ∧
      ∀ p : Proj S, DRCSemigroup.d (a * p.1) = DRCSemigroup.d (b * p.1) ∧
        DRCSemigroup.r (p.1 * a) = DRCSemigroup.r (p.1 * b)) := rfl

/-- The maximum projection-separating congruence $\mu_S$ on a DRC-semigroup `S`. -/
def muCongruence (S : Type u) [DRCSemigroup S] : DRCCongruence S where
  r := muRel S
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩,
     fun h ↦ ⟨h.1.symm, h.2.1.symm, fun p ↦ ⟨(h.2.2 p).1.symm, (h.2.2 p).2.symm⟩⟩,
     fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1,
       fun p ↦ ⟨(h₁.2.2 p).1.trans (h₂.2.2 p).1, (h₁.2.2 p).2.trans (h₂.2.2 p).2⟩⟩⟩
  mul' {a b c e} h₁ h₂ := by
    refine ⟨?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩
    · calc DRCSemigroup.d (a * c)
          = DRCSemigroup.d (a * DRCSemigroup.d c) := DRCSemigroup.d_mul_eq a c
        _ = DRCSemigroup.d (b * DRCSemigroup.d c) := (h₁.2.2 ⟨DRCSemigroup.d c, d_mem_projSet c⟩).1
        _ = DRCSemigroup.d (b * DRCSemigroup.d e) := by rw [h₂.1]
        _ = DRCSemigroup.d (b * e) := (DRCSemigroup.d_mul_eq b e).symm
    · calc DRCSemigroup.r (a * c)
          = DRCSemigroup.r (DRCSemigroup.r a * c) := DRCSemigroup.r_mul_eq a c
        _ = DRCSemigroup.r (DRCSemigroup.r b * c) := by rw [h₁.2.1]
        _ = DRCSemigroup.r (DRCSemigroup.r b * e) := (h₂.2.2 ⟨DRCSemigroup.r b, r_mem_projSet b⟩).2
        _ = DRCSemigroup.r (b * e) := (DRCSemigroup.r_mul_eq b e).symm
    · calc DRCSemigroup.d (a * c * p.1)
          = DRCSemigroup.d (a * (c * p.1)) := by rw [mul_assoc]
        _ = DRCSemigroup.d (a * DRCSemigroup.d (c * p.1)) := DRCSemigroup.d_mul_eq a (c * p.1)
        _ = DRCSemigroup.d (b * DRCSemigroup.d (c * p.1)) :=
            (h₁.2.2 ⟨DRCSemigroup.d (c * p.1), d_mem_projSet _⟩).1
        _ = DRCSemigroup.d (b * DRCSemigroup.d (e * p.1)) := by rw [(h₂.2.2 p).1]
        _ = DRCSemigroup.d (b * (e * p.1)) := (DRCSemigroup.d_mul_eq b (e * p.1)).symm
        _ = DRCSemigroup.d (b * e * p.1) := by rw [mul_assoc]
    · calc DRCSemigroup.r (p.1 * (a * c))
          = DRCSemigroup.r (p.1 * a * c) := by rw [mul_assoc]
        _ = DRCSemigroup.r (DRCSemigroup.r (p.1 * a) * c) := DRCSemigroup.r_mul_eq (p.1 * a) c
        _ = DRCSemigroup.r (DRCSemigroup.r (p.1 * a) * e) :=
            (h₂.2.2 ⟨DRCSemigroup.r (p.1 * a), r_mem_projSet _⟩).2
        _ = DRCSemigroup.r (DRCSemigroup.r (p.1 * b) * e) := by rw [(h₁.2.2 p).2]
        _ = DRCSemigroup.r (p.1 * b * e) := (DRCSemigroup.r_mul_eq (p.1 * b) e).symm
        _ = DRCSemigroup.r (p.1 * (b * e)) := by rw [mul_assoc]
  map_d h := by rw [h.1]; exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  map_r h := by rw [h.2.1]; exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

lemma muCongruence_iff {S : Type u} [DRCSemigroup S] (a b : S) :
    muCongruence S a b ↔
      DRCSemigroup.d a = DRCSemigroup.d b ∧ DRCSemigroup.r a = DRCSemigroup.r b ∧
        ∀ p : Proj S, DRCSemigroup.d (a * p.1) = DRCSemigroup.d (b * p.1) ∧
          DRCSemigroup.r (p.1 * a) = DRCSemigroup.r (p.1 * b) := Iff.rfl

/-- `muCongruence S` is projection-separating. -/
theorem isProjSeparating_muCongruence (S : Type u) [DRCSemigroup S] :
    IsProjSeparating (muCongruence S) := fun p q hp hq h ↦ by
  calc p = DRCSemigroup.d p := hp.symm
    _ = DRCSemigroup.d q := h.1
    _ = q := hq

/-- Every projection-separating DRC-congruence is contained in `muCongruence S`. -/
theorem le_muCongruence_of_isProjSeparating {S : Type u} [DRCSemigroup S]
    {c : DRCCongruence S} (hc : IsProjSeparating c) : c ≤ muCongruence S := by
  intro a b hab
  refine ⟨hc (d_mem_projSet a) (d_mem_projSet b) (c.map_d hab),
    hc (r_mem_projSet a) (r_mem_projSet b) (c.map_r hab), fun p ↦ ⟨?_, ?_⟩⟩
  · exact hc (d_mem_projSet _) (d_mem_projSet _) (c.map_d (c.mul hab (c.refl p.1)))
  · exact hc (r_mem_projSet _) (r_mem_projSet _) (c.map_r (c.mul (c.refl p.1) hab))

/-- `muCongruence S` is the maximum projection-separating DRC-congruence on `S`. -/
theorem muCongruence_isMaximal_projSeparating (S : Type u) [DRCSemigroup S] :
    IsProjSeparating (muCongruence S) ∧
      ∀ c : DRCCongruence S, IsProjSeparating c → c ≤ muCongruence S :=
  ⟨isProjSeparating_muCongruence S, fun _ hc ↦ le_muCongruence_of_isProjSeparating hc⟩

/-- A DRC-semigroup `S` is (DRC-)fundamental if `muCongruence S = ⊥`. -/
def IsDRCFundamental (S : Type u) [DRCSemigroup S] : Prop :=
  muCongruence S = ⊥

lemma isDRCFundamental_def (S : Type u) [DRCSemigroup S] :
    IsDRCFundamental S = (muCongruence S = ⊥) := rfl

@[simp] lemma isDRCFundamental_iff {S : Type u} [DRCSemigroup S] :
    IsDRCFundamental S ↔ muCongruence S = ⊥ := Iff.rfl

lemma isDRCFundamental_iff_forall {S : Type u} [DRCSemigroup S] :
    IsDRCFundamental S ↔ ∀ ⦃a b : S⦄, muCongruence S a b → a = b :=
  DRCCongruence.eq_bot_iff

/-- For every DRC-semigroup `S`, the quotient `S / μ_S` is fundamental. -/
theorem isDRCFundamental_quotient_mu (S : Type u) [DRCSemigroup S] :
    IsDRCFundamental (muCongruence S).Quotient := by
  rw [isDRCFundamental_iff_forall]
  intro x y
  refine Quotient.inductionOn₂' x y fun a b hxy ↦ ?_
  have hsep := isProjSeparating_muCongruence S
  refine (DRCCongruence.toQuotient_eq_iff (muCongruence S)).mpr ⟨?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · exact hsep (d_mem_projSet a) (d_mem_projSet b)
      ((DRCCongruence.toQuotient_eq_iff (muCongruence S)).mp hxy.1)
  · exact hsep (r_mem_projSet a) (r_mem_projSet b)
      ((DRCCongruence.toQuotient_eq_iff (muCongruence S)).mp hxy.2.1)
  · let q : Proj (muCongruence S).Quotient :=
      ⟨DRCCongruence.toQuotient (muCongruence S) p.1, by rw [← DRCCongruence.toQuotient_d, p.2]⟩
    exact hsep (d_mem_projSet _) (d_mem_projSet _)
      ((DRCCongruence.toQuotient_eq_iff (muCongruence S)).mp (hxy.2.2 q).1)
  · let q : Proj (muCongruence S).Quotient :=
      ⟨DRCCongruence.toQuotient (muCongruence S) p.1, by rw [← DRCCongruence.toQuotient_d, p.2]⟩
    exact hsep (r_mem_projSet _) (r_mem_projSet _)
      ((DRCCongruence.toQuotient_eq_iff (muCongruence S)).mp (hxy.2.2 q).2)

end FundamentalDefs

/-! ### 3. Characterizations of $\mu_S$ (`prop:muS`) -/

section PropMuS
variable {S : Type u} [DRCSemigroup S]

/-- Equal `thMap` and `deMap` imply equal `d` and `r`. -/
theorem eq_d_r_of_thMap_eq_deMap_eq {a b : S}
    (hth : @thMap S (drcWeakProjCat S) a = @thMap S (drcWeakProjCat S) b)
    (hde : @deMap S (drcWeakProjCat S) a = @deMap S (drcWeakProjCat S) b) :
    DRCSemigroup.d a = DRCSemigroup.d b ∧ DRCSemigroup.r a = DRCSemigroup.r b := by
  let _ := drcWeakProjCat S
  have hdom_le : ∀ x y : S, @deMap S (drcWeakProjCat S) x = @deMap S (drcWeakProjCat S) y →
      SmallAlgCat.domObj x ≤ SmallAlgCat.domObj y := fun x y hxy ↦ by
    have hx : deMap x (SmallAlgCat.ranObj x) = SmallAlgCat.domObj x :=
      SmallAlgCat.Obj.ext (by
        rw [drcWeakProjCat_deMap_val, SmallAlgCat.ranObj_val, catOfDRC_ran, DRCSemigroup.mul_r,
          SmallAlgCat.domObj_val, catOfDRC_dom])
    rw [← hx, hxy]; exact deMap_le_domObj y (SmallAlgCat.ranObj x)
  have hran_le : ∀ x y : S, @thMap S (drcWeakProjCat S) x = @thMap S (drcWeakProjCat S) y →
      SmallAlgCat.ranObj x ≤ SmallAlgCat.ranObj y := fun x y hxy ↦ by
    have hx : thMap x (SmallAlgCat.domObj x) = SmallAlgCat.ranObj x :=
      SmallAlgCat.Obj.ext (by
        rw [drcWeakProjCat_thMap_val, SmallAlgCat.domObj_val, catOfDRC_dom, DRCSemigroup.d_mul,
          SmallAlgCat.ranObj_val, catOfDRC_ran])
    rw [← hx, hxy]; exact thMap_le_ranObj y (SmallAlgCat.domObj x)
  exact ⟨congrArg Subtype.val (le_antisymm (hdom_le a b hde) (hdom_le b a hde.symm)),
    congrArg Subtype.val (le_antisymm (hran_le a b hth) (hran_le b a hth.symm))⟩

/-- Characterization of `muCongruence S` via totalized maps:
$(a, b) \in \mu_S \iff \Theta_a = \Theta_b \text{ and } \Delta_a = \Delta_b$. -/
theorem muCongruence_iff_thMap_eq_and_deMap_eq (a b : S) :
    muCongruence S a b ↔
      @thMap S (drcWeakProjCat S) a = @thMap S (drcWeakProjCat S) b ∧
        @deMap S (drcWeakProjCat S) a = @deMap S (drcWeakProjCat S) b := by
  let _ := drcWeakProjCat S
  constructor
  · intro h
    refine ⟨funext fun p ↦ Proj.ext ?_, funext fun q ↦ Proj.ext ?_⟩
    · rw [drcWeakProjCat_thMap_val, drcWeakProjCat_thMap_val]; exact (h.2.2 p).2
    · rw [drcWeakProjCat_deMap_val, drcWeakProjCat_deMap_val]; exact (h.2.2 q).1
  · rintro ⟨hth, hde⟩
    obtain ⟨hd, hr⟩ := eq_d_r_of_thMap_eq_deMap_eq hth hde
    refine ⟨hd, hr, fun p ↦ ⟨?_, ?_⟩⟩
    · rw [← drcWeakProjCat_deMap_val a p, ← drcWeakProjCat_deMap_val b p, hde]
    · rw [← drcWeakProjCat_thMap_val a p, ← drcWeakProjCat_thMap_val b p, hth]

private lemma heq_fun_of_iic {α : Type u} [Preorder α] {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : Set.Iic x₁ → Set.Iic y₁) (g : Set.Iic x₂ → Set.Iic y₂)
    (h : ∀ (p : α) (h₁ : p ≤ x₁) (h₂ : p ≤ x₂), (f ⟨p, h₁⟩).1 = (g ⟨p, h₂⟩).1) :
    HEq f g := by
  subst hx hy
  exact heq_of_eq (funext fun ⟨p, hp⟩ ↦ Subtype.ext (h p hp hp))

private lemma iic_apply_val_of_heq {α : Type u} [Preorder α] {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) {f : Set.Iic x₁ → Set.Iic y₁} {g : Set.Iic x₂ → Set.Iic y₂}
    (h : HEq f g) (p : α) (h₁ : p ≤ x₁) (h₂ : p ≤ x₂) :
    (f ⟨p, h₁⟩).1 = (g ⟨p, h₂⟩).1 := by
  subst hx hy; cases eq_of_heq h; rfl

/-- Elements related by `muCongruence S` have heterogeneously equal `vtMap` and `vdMap`. -/
theorem muCongruence_imp_vtMap_heq_and_vdMap_heq {a b : S} (h : muCongruence S a b) :
    HEq (@vtMap S (catOfDRC S) a) (@vtMap S (catOfDRC S) b) ∧
      HEq (@vdMap S (catOfDRC S) a) (@vdMap S (catOfDRC S) b) := by
  let _ := drcWeakProjCat S
  obtain ⟨hth, hde⟩ := (muCongruence_iff_thMap_eq_and_deMap_eq a b).mp h
  have hd : SmallAlgCat.domObj a = SmallAlgCat.domObj b := SmallAlgCat.Obj.ext h.1
  have hr : SmallAlgCat.ranObj a = SmallAlgCat.ranObj b := SmallAlgCat.Obj.ext h.2.1
  refine ⟨heq_fun_of_iic hd hr (vtMap a) (vtMap b) fun p ha hb ↦ ?_,
    heq_fun_of_iic hr hd (vdMap a) (vdMap b) fun q ha hb ↦ ?_⟩
  · rw [vtMap_val_eq_thMap a ⟨p, ha⟩, vtMap_val_eq_thMap b ⟨p, hb⟩, hth]
  · rw [vdMap_val_eq_deMap a ⟨q, ha⟩, vdMap_val_eq_deMap b ⟨q, hb⟩, hde]

/-- Characterization of `muCongruence S` in `HEq` form via `vtMap` and `vdMap` together with
matching domain and range projections. -/
theorem muCongruence_iff_vtMap_heq_and_vdMap_heq (a b : S) :
    muCongruence S a b ↔
      DRCSemigroup.d a = DRCSemigroup.d b ∧ DRCSemigroup.r a = DRCSemigroup.r b ∧
        HEq (@vtMap S (catOfDRC S) a) (@vtMap S (catOfDRC S) b) ∧
          HEq (@vdMap S (catOfDRC S) a) (@vdMap S (catOfDRC S) b) := by
  let _ := drcWeakProjCat S
  constructor
  · intro h
    obtain ⟨hvt, hvd⟩ := muCongruence_imp_vtMap_heq_and_vdMap_heq h
    exact ⟨h.1, h.2.1, hvt, hvd⟩
  · rintro ⟨hd, hr, hvt, hvd⟩
    rw [muCongruence_iff_thMap_eq_and_deMap_eq]
    have hdom : SmallAlgCat.domObj a = SmallAlgCat.domObj b := SmallAlgCat.Obj.ext hd
    have hran : SmallAlgCat.ranObj a = SmallAlgCat.ranObj b := SmallAlgCat.Obj.ext hr
    refine ⟨funext fun p ↦ ?_, funext fun q ↦ ?_⟩
    · rw [thMap_def, thMap_def]
      have ha : th (SmallAlgCat.domObj a) p ≤ SmallAlgCat.domObj a :=
        (WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _)
      have hb : th (SmallAlgCat.domObj a) p ≤ SmallAlgCat.domObj b :=
        hdom ▸ ha
      have hheq := iic_apply_val_of_heq hdom hran hvt (th (SmallAlgCat.domObj a) p) ha hb
      refine hheq.trans (congrArg (fun z ↦ (vtMap b z).1) (Subtype.ext ?_))
      dsimp only; rw [hdom]
    · rw [deMap_def, deMap_def]
      have ha : de (SmallAlgCat.ranObj a) q ≤ SmallAlgCat.ranObj a :=
        (WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _)
      have hb : de (SmallAlgCat.ranObj a) q ≤ SmallAlgCat.ranObj b :=
        hran ▸ ha
      have hheq := iic_apply_val_of_heq hran hdom hvd (de (SmallAlgCat.ranObj a) q) ha hb
      refine hheq.trans (congrArg (fun z ↦ (vdMap b z).1) (Subtype.ext ?_))
      dsimp only; rw [hran]

/-- Partial-function view of $\vartheta_a : \mathbf{d}(a)^\downarrow \to \mathbf{r}(a)^\downarrow$
as a partial map `SmallAlgCat.Obj C →. SmallAlgCat.Obj C`. -/
noncomputable def vtPFun {C : Type u} [BiorderedCat C] (a : C) :
    SmallAlgCat.Obj C →. SmallAlgCat.Obj C :=
  fun p ↦ ⟨p ≤ SmallAlgCat.domObj a, fun hp ↦ (vtMap a ⟨p, hp⟩).1⟩

/-- Partial-function view of $\delta_a : \mathbf{r}(a)^\downarrow \to \mathbf{d}(a)^\downarrow$
as a partial map `SmallAlgCat.Obj C →. SmallAlgCat.Obj C`. -/
noncomputable def vdPFun {C : Type u} [BiorderedCat C] (a : C) :
    SmallAlgCat.Obj C →. SmallAlgCat.Obj C :=
  fun q ↦ ⟨q ≤ SmallAlgCat.ranObj a, fun hq ↦ (vdMap a ⟨q, hq⟩).1⟩

@[simp] lemma vtPFun_dom {C : Type u} [BiorderedCat C] (a : C) :
    (vtPFun a).Dom = Set.Iic (SmallAlgCat.domObj a) := rfl

@[simp] lemma vdPFun_dom {C : Type u} [BiorderedCat C] (a : C) :
    (vdPFun a).Dom = Set.Iic (SmallAlgCat.ranObj a) := rfl

private lemma iic_eq_of_eq_set {α : Type u} [PartialOrder α] {x y : α}
    (h : Set.Iic x = Set.Iic y) : x = y :=
  le_antisymm ((Set.ext_iff.mp h x).mp (Set.mem_Iic.mpr le_rfl))
    ((Set.ext_iff.mp h y).mpr (Set.mem_Iic.mpr le_rfl))

/-- `HEq`-free characterization of `muCongruence S` via equality of partial functions
$\vartheta_a = \vartheta_b$ and $\delta_a = \delta_b$. -/
theorem muCongruence_iff_vtPFun_eq_and_vdPFun_eq (a b : S) :
    muCongruence S a b ↔
      @vtPFun S (catOfDRC S) a = @vtPFun S (catOfDRC S) b ∧
        @vdPFun S (catOfDRC S) a = @vdPFun S (catOfDRC S) b := by
  let _ := drcWeakProjCat S
  constructor
  · intro h
    obtain ⟨hth, hde⟩ := (muCongruence_iff_thMap_eq_and_deMap_eq a b).mp h
    have hd : SmallAlgCat.domObj a = SmallAlgCat.domObj b := SmallAlgCat.Obj.ext h.1
    have hr : SmallAlgCat.ranObj a = SmallAlgCat.ranObj b := SmallAlgCat.Obj.ext h.2.1
    refine ⟨PFun.ext' (fun p ↦ by rw [vtPFun_dom, vtPFun_dom, hd]) (fun p ha hb ↦ ?_),
      PFun.ext' (fun q ↦ by rw [vdPFun_dom, vdPFun_dom, hr]) (fun q ha hb ↦ ?_)⟩
    · change (vtMap a ⟨p, ha⟩).1 = (vtMap b ⟨p, hb⟩).1
      rw [vtMap_val_eq_thMap a ⟨p, ha⟩, vtMap_val_eq_thMap b ⟨p, hb⟩, hth]
    · change (vdMap a ⟨q, ha⟩).1 = (vdMap b ⟨q, hb⟩).1
      rw [vdMap_val_eq_deMap a ⟨q, ha⟩, vdMap_val_eq_deMap b ⟨q, hb⟩, hde]
  · rintro ⟨hvt, hvd⟩
    have hd : SmallAlgCat.domObj a = SmallAlgCat.domObj b := iic_eq_of_eq_set <| by
      rw [← vtPFun_dom a, ← vtPFun_dom b, hvt]
    have hr : SmallAlgCat.ranObj a = SmallAlgCat.ranObj b := iic_eq_of_eq_set <| by
      rw [← vdPFun_dom a, ← vdPFun_dom b, hvd]
    rw [muCongruence_iff_thMap_eq_and_deMap_eq]
    refine ⟨funext fun p ↦ ?_, funext fun q ↦ ?_⟩
    · rw [thMap_def, thMap_def]
      have ha : th (SmallAlgCat.domObj a) p ≤ SmallAlgCat.domObj a :=
        (WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE _ _)
      have hmem : (vtMap a ⟨th (SmallAlgCat.domObj a) p, ha⟩).1 ∈
          vtPFun a (th (SmallAlgCat.domObj a) p) := ⟨ha, rfl⟩
      rw [congrFun hvt] at hmem
      rcases hmem with ⟨_, hmem⟩
      refine hmem.symm.trans (congrArg (fun z ↦ (vtMap b z).1) (Subtype.ext ?_))
      dsimp only; rw [hd]
    · rw [deMap_def, deMap_def]
      have ha : de (SmallAlgCat.ranObj a) q ≤ SmallAlgCat.ranObj a :=
        (WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE _ _)
      have hmem : (vdMap a ⟨de (SmallAlgCat.ranObj a) q, ha⟩).1 ∈
          vdPFun a (de (SmallAlgCat.ranObj a) q) := ⟨ha, rfl⟩
      rw [congrFun hvd] at hmem
      rcases hmem with ⟨_, hmem⟩
      refine hmem.symm.trans (congrArg (fun z ↦ (vdMap b z).1) (Subtype.ext ?_))
      dsimp only; rw [hr]

/-- Pointwise `HEq`-free characterization of `muCongruence S` via `vtMap` and `vdMap`. -/
theorem muCongruence_iff_vtMap_apply_and_vdMap_apply (a b : S) :
    let _ := catOfDRC S
    muCongruence S a b ↔
      (DRCSemigroup.d a = DRCSemigroup.d b ∧ DRCSemigroup.r a = DRCSemigroup.r b) ∧
        (∀ (p : Proj S) (ha : p ≤ SmallAlgCat.domObj a) (hb : p ≤ SmallAlgCat.domObj b),
          (vtMap a ⟨p, ha⟩).1 = (vtMap b ⟨p, hb⟩).1) ∧
        (∀ (q : Proj S) (ha : q ≤ SmallAlgCat.ranObj a) (hb : q ≤ SmallAlgCat.ranObj b),
          (vdMap a ⟨q, ha⟩).1 = (vdMap b ⟨q, hb⟩).1) := by
  let _ := drcWeakProjCat S
  rw [muCongruence_iff_vtPFun_eq_and_vdPFun_eq]
  constructor
  · rintro ⟨hvt, hvd⟩
    have hd : SmallAlgCat.domObj a = SmallAlgCat.domObj b := iic_eq_of_eq_set <| by
      rw [← vtPFun_dom a, ← vtPFun_dom b, hvt]
    have hr : SmallAlgCat.ranObj a = SmallAlgCat.ranObj b := iic_eq_of_eq_set <| by
      rw [← vdPFun_dom a, ← vdPFun_dom b, hvd]
    refine ⟨⟨congrArg Subtype.val hd, congrArg Subtype.val hr⟩, fun p ha hb ↦ ?_, fun q ha hb ↦ ?_⟩
    · have hmem : (vtMap a ⟨p, ha⟩).1 ∈ vtPFun a p := ⟨ha, rfl⟩
      rw [congrFun hvt] at hmem
      rcases hmem with ⟨_, hmem⟩
      exact hmem.symm
    · have hmem : (vdMap a ⟨q, ha⟩).1 ∈ vdPFun a q := ⟨ha, rfl⟩
      rw [congrFun hvd] at hmem
      rcases hmem with ⟨_, hmem⟩
      exact hmem.symm
  · rintro ⟨⟨hd0, hr0⟩, hvt, hvd⟩
    have hd : SmallAlgCat.domObj a = SmallAlgCat.domObj b := SmallAlgCat.Obj.ext hd0
    have hr : SmallAlgCat.ranObj a = SmallAlgCat.ranObj b := SmallAlgCat.Obj.ext hr0
    refine ⟨PFun.ext' (fun _ ↦ by rw [vtPFun_dom, vtPFun_dom, hd]) fun p ha hb ↦ hvt p ha hb,
      PFun.ext' (fun _ ↦ by rw [vdPFun_dom, vdPFun_dom, hr]) fun q ha hb ↦ hvd q ha hb⟩

end PropMuS

/-! ### 4. Projection products (`lem:Thppp`) and uniqueness theorem (`thm:fund`) -/

section FundamentalTheorem

private lemma foldl_mul_proj_shift_aux {S : Type u} [DRCSemigroup S] (a z : S)
    (ps : List (Proj S)) :
    a * ps.foldl (fun x (q : Proj S) ↦ x * q.1) z =
      ps.foldl (fun x (q : Proj S) ↦ x * q.1) (a * z) := by
  induction ps generalizing z with
  | nil => rfl
  | cons q ps ih => simp only [List.foldl_cons, mul_assoc]; exact ih (z * q.1)

private lemma pathDelta_append_singleton {P : Type u} [ProjectionAlgebra P]
    (p₁ : P) (ps : List P) (t : P) :
    pathDelta p₁ (ps ++ [t]) = deChain (p₁ :: ps) t := by
  induction ps generalizing p₁ with
  | nil => rfl
  | cons p₂ ps ih => rw [List.cons_append, pathDelta_cons, ih p₂]; rfl

/-- Totalized right action of a product of projections:
$\Theta_{p_1 \cdots p_k} = \theta_{p_1} \cdots \theta_{p_k}$. -/
theorem thMap_foldl_proj {S : Type u} [DRCSemigroup S] (p₁ : Proj S) (ps : List (Proj S)) :
    @thMap S (drcWeakProjCat S) (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) =
      @thChain (Proj S) (drcProjAlg S) (p₁ :: ps) := by
  let _ := drcWeakProjCat S
  funext t; apply Proj.ext
  rw [drcWeakProjCat_thMap_val, foldl_mul_proj_shift_aux t.1 p₁.1 ps, ← List.foldl_cons,
    r_foldl_proj t (p₁ :: ps)]
  rfl

/-- Totalized opposite action of a product of projections:
$\Delta_{p_1 \cdots p_k} = \delta_{p_k} \cdots \delta_{p_1}$. -/
theorem deMap_foldl_proj {S : Type u} [DRCSemigroup S] (p₁ : Proj S) (ps : List (Proj S)) :
    @deMap S (drcWeakProjCat S) (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) =
      @deChain (Proj S) (drcProjAlg S) (p₁ :: ps) := by
  let _ := drcWeakProjCat S
  funext t; apply Proj.ext
  have hmul : ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1 * t.1 =
      (ps ++ [t]).foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1 := by
    rw [List.foldl_append]; rfl
  rw [drcWeakProjCat_deMap_val, hmul, d_foldl_proj p₁ (ps ++ [t]), pathDelta_append_singleton]

private lemma paEquiv_map_thChain {P : Type u} {Q : Type v} [ProjectionAlgebra P]
    [ProjectionAlgebra Q] (φ : PAEquiv P Q) (ps : List P) (t : P) :
    φ (thChain ps t) = thChain (ps.map φ) (φ t) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, thChain_cons]
    rw [ih (th p t), ← φ.toPAHom_apply, φ.toPAHom.map_th', φ.toPAHom_apply, φ.toPAHom_apply]

private lemma paEquiv_map_deChain {P : Type u} {Q : Type v} [ProjectionAlgebra P]
    [ProjectionAlgebra Q] (φ : PAEquiv P Q) (ps : List P) (t : P) :
    φ (deChain ps t) = deChain (ps.map φ) (φ t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, deChain_cons]
    rw [← φ.toPAHom_apply, φ.toPAHom.map_de', φ.toPAHom_apply, φ.toPAHom_apply, ih]

private lemma hatPath_eq_foldl_fundDRCPAEquiv {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    hatPath a =
      (a.tail.map (fundDRCPAEquiv (P := P))).foldl
        (fun x (q : Proj (FundDRC P)) ↦ x * q.1) (fundDRCPAEquiv a.head).1 := by
  have h : ∀ (hd : FundDRC P) (tl : List P),
      tl.foldl (fun x p ↦ x * fundDRCOf p) hd =
        (tl.map (fundDRCPAEquiv (P := P))).foldl
          (fun x (q : Proj (FundDRC P)) ↦ x * q.1) hd := by
    intro hd tl
    induction tl generalizing hd with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons, fundDRCPAEquiv_apply_val]
      exact ih _
  rw [hatPath_def, psiFreeHom_def, pathWord_def, FreeSemigroup.lift_mk_eq_foldl]
  exact h (fundDRCOf a.head) a.tail

/-- $\mathbb{M}(P)$ is a fundamental DRC-semigroup. -/
theorem isDRCFundamental_fundDRC (P : Type u) [ProjectionAlgebra P] :
    IsDRCFundamental (FundDRC P) := by
  let _ := drcProjAlg (FundDRC P)
  rw [isDRCFundamental_iff_forall]
  intro a b hab
  obtain ⟨α, rfl⟩ := exists_hatPath_eq a
  obtain ⟨β, rfl⟩ := exists_hatPath_eq b
  obtain ⟨hth, hde⟩ := (muCongruence_iff_thMap_eq_and_deMap_eq (hatPath α) (hatPath β)).mp hab
  rw [hatPath_eq_foldl_fundDRCPAEquiv α, hatPath_eq_foldl_fundDRCPAEquiv β] at hth hde
  rw [thMap_foldl_proj, thMap_foldl_proj] at hth
  rw [deMap_foldl_proj, deMap_foldl_proj] at hde
  have hfst : thChain (α.head :: α.tail) = thChain (β.head :: β.tail) := funext fun t ↦ by
    apply EquivLike.injective (fundDRCPAEquiv (P := P))
    rw [paEquiv_map_thChain, paEquiv_map_thChain, List.map_cons, List.map_cons]
    exact congrFun hth (fundDRCPAEquiv t)
  have hsnd : deChain (α.head :: α.tail) = deChain (β.head :: β.tail) := funext fun t ↦ by
    apply EquivLike.injective (fundDRCPAEquiv (P := P))
    rw [paEquiv_map_deChain, paEquiv_map_deChain, List.map_cons, List.map_cons]
    exact congrFun hde (fundDRCPAEquiv t)
  exact FundDRC.ext (TransPair.ext
    (by rw [hatPath_val_fst, hatPath_val_fst, hfst])
    (by rw [hatPath_val_snd, hatPath_val_snd, hsnd]))

private lemma freeDRCMk_mk_eq_foldl {P : Type u} [ProjectionAlgebra P] (hd : P) (tl : List P) :
    freeDRCMk P ⟨hd, tl⟩ =
      (tl.map (freeDRCPAEquiv (P := P))).foldl
        (fun x (q : Proj (FreeDRC P)) ↦ x * q.1) (freeDRCPAEquiv hd).1 := by
  induction tl using List.reverseRecOn with
  | nil => rfl
  | append_singleton tl q ih =>
    have hsplit : FreeSemigroup.mk hd (tl ++ [q]) =
        FreeSemigroup.mk hd tl * FreeSemigroup.of q := rfl
    rw [hsplit, map_mul (freeDRCMk P), ih, freeDRCMk_of, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

private lemma freeDRCMk_pathWord_eq_foldl {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    freeDRCMk P (pathWord a) =
      (a.tail.map (freeDRCPAEquiv (P := P))).foldl
        (fun x (q : Proj (FreeDRC P)) ↦ x * q.1) (freeDRCPAEquiv a.head).1 :=
  freeDRCMk_mk_eq_foldl a.head a.tail

private lemma drcHom_foldl_proj {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (p₁ : Proj S) (ps : List (Proj S)) :
    f (ps.foldl (fun x (q : Proj S) ↦ x * q.1) p₁.1) =
      (ps.map (bPHom f)).foldl (fun x (q : Proj T) ↦ x * q.1) (bPHom f p₁).1 := by
  have hstep : ∀ (x : S) (xs : List (Proj S)),
      f (xs.foldl (fun y (q : Proj S) ↦ y * q.1) x) =
        (xs.map (bPHom f)).foldl (fun y (q : Proj T) ↦ y * q.1) (f x) := by
    intro x xs
    induction xs generalizing x with
    | nil => rfl
    | cons q qs ihxs =>
      simp only [List.map_cons, List.foldl_cons, bPHom_apply_val]
      rw [ihxs (x * q.1), f.map_mul']
  exact hstep p₁.1 ps

/-- The kernel of `freeDRCLift φ.toPAHom : FreeDRC P → S` equals `muCongruence (FreeDRC P)`
whenever `S` is fundamental and `φ : P ≃ Proj S`. -/
theorem kerDRCCongruence_freeDRCLift_eq_mu {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S)) (hfund : IsDRCFundamental S) :
    let _ := drcProjAlg S
    kerDRCCongruence (freeDRCLift φ.toPAHom) = muCongruence (FreeDRC P) := by
  let _ := drcProjAlg (FreeDRC P)
  let _ := drcProjAlg S
  let Φ := freeDRCLift φ.toPAHom
  refine le_antisymm (le_muCongruence_of_isProjSeparating fun p q hp hq hpq ↦ ?_) ?_
  · rw [projSet_freeDRC] at hp hq
    rcases hp with ⟨p₀, rfl⟩; rcases hq with ⟨q₀, rfl⟩
    have hval : (φ p₀).1 = (φ q₀).1 := by
      simpa only [Φ, kerDRCCongruence_apply, freeDRCLift_of, PAEquiv.toPAHom_apply] using hpq
    exact congrArg freeDRCOf (φ.toEquiv.injective (Proj.ext hval))
  · intro a b hab
    obtain ⟨α, rfl⟩ := exists_pathWord_eq a
    obtain ⟨β, rfl⟩ := exists_pathWord_eq b
    obtain ⟨hth, hde⟩ := (muCongruence_iff_thMap_eq_and_deMap_eq _ _).mp hab
    rw [freeDRCMk_pathWord_eq_foldl α, freeDRCMk_pathWord_eq_foldl β, thMap_foldl_proj,
      thMap_foldl_proj] at hth
    rw [freeDRCMk_pathWord_eq_foldl α, freeDRCMk_pathWord_eq_foldl β, deMap_foldl_proj,
      deMap_foldl_proj] at hde
    have hcomp : (bPHom Φ).comp (freeDRCPAEquiv (P := P)).toPAHom = φ.toPAHom :=
      PAHom.ext fun p ↦ Proj.ext (freeDRCLift_of φ.toPAHom p)
    have mapΦ_eval : ∀ (γ : PathCat P),
        Φ (freeDRCMk P (pathWord γ)) =
          (γ.tail.map φ).foldl (fun x (q : Proj S) ↦ x * q.1) (φ γ.head).1 := fun γ ↦ by
      rw [freeDRCMk_pathWord_eq_foldl γ, drcHom_foldl_proj Φ, List.map_map]
      have hhd : bPHom Φ (freeDRCPAEquiv γ.head) = φ γ.head :=
        DFunLike.congr_fun hcomp γ.head
      have htl : List.map (bPHom Φ ∘ (freeDRCPAEquiv (P := P))) γ.tail =
          List.map φ γ.tail := List.map_congr_left fun p _ ↦ DFunLike.congr_fun hcomp p
      rw [hhd, htl]
    have hth_S : @thMap S (drcWeakProjCat S) (Φ (freeDRCMk P (pathWord α))) =
        @thMap S (drcWeakProjCat S) (Φ (freeDRCMk P (pathWord β))) := by
      funext t
      obtain ⟨t₀, rfl⟩ := φ.toEquiv.surjective t
      rw [mapΦ_eval α, mapΦ_eval β, thMap_foldl_proj, thMap_foldl_proj]
      have hchain : thChain (α.head :: α.tail) t₀ = thChain (β.head :: β.tail) t₀ := by
        apply EquivLike.injective (freeDRCPAEquiv (P := P))
        rw [paEquiv_map_thChain, paEquiv_map_thChain, List.map_cons, List.map_cons]
        exact congrFun hth (freeDRCPAEquiv t₀)
      have hres := congrArg φ hchain
      rwa [paEquiv_map_thChain, paEquiv_map_thChain, List.map_cons, List.map_cons] at hres
    have hde_S : @deMap S (drcWeakProjCat S) (Φ (freeDRCMk P (pathWord α))) =
        @deMap S (drcWeakProjCat S) (Φ (freeDRCMk P (pathWord β))) := by
      funext t
      obtain ⟨t₀, rfl⟩ := φ.toEquiv.surjective t
      rw [mapΦ_eval α, mapΦ_eval β, deMap_foldl_proj, deMap_foldl_proj]
      have hchain : deChain (α.head :: α.tail) t₀ = deChain (β.head :: β.tail) t₀ := by
        apply EquivLike.injective (freeDRCPAEquiv (P := P))
        rw [paEquiv_map_deChain, paEquiv_map_deChain, List.map_cons, List.map_cons]
        exact congrFun hde (freeDRCPAEquiv t₀)
      have hres := congrArg φ hchain
      rwa [paEquiv_map_deChain, paEquiv_map_deChain, List.map_cons, List.map_cons] at hres
    have hmuS : muCongruence S (Φ (freeDRCMk P (pathWord α))) (Φ (freeDRCMk P (pathWord β))) :=
      (muCongruence_iff_thMap_eq_and_deMap_eq _ _).mpr ⟨hth_S, hde_S⟩
    exact (isDRCFundamental_iff_forall.mp hfund) hmuS

/-- Surjectivity of `freeDRCLift φ.toPAHom` when `S` is projection-generated. -/
theorem freeDRCLift_surjective_of_isProjGenerated {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S)) (hgen : IsProjGenerated S) :
    let _ := drcProjAlg S
    Function.Surjective (freeDRCLift φ.toPAHom) := fun s ↦ by
  let _ := drcProjAlg S
  have hs : s ∈ Subsemigroup.closure (projSet S) := by rw [hgen]; trivial
  refine Subsemigroup.closure_induction (p := fun y _ ↦ ∃ x, freeDRCLift φ.toPAHom x = y)
    ?_ ?_ hs
  · intro p hp
    exact ⟨freeDRCOf (φ.invEquiv ⟨p, hp⟩),
      by simpa only [freeDRCLift_of, PAEquiv.toPAHom_apply] using
        congrArg Subtype.val (φ.apply_invEquiv_apply ⟨p, hp⟩)⟩
  · rintro _ _ _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    exact ⟨x₁ * x₂, (freeDRCLift φ.toPAHom).map_mul' x₁ x₂⟩

/-- Explicit DRC-isomorphism `(muCongruence (FreeDRC P)).Quotient ≃ S` for any
projection-generated fundamental DRC-semigroup `S` with `φ : P ≃ Proj S`. -/
noncomputable def drcEquivFreeQuotMu {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S))
    (hgen : IsProjGenerated S) (hfund : IsDRCFundamental S) :
    DRCEquiv (muCongruence (FreeDRC P)).Quotient S :=
  let _ := drcProjAlg S
  let e1 := quotEquivOfEq (kerDRCCongruence_freeDRCLift_eq_mu φ hfund).symm
  let e2 := quotKerDRCEquiv (freeDRCLift φ.toPAHom)
    (freeDRCLift_surjective_of_isProjGenerated φ hgen)
  { toEquiv := e1.toEquiv.trans e2.toEquiv
    map_mul' := fun x y ↦ by
      simp only [Equiv.trans_apply]
      rw [e1.map_mul', e2.map_mul']
    map_d' := fun x ↦ by
      simp only [Equiv.trans_apply]
      rw [e1.map_d', e2.map_d']
    map_r' := fun x ↦ by
      simp only [Equiv.trans_apply]
      rw [e1.map_r', e2.map_r'] }

@[simp, grind =] lemma drcEquivFreeQuotMu_toQuotient_of {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S))
    (hgen : IsProjGenerated S) (hfund : IsDRCFundamental S) (p : P) :
    drcEquivFreeQuotMu φ hgen hfund
        (DRCCongruence.toQuotient (muCongruence (FreeDRC P)) (freeDRCOf p)) =
      (φ p).1 := rfl

/-- The kernel of `psiDRCHom P : FreeDRC P → FundDRC P` equals `muCongruence (FreeDRC P)`. -/
theorem kerDRCCongruence_psiDRCHom_eq_mu (P : Type u) [ProjectionAlgebra P] :
    kerDRCCongruence (psiDRCHom P) = muCongruence (FreeDRC P) := by
  let _ := drcProjAlg (FundDRC P)
  have hpsi : psiDRCHom P = freeDRCLift (fundDRCPAEquiv (P := P)).toPAHom :=
    (freeDRCLift_unique (fundDRCPAEquiv (P := P)).toPAHom (psiDRCHom P) fun _ ↦ rfl).symm
  rw [hpsi]
  exact kerDRCCongruence_freeDRCLift_eq_mu fundDRCPAEquiv (isDRCFundamental_fundDRC P)

/-- Canonical DRC-isomorphism `(muCongruence (FreeDRC P)).Quotient ≃ FundDRC P`. -/
noncomputable def fundDRCEquivFreeQuotMu (P : Type u) [ProjectionAlgebra P] :
    DRCEquiv (muCongruence (FreeDRC P)).Quotient (FundDRC P) :=
  drcEquivFreeQuotMu fundDRCPAEquiv (isProjGenerated_fundDRC P) (isDRCFundamental_fundDRC P)

@[simp, grind =] lemma fundDRCEquivFreeQuotMu_toQuotient_of (P : Type u) [ProjectionAlgebra P]
    (p : P) :
    fundDRCEquivFreeQuotMu P
        (DRCCongruence.toQuotient (muCongruence (FreeDRC P)) (freeDRCOf p)) =
      fundDRCOf p := rfl

/-- Explicit DRC-isomorphism `FundDRC P ≃ S` for any projection-generated fundamental
DRC-semigroup `S` with `φ : P ≃ Proj S`. -/
noncomputable def drcEquivFundDRC {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S))
    (hgen : IsProjGenerated S) (hfund : IsDRCFundamental S) :
    DRCEquiv (FundDRC P) S :=
  let e1 := (fundDRCEquivFreeQuotMu P).invEquiv
  let e2 := drcEquivFreeQuotMu φ hgen hfund
  { toEquiv := e1.toEquiv.trans e2.toEquiv
    map_mul' := fun x y ↦ by
      simp only [Equiv.trans_apply]
      rw [e1.map_mul', e2.map_mul']
    map_d' := fun x ↦ by
      simp only [Equiv.trans_apply]
      rw [e1.map_d', e2.map_d']
    map_r' := fun x ↦ by
      simp only [Equiv.trans_apply]
      rw [e1.map_r', e2.map_r'] }

@[simp, grind =] lemma drcEquivFundDRC_of {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S))
    (hgen : IsProjGenerated S) (hfund : IsDRCFundamental S) (p : P) :
    drcEquivFundDRC φ hgen hfund (fundDRCOf p) = (φ p).1 := by
  change drcEquivFreeQuotMu φ hgen hfund ((fundDRCEquivFreeQuotMu P).invEquiv (fundDRCOf p)) = _
  rw [← fundDRCEquivFreeQuotMu_toQuotient_of P p, DRCEquiv.invEquiv_apply_apply,
    drcEquivFreeQuotMu_toQuotient_of]

/-- Uniqueness of the projection-generated fundamental DRC-semigroup with projection algebra `P`:
there is a unique DRC-isomorphism `FundDRC P ≃ S` extending `φ : P ≃ Proj S`. -/
theorem existsUnique_drcEquiv_fundDRC {P : Type u} {S : Type v}
    [ProjectionAlgebra P] [DRCSemigroup S]
    (φ : @PAEquiv P (Proj S) _ (drcProjAlg S))
    (hgen : IsProjGenerated S) (hfund : IsDRCFundamental S) :
    ∃! Ψ : DRCEquiv (FundDRC P) S, ∀ p : P, Ψ (fundDRCOf p) = (φ p).1 := by
  refine ⟨drcEquivFundDRC φ hgen hfund, drcEquivFundDRC_of φ hgen hfund, fun Ψ hΨ ↦ ?_⟩
  apply DRCEquiv.ext
  intro x
  induction x using fundDRC_closure_induction with
  | hgen p => rw [hΨ p, drcEquivFundDRC_of]
  | hmul a b ha hb =>
    simp_rw [← DRCEquiv.toDRCHom_apply]
    rw [Ψ.toDRCHom.map_mul', (drcEquivFundDRC φ hgen hfund).toDRCHom.map_mul']
    simp only [DRCEquiv.toDRCHom_apply, ha, hb]

/-- Any two projection-generated fundamental DRC-semigroups with isomorphic projection algebras
are DRC-isomorphic. -/
theorem exists_drcEquiv_of_isProjGenerated_isDRCFundamental
    {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (hSgen : IsProjGenerated S) (hSfund : IsDRCFundamental S)
    (hTgen : IsProjGenerated T) (hTfund : IsDRCFundamental T)
    (φ : @PAEquiv (Proj S) (Proj T) (drcProjAlg S) (drcProjAlg T)) :
    Nonempty (DRCEquiv S T) := by
  let _ := drcProjAlg S
  let idPA : @PAEquiv (Proj S) (Proj S) (drcProjAlg S) (drcProjAlg S) :=
    { toEquiv := Equiv.refl _, map_th' := fun _ _ ↦ rfl, map_de' := fun _ _ ↦ rfl }
  let eS := (drcEquivFundDRC idPA hSgen hSfund).invEquiv
  let eT := drcEquivFundDRC φ hTgen hTfund
  exact ⟨{ toEquiv := eS.toEquiv.trans eT.toEquiv
           map_mul' := fun x y ↦ by simp only [Equiv.trans_apply]; rw [eS.map_mul', eT.map_mul']
           map_d' := fun x ↦ by simp only [Equiv.trans_apply]; rw [eS.map_d', eT.map_d']
           map_r' := fun x ↦ by simp only [Equiv.trans_apply]; rw [eS.map_r', eT.map_r'] }⟩

end FundamentalTheorem

/-! ### 5. Concrete finite non-Ehresmann witness on `RectBandTwo` -/

namespace RectBandTwo

/-- `RectBandTwo` is projection-generated since every pair `(i, j)` factors as `(i, i) * (j, j)`.
-/
theorem isProjGenerated_rectBandTwo : IsProjGenerated RectBandTwo := by
  rw [isProjGenerated_iff, eq_top_iff]
  intro a _
  have hfac : a = DRCSemigroup.d a * DRCSemigroup.r a := by cases a; rfl
  rw [hfac]
  exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (d_mem_projSet a))
    (Subsemigroup.subset_closure (r_mem_projSet a))

/-- `RectBandTwo` is fundamental: `(a, b) ∈ μ` already forces `d a = d b` and `r a = r b`,
determining both coordinates of `a`. -/
theorem isDRCFundamental_rectBandTwo : IsDRCFundamental RectBandTwo := by
  rw [isDRCFundamental_iff_forall]
  intro a b hab
  cases a; cases b; cases hab.1; cases hab.2.1; rfl

/-- `FreeDRC (Proj RectBandTwo)` is nontrivial. -/
theorem nontrivial_freeDRC_rectBandTwo :
    let _ := drcProjAlg RectBandTwo
    Nontrivial (FreeDRC (Proj RectBandTwo)) := by
  let _ := drcProjAlg RectBandTwo
  refine ⟨⟨freeDRCOf ⟨⟨0, 0⟩, rfl⟩, freeDRCOf ⟨⟨1, 1⟩, rfl⟩, fun h ↦ ?_⟩⟩
  have h' : (⟨⟨0, 0⟩, rfl⟩ : Proj RectBandTwo) = ⟨⟨1, 1⟩, rfl⟩ := freeDRCOf_injective h
  exact absurd (congrArg Subtype.val h') (by decide)

/-- `FundDRC (Proj RectBandTwo)` is nontrivial. -/
theorem nontrivial_fundDRC_rectBandTwo :
    let _ := drcProjAlg RectBandTwo
    Nontrivial (FundDRC (Proj RectBandTwo)) := by
  let _ := drcProjAlg RectBandTwo
  refine ⟨⟨fundDRCOf ⟨⟨0, 0⟩, rfl⟩, fundDRCOf ⟨⟨1, 1⟩, rfl⟩, fun h ↦ ?_⟩⟩
  have h' : (⟨⟨0, 0⟩, rfl⟩ : Proj RectBandTwo) = ⟨⟨1, 1⟩, rfl⟩ := fundDRCOf_injective h
  exact absurd (congrArg Subtype.val h') (by decide)

/-- Explicit DRC-isomorphism `FundDRC (Proj RectBandTwo) ≃ RectBandTwo`. -/
noncomputable def drcEquivFundDRCRectBandTwo :
    let _ := drcProjAlg RectBandTwo
    DRCEquiv (FundDRC (Proj RectBandTwo)) RectBandTwo :=
  let _ := drcProjAlg RectBandTwo
  drcEquivFundDRC
    { toEquiv := Equiv.refl _, map_th' := fun _ _ ↦ rfl, map_de' := fun _ _ ↦ rfl }
    isProjGenerated_rectBandTwo isDRCFundamental_rectBandTwo

/-- Combined nontriviality and uniqueness witness on `RectBandTwo`: `RectBandTwo` is a nontrivial
non-Ehresmann projection-generated fundamental DRC-semigroup isomorphic to both
`FundDRC (Proj RectBandTwo)` and `(muCongruence (FreeDRC (Proj RectBandTwo))).Quotient`. -/
theorem exists_nontrivial_fundamental_rectBandTwo :
    let _ := drcProjAlg RectBandTwo
    IsProjGenerated RectBandTwo ∧
    IsDRCFundamental RectBandTwo ∧
    Nontrivial RectBandTwo ∧
    Nontrivial (FreeDRC (Proj RectBandTwo)) ∧
    Nontrivial (FundDRC (Proj RectBandTwo)) ∧
    Nonempty (DRCEquiv (FundDRC (Proj RectBandTwo)) RectBandTwo) ∧
    Nonempty (DRCEquiv (muCongruence (FreeDRC (Proj RectBandTwo))).Quotient RectBandTwo) ∧
    ∃ p ∈ projSet RectBandTwo, ∃ q ∈ projSet RectBandTwo, p * q ≠ q * p := by
  let _ := drcProjAlg RectBandTwo
  let idPA : @PAEquiv (Proj RectBandTwo) (Proj RectBandTwo)
      (drcProjAlg RectBandTwo) (drcProjAlg RectBandTwo) :=
    { toEquiv := Equiv.refl _, map_th' := fun _ _ ↦ rfl, map_de' := fun _ _ ↦ rfl }
  exact ⟨isProjGenerated_rectBandTwo, isDRCFundamental_rectBandTwo, RectBandTwo.instNontrivial,
    nontrivial_freeDRC_rectBandTwo, nontrivial_fundDRC_rectBandTwo,
    ⟨drcEquivFundDRCRectBandTwo⟩,
    ⟨drcEquivFreeQuotMu idPA isProjGenerated_rectBandTwo isDRCFundamental_rectBandTwo⟩,
    exists_proj_not_commute⟩

end RectBandTwo

end Papers.arxiv_2411_06633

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

public import Papers.arxiv_2406_06917.MonadicCompletions
public import Papers.arxiv_2406_06917.Orthospaces

/-!
# Monadic Orthospaces, Dual Adjunction, and Ortho-Sober Duality

This module formalizes Section 5 ("Monadic orthospaces") of John Harding, Joseph McDonald, and
Miguel Peinado, *Monadic ortholattices: completions and duality* (`arXiv:2406.06917v1`), under
standard Lean axioms: monadic orthospaces (`MonadicOrthospace`), the monadic ortholattice
$\mathcal{C}(X)$ of clopen bi-orthogonally closed subsets
(`ClopenBiorthClosed.instMonadicOrtholattice`), Goldblatt's monadic orthospace $\mathcal{F}(L)$ on
proper filters (`ProperFilter.instMonadicOrthospace`), Goldblatt's monadic ortholattice isomorphism
$h_L : L \cong \mathcal{C}(\mathcal{F}(L))$ (`goldblattClopenMonadicIso`), monadic orthospace
morphisms (`IsMonadicOSMap`, `MonadicOSMap`, `MonadicOSIso`), the spatial evaluation embedding
$g_X : X \to \mathcal{F}(\mathcal{C}(X))$ (`osEvalMonadicMap`), the bundled categories
`MonadicOLCat` and `MonadicOSCat`, the contravariant functors $\mathcal{F}$ and $\mathcal{C}$
(`mOLToMOSOp`, `mOSOpToMOL`), the dual adjunction $\mathcal{F} \dashv \mathcal{C}$
(`mOLMOSAdjunction`), the dual equivalence with ortho-sober monadic orthospaces
(`MonadicOSOSCat`, `mOLEquivMOSOSOp`, `mOLOpEquivMOSOS`), and a concrete non-degenerate
intended-domain witness built from `BenzeneBoolMOL`.

## Main declarations

- `MonadicOrthospace`, `ClopenBiorthClosed.instMonadicOrtholattice`,
  `ClopenBiorthClosed.toBiorthClosedMonadicHom`, `ProperFilter.instMonadicOrthospace`,
  `goldblattClopenMonadicHom`, `goldblattClopenMonadicIso`.
- `IsMonadicOSMap`, `MonadicOSMap`, `MonadicOSIso`, `osEvalMonadicMap`,
  `isClosedEmbedding_osEvalMonadicMap`, `isEmbedding_osEvalMonadicMap`,
  `osEvalMonadicIsoOfOrthoSober`.
- `ProperFilter.comapMonadicOSMap`, `ClopenBiorthClosed.monadicComap`, `MonadicOLCat`,
  `MonadicOSCat`, `mOLToMOSOp`, `mOSOpToMOL`, `mOLUnitIso`, `mOSCounitNatTrans`, `mOLMOSHomMinus`,
  `mOLMOSHomPlus`, `mOLMOSHomEquiv`, `mOLMOSAdjunction`, `mOSOrthoSoberProp`, `MonadicOSOSCat`,
  `mOLEquivMOSOSOp`, `mOLOpEquivMOSOS`, `properFilterBenzeneBoolMOLObj`.

## Source correspondence

Section 5 ("Monadic orthospaces", lines 421–531 of `AUsample.tex` in `arXiv:2406.06917v1`):
- Definition 5.1 (`\label{monadic orthospace}`, lines 425–430): `MonadicOrthospace`,
  `ClopenBiorthClosed.instMonadicOrtholattice`, `ClopenBiorthClosed.toBiorthClosedMonadicHom`.
- Definition 5.2 & Goldblatt monadic orthospace (lines 431–436):
  `ProperFilter.instMonadicOrthospace`.
- Proposition 5.3 (lines 437–443): `goldblattClopenMonadicHom`, `goldblattClopenMonadicIso`.
- Definition 5.4 (lines 445–447): `IsMonadicOSMap`, `MonadicOSMap`, `MonadicOSIso`.
- Proposition 5.5 (lines 449–467): `osEvalMonadicMap`, `isClosedEmbedding_osEvalMonadicMap`,
  `isEmbedding_osEvalMonadicMap`.
- Lemma 5.6 (lines 475–484): `MonadicOSMap.comp`, `MonadicOSMap.id`, `MonadicOLCat`,
  `MonadicOSCat`.
- Lemma 5.7 (lines 486–497): `ProperFilter.comapMonadicOSMap`,
  `ClopenBiorthClosed.monadicComap`, `mOLToMOSOp`, `mOSOpToMOL`.
- Theorem 5.8 (lines 499–525): `mOLUnitIso`, `mOSCounitNatTrans`, `mOLMOSHomMinus`,
  `mOLMOSHomPlus`, `mOLMOSHomEquiv`, `mOLMOSAdjunction`.
- Corollary 5.9 (lines 527–531): `mOSOrthoSoberProp`, `MonadicOSOSCat`,
  `osEvalMonadicIsoOfOrthoSober`, `mOLEquivMOSOSOp`, `mOLOpEquivMOSOS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06917

open CategoryTheory Opposite

universe u

/-! ### Monadic orthospaces and the monadic ortholattice $\mathcal{C}(X)$ -/

/-- A monadic orthospace $(X; \perp, \le, R, \tau)$ is an orthospace $(X, \perp, \le, \tau)$
equipped with a monadic orthoframe relation `rel` sharing the same orthogonality `⊥`, such that
`relImage rel U` belongs to $\mathcal{C}(X)$ whenever $U \in \mathcal{C}(X)$. -/
class MonadicOrthospace (X : Type*) extends Orthospace X, MonadicOrthoframe X where
  /-- Clopenness and bi-orthogonal closure stability of relational images on $\mathcal{C}(X)$. -/
  isClopenBiorthClosed_relImage :
    ∀ {U : Set X}, IsClopenBiorthClosed U → IsClopenBiorthClosed (relImage rel U)

section MonadicOrthospaceBasic

variable {X : Type*} [MonadicOrthospace X]

/-- If `U ∈ 𝒞(X)`, then `relImage rel U` belongs to `𝒞(X)`. -/
theorem IsClopenBiorthClosed.relImage {U : Set X} (hU : IsClopenBiorthClosed U) :
    IsClopenBiorthClosed (relImage rel U) :=
  MonadicOrthospace.isClopenBiorthClosed_relImage hU

/-- In a monadic orthospace, `biorthSet (relImage rel (U : Set X)) = relImage rel (U : Set X)`
for every `U : ClopenBiorthClosed X`. -/
@[simp] theorem ClopenBiorthClosed.biorthSet_relImage (U : ClopenBiorthClosed X) :
    biorthSet (relImage rel (U : Set X)) = relImage rel (U : Set X) :=
  (U.isClopenBiorthClosed_coe.relImage).isBiorthClosed.biorthSet_eq

/-- Monadic ortholattice structure on $\mathcal{C}(X)$ as a subalgebra of $\mathcal{B}(X)$
under $\exists U = R[U]^{\perp\perp} = R[U]$. -/
instance ClopenBiorthClosed.instMonadicOrtholattice :
    MonadicOrtholattice (ClopenBiorthClosed X) where
  __ := ClopenBiorthClosed.instOrtholattice
  quant U := ClopenBiorthClosed.mk (relImage rel (U : Set X))
    (U.isClopenBiorthClosed_coe.relImage)
  le_quant U := subset_relImage_rel (U : Set X)
  quant_mono _ _ hUV := relImage_mono hUV
  quant_idem U := SetLike.coe_injective (relImage_rel_idem (U : Set X))
  quant_compl_closed {U} hU := SetLike.coe_injective <| by
    have hcoe : relImage rel (U : Set X) = (U : Set X) := congrArg SetLike.coe hU
    change relImage rel (orthSet (U : Set X)) = orthSet (U : Set X)
    rw [← hcoe, relImage_orthSet_relImage_eq]

/-- Underlying set of `quant U` in `ClopenBiorthClosed X` is `relImage rel (U : Set X)`. -/
@[simp, grind =] theorem ClopenBiorthClosed.coe_quant (U : ClopenBiorthClosed X) :
    ((quant U : ClopenBiorthClosed X) : Set X) = relImage rel (U : Set X) := rfl

/-- Membership characterization in `quant U` for `U : ClopenBiorthClosed X`. -/
@[simp, grind =] theorem ClopenBiorthClosed.mem_quant_iff {U : ClopenBiorthClosed X} {y : X} :
    y ∈ quant U ↔ ∃ x ∈ U, rel x y := Iff.rfl

/-- Canonical monadic ortholattice embedding $\mathcal{C}(X) \hookrightarrow \mathcal{B}(X)$. -/
def ClopenBiorthClosed.toBiorthClosedMonadicHom :
    MonadicOrtholatticeHom (ClopenBiorthClosed X) (BiorthClosed X) where
  toOrtholatticeHom := ClopenBiorthClosed.toBiorthClosedHom
  map_quant' U := SetLike.coe_injective <| by
    change relImage rel (U : Set X) = biorthSet (relImage rel (U : Set X))
    exact U.biorthSet_relImage.symm

/-- Coercing `ClopenBiorthClosed.toBiorthClosedMonadicHom` to an `OrtholatticeHom` yields
`ClopenBiorthClosed.toBiorthClosedHom`. -/
@[simp] theorem ClopenBiorthClosed.toOrtholatticeHom_toBiorthClosedMonadicHom :
    (ClopenBiorthClosed.toBiorthClosedMonadicHom (X := X)).toOrtholatticeHom =
      ClopenBiorthClosed.toBiorthClosedHom := rfl

/-- Pointwise evaluation of `ClopenBiorthClosed.toBiorthClosedMonadicHom` yields
`U.toBiorthClosed`. -/
@[simp, grind =] theorem ClopenBiorthClosed.toBiorthClosedMonadicHom_apply
    (U : ClopenBiorthClosed X) :
    ClopenBiorthClosed.toBiorthClosedMonadicHom U = U.toBiorthClosed := rfl

end MonadicOrthospaceBasic

/-! ### Monadic Goldblatt orthospace $\mathcal{F}(L)$ and isomorphism $h_L$ -/

section MonadicGoldblatt

variable {L : Type*} [MonadicOrtholattice L]

/-- Equipping Goldblatt's orthospace $(\mathcal{F}(L), \perp, \le, \tau)$ with the relation
$x\,R\,y \iff \exists[x] \subseteq y$ produces a monadic orthospace $\mathcal{F}(L)$. -/
instance ProperFilter.instMonadicOrthospace : MonadicOrthospace (ProperFilter L) where
  __ := ProperFilter.instOrthospace
  __ := ProperFilter.instMonadicOrthoframe
  isClopenBiorthClosed_relImage {U} hU := by
    obtain ⟨a, rfl⟩ := exists_goldblattSet_of_isClopenBiorthClosed hU
    rw [relImage_goldblattSet]
    exact isClopenBiorthClosed_goldblattSet (quant a)

variable (L) in
/-- Goldblatt's monadic ortholattice homomorphism $h_L : L \to \mathcal{C}(\mathcal{F}(L))$. -/
def goldblattClopenMonadicHom :
    MonadicOrtholatticeHom L (ClopenBiorthClosed (ProperFilter L)) where
  toOrtholatticeHom := goldblattClopenHom L
  map_quant' a := SetLike.coe_injective <| by
    change goldblattSet (quant a) = relImage rel (goldblattSet a)
    exact (relImage_goldblattSet a).symm

/-- Coercing `goldblattClopenMonadicHom L` to an `OrtholatticeHom` yields
`goldblattClopenHom L`. -/
@[simp] theorem toOrtholatticeHom_goldblattClopenMonadicHom :
    (goldblattClopenMonadicHom L).toOrtholatticeHom = goldblattClopenHom L := rfl

/-- Coercing `goldblattClopenMonadicHom L` to a function agrees with `goldblattClopenHom L`. -/
@[simp] theorem coe_goldblattClopenMonadicHom :
    (goldblattClopenMonadicHom L : L → ClopenBiorthClosed (ProperFilter L)) =
      goldblattClopenHom L := rfl

/-- Pointwise evaluation of `goldblattClopenMonadicHom L` agrees with `goldblattClopenHom L`. -/
@[grind =] theorem goldblattClopenMonadicHom_apply (a : L) :
    goldblattClopenMonadicHom L a = goldblattClopenHom L a := rfl

/-- Membership in `goldblattClopenMonadicHom L a` is `a ∈ x`. -/
@[grind =] theorem mem_goldblattClopenMonadicHom_iff {a : L} {x : ProperFilter L} :
    x ∈ goldblattClopenMonadicHom L a ↔ a ∈ x := Iff.rfl

variable (L) in
/-- `goldblattClopenMonadicHom L` is bijective. -/
theorem goldblattClopenMonadicHom_bijective :
    Function.Bijective (goldblattClopenMonadicHom L) :=
  goldblattClopenHom_bijective L

variable (L) in
/-- Goldblatt's monadic ortholattice isomorphism $h_L : L \cong \mathcal{C}(\mathcal{F}(L))$. -/
noncomputable def goldblattClopenMonadicIso :
    MonadicOrtholatticeIso L (ClopenBiorthClosed (ProperFilter L)) :=
  MonadicOrtholatticeIso.ofBijective (goldblattClopenMonadicHom L)
    (goldblattClopenMonadicHom_bijective L)

/-- Coercing `goldblattClopenMonadicIso L` to a function agrees with
`goldblattClopenMonadicHom L`. -/
@[simp, grind =] theorem coe_goldblattClopenMonadicIso :
    (goldblattClopenMonadicIso L : L → ClopenBiorthClosed (ProperFilter L)) =
      goldblattClopenMonadicHom L := rfl

/-- Pointwise evaluation of `goldblattClopenMonadicIso L` agrees with
`goldblattClopenMonadicHom L`. -/
@[simp, grind =] theorem goldblattClopenMonadicIso_apply (a : L) :
    goldblattClopenMonadicIso L a = goldblattClopenMonadicHom L a := rfl

/-- Underlying `MonadicOrtholatticeHom` of `goldblattClopenMonadicIso L` is
`goldblattClopenMonadicHom L`. -/
@[simp] theorem toMonadicOrtholatticeHom_goldblattClopenMonadicIso :
    (goldblattClopenMonadicIso L).toMonadicOrtholatticeHom = goldblattClopenMonadicHom L :=
  MonadicOrtholatticeIso.toMonadicOrtholatticeHom_ofBijective _ _

end MonadicGoldblatt

/-! ### Monadic orthospace morphisms, isomorphisms, and spatial evaluation $g_X$ -/

/-- A function `φ : P → X` between monadic orthospaces is a monadic orthospace morphism if it is
an orthospace morphism satisfying $R[\phi^{-1}[U]] = \phi^{-1}[R[U]]$ for every
$U \in \mathcal{C}(X)$. -/
def IsMonadicOSMap {P X : Type*} [MonadicOrthospace P] [MonadicOrthospace X]
    (φ : P → X) : Prop :=
  IsOSMap φ ∧ ∀ U : ClopenBiorthClosed X, relImage rel (φ ⁻¹' (U : Set X)) =
    φ ⁻¹' relImage rel (U : Set X)

/-- Definitional formula for `IsMonadicOSMap`. -/
theorem isMonadicOSMap_def {P X : Type*} [MonadicOrthospace P] [MonadicOrthospace X]
    (φ : P → X) :
    IsMonadicOSMap φ =
      (IsOSMap φ ∧ ∀ U : ClopenBiorthClosed X, relImage rel (φ ⁻¹' (U : Set X)) =
        φ ⁻¹' relImage rel (U : Set X)) := rfl

/-- Characterization of `IsMonadicOSMap φ`. -/
@[simp, grind =] theorem isMonadicOSMap_iff {P X : Type*} [MonadicOrthospace P]
    [MonadicOrthospace X] {φ : P → X} :
    IsMonadicOSMap φ ↔
      IsOSMap φ ∧ ∀ U : ClopenBiorthClosed X, relImage rel (φ ⁻¹' (U : Set X)) =
        φ ⁻¹' relImage rel (U : Set X) := Iff.rfl

/-- Bundled morphism of monadic orthospaces: an `OSMap P X` satisfying
$R[\phi^{-1}[U]] = \phi^{-1}[R[U]]$ for every $U \in \mathcal{C}(X)$. -/
structure MonadicOSMap (P X : Type*) [MonadicOrthospace P] [MonadicOrthospace X]
    extends OSMap P X where
  /-- Compatibility with relational images of clopen bi-orthogonally closed subsets. -/
  relImage_preimage' : ∀ U : ClopenBiorthClosed X,
    relImage rel (toFun ⁻¹' (U : Set X)) = toFun ⁻¹' relImage rel (U : Set X)

namespace MonadicOSMap

variable {P X Y Z : Type*} [MonadicOrthospace P] [MonadicOrthospace X]
  [MonadicOrthospace Y] [MonadicOrthospace Z]

/-- `FunLike` instance for `MonadicOSMap P X`. -/
instance instFunLike : FunLike (MonadicOSMap P X) P X where
  coe φ := φ.toOSMap.toContinuousMap
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact OSMap.ext (congrFun h)

/-- `ContinuousMapClass` instance for `MonadicOSMap P X`. -/
instance instContinuousMapClass : ContinuousMapClass (MonadicOSMap P X) P X where
  map_continuous φ := φ.toOSMap.continuous

/-- Pointwise extensionality for `MonadicOSMap P X`. -/
@[ext] theorem ext {φ ψ : MonadicOSMap P X} (h : ∀ p : P, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Coercing `φ.toOSMap` to `P → X` agrees with `φ`. -/
@[simp] theorem coe_toOSMap (φ : MonadicOSMap P X) : (φ.toOSMap : P → X) = φ := rfl

/-- Evaluating `φ.toOSMap` at `p` agrees with `φ p`. -/
@[simp] theorem toOSMap_apply (φ : MonadicOSMap P X) (p : P) : φ.toOSMap p = φ p := rfl

/-- Continuity of `φ : MonadicOSMap P X`. -/
protected theorem continuous (φ : MonadicOSMap P X) : Continuous φ := φ.toOSMap.continuous

/-- Monotonicity of `φ : MonadicOSMap P X`. -/
theorem monotone (φ : MonadicOSMap P X) : Monotone φ := φ.toOSMap.monotone

/-- Orthogonality reflection `orth (φ p) (φ q) → orth p q` for `φ : MonadicOSMap P X`. -/
theorem orth_of_map_orth (φ : MonadicOSMap P X) {p q : P} (h : orth (φ p) (φ q)) : orth p q :=
  φ.toOSMap.orth_of_map_orth h

/-- Preimage commutation $R[\phi^{-1}[U]] = \phi^{-1}[R[U]]$ for $U \in \mathcal{C}(X)$. -/
theorem relImage_preimage (φ : MonadicOSMap P X) (U : ClopenBiorthClosed X) :
    relImage rel (φ ⁻¹' (U : Set X)) = φ ⁻¹' relImage rel (U : Set X) :=
  φ.relImage_preimage' U

/-- Every bundled `φ : MonadicOSMap P X` satisfies `IsMonadicOSMap φ`. -/
theorem isMonadicOSMap (φ : MonadicOSMap P X) : IsMonadicOSMap (φ : P → X) :=
  ⟨φ.toOSMap.isOSMap, φ.relImage_preimage'⟩

/-- Construct a `MonadicOSMap P X` from a function satisfying `IsMonadicOSMap φ`. -/
def ofIsMonadicOSMap (φ : P → X) (hφ : IsMonadicOSMap φ) : MonadicOSMap P X where
  toOSMap := OSMap.ofIsOSMap φ hφ.1
  relImage_preimage' := hφ.2

/-- Coercing `MonadicOSMap.ofIsMonadicOSMap φ hφ` returns `φ`. -/
@[simp, grind =] theorem coe_ofIsMonadicOSMap (φ : P → X) (hφ : IsMonadicOSMap φ) :
    (ofIsMonadicOSMap φ hφ : P → X) = φ := rfl

/-- Pointwise evaluation of `MonadicOSMap.ofIsMonadicOSMap`. -/
@[simp, grind =] theorem ofIsMonadicOSMap_apply (φ : P → X) (hφ : IsMonadicOSMap φ) (p : P) :
    ofIsMonadicOSMap φ hφ p = φ p := rfl

variable (P) in
/-- Identity monadic orthospace morphism on `P`. -/
protected def id : MonadicOSMap P P where
  toOSMap := OSMap.id P
  relImage_preimage' _ := rfl

/-- Coercion of `MonadicOSMap.id P` to `P → P`. -/
@[simp] theorem coe_id : (MonadicOSMap.id P : P → P) = _root_.id := rfl

/-- Pointwise evaluation of `MonadicOSMap.id P`. -/
@[simp, grind =] theorem id_apply (p : P) : MonadicOSMap.id P p = p := rfl

/-- Composition of monadic orthospace morphisms. -/
def comp (ψ : MonadicOSMap X Y) (φ : MonadicOSMap P X) : MonadicOSMap P Y where
  toOSMap := OSMap.comp ψ.toOSMap φ.toOSMap
  relImage_preimage' W := by
    let V : ClopenBiorthClosed X := ClopenBiorthClosed.comap ψ.toOSMap W
    have hW : (V : Set X) = ψ ⁻¹' (W : Set Y) := rfl
    change relImage rel (φ ⁻¹' (ψ ⁻¹' (W : Set Y))) = φ ⁻¹' (ψ ⁻¹' relImage rel (W : Set Y))
    rw [← hW, φ.relImage_preimage V, hW, ← ψ.relImage_preimage W]

/-- Coercion of `MonadicOSMap.comp` is function composition. -/
@[simp] theorem coe_comp (ψ : MonadicOSMap X Y) (φ : MonadicOSMap P X) :
    (comp ψ φ : P → Y) = ψ ∘ φ := rfl

/-- Pointwise evaluation of `MonadicOSMap.comp`. -/
@[simp, grind =] theorem comp_apply (ψ : MonadicOSMap X Y) (φ : MonadicOSMap P X) (p : P) :
    comp ψ φ p = ψ (φ p) := rfl

/-- Associativity of `MonadicOSMap.comp`. -/
theorem comp_assoc (χ : MonadicOSMap Y Z) (ψ : MonadicOSMap X Y) (φ : MonadicOSMap P X) :
    comp (comp χ ψ) φ = comp χ (comp ψ φ) := rfl

/-- Right identity law for `MonadicOSMap.comp`. -/
@[simp] theorem comp_id (φ : MonadicOSMap P X) : comp φ (MonadicOSMap.id P) = φ := rfl

/-- Left identity law for `MonadicOSMap.comp`. -/
@[simp] theorem id_comp (φ : MonadicOSMap P X) : comp (MonadicOSMap.id X) φ = φ := rfl

end MonadicOSMap

/-- Bundled isomorphism of monadic orthospaces: a pair of mutually inverse `MonadicOSMap`s. -/
structure MonadicOSIso (P X : Type*) [MonadicOrthospace P] [MonadicOrthospace X] where
  /-- Forward monadic orthospace morphism. -/
  toMonadicOSMap : MonadicOSMap P X
  /-- Inverse monadic orthospace morphism. -/
  invMonadicOSMap : MonadicOSMap X P
  /-- Left inverse identity `invMonadicOSMap ∘ toMonadicOSMap = id`. -/
  left_inv : ∀ p : P, invMonadicOSMap (toMonadicOSMap p) = p
  /-- Right inverse identity `toMonadicOSMap ∘ invMonadicOSMap = id`. -/
  right_inv : ∀ x : X, toMonadicOSMap (invMonadicOSMap x) = x

namespace MonadicOSIso

variable {P X Y : Type*} [MonadicOrthospace P] [MonadicOrthospace X] [MonadicOrthospace Y]

/-- `EquivLike` instance for `MonadicOSIso P X`. -/
instance instEquivLike : EquivLike (MonadicOSIso P X) P X where
  coe e := e.toMonadicOSMap; inv e := e.invMonadicOSMap
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr
    exacts [MonadicOSMap.ext (congrFun h₁), MonadicOSMap.ext (congrFun h₂)]

/-- `ContinuousMapClass` instance for `MonadicOSIso P X`. -/
instance instContinuousMapClass : ContinuousMapClass (MonadicOSIso P X) P X where
  map_continuous e := e.toMonadicOSMap.continuous

/-- Pointwise extensionality for `MonadicOSIso P X`. -/
@[ext] theorem ext {e₁ e₂ : MonadicOSIso P X} (h : ∀ p : P, e₁ p = e₂ p) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing `e.toMonadicOSMap` to `P → X` agrees with `e`. -/
@[simp] theorem coe_toMonadicOSMap (e : MonadicOSIso P X) : (e.toMonadicOSMap : P → X) = e := rfl

/-- Pointwise evaluation of `e.toMonadicOSMap`. -/
@[simp, grind =] theorem toMonadicOSMap_apply (e : MonadicOSIso P X) (p : P) :
    e.toMonadicOSMap p = e p := rfl

variable (P) in
/-- Identity `MonadicOSIso` on `P`. -/
protected def refl : MonadicOSIso P P :=
  ⟨MonadicOSMap.id P, MonadicOSMap.id P, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Symmetry of `MonadicOSIso`. -/
protected def symm (e : MonadicOSIso P X) : MonadicOSIso X P :=
  ⟨e.invMonadicOSMap, e.toMonadicOSMap, e.right_inv, e.left_inv⟩

/-- Pointwise evaluation of `e.invMonadicOSMap` agrees with `e.symm`. -/
@[simp, grind =] theorem invMonadicOSMap_apply (e : MonadicOSIso P X) (x : X) :
    e.invMonadicOSMap x = e.symm x := rfl

/-- Left inverse cancellation `e.symm (e p) = p`. -/
@[simp, grind =] theorem symm_apply_apply (e : MonadicOSIso P X) (p : P) : e.symm (e p) = p :=
  e.left_inv p

/-- Right inverse cancellation `e (e.symm x) = x`. -/
@[simp, grind =] theorem apply_symm_apply (e : MonadicOSIso P X) (x : X) : e (e.symm x) = x :=
  e.right_inv x

/-- Composition `MonadicOSMap.comp e.invMonadicOSMap e.toMonadicOSMap` is `MonadicOSMap.id P`. -/
@[simp] theorem symm_comp_toMonadicOSMap (e : MonadicOSIso P X) :
    MonadicOSMap.comp e.invMonadicOSMap e.toMonadicOSMap = MonadicOSMap.id P :=
  MonadicOSMap.ext e.left_inv

/-- Composition `MonadicOSMap.comp e.toMonadicOSMap e.invMonadicOSMap` is `MonadicOSMap.id X`. -/
@[simp] theorem toMonadicOSMap_comp_symm (e : MonadicOSIso P X) :
    MonadicOSMap.comp e.toMonadicOSMap e.invMonadicOSMap = MonadicOSMap.id X :=
  MonadicOSMap.ext e.right_inv

/-- Transitivity of `MonadicOSIso`. -/
protected def trans (e₁ : MonadicOSIso P X) (e₂ : MonadicOSIso X Y) : MonadicOSIso P Y :=
  ⟨MonadicOSMap.comp e₂.toMonadicOSMap e₁.toMonadicOSMap,
    MonadicOSMap.comp e₁.invMonadicOSMap e₂.invMonadicOSMap,
    fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Every `MonadicOSIso` preserves and reflects orthogonality. -/
@[simp, grind =] theorem map_orth_iff (e : MonadicOSIso P X) {p q : P} :
    orth (e p) (e q) ↔ orth p q :=
  ⟨e.toMonadicOSMap.orth_of_map_orth, fun hpq ↦
    e.invMonadicOSMap.orth_of_map_orth (by simpa only [invMonadicOSMap_apply, symm_apply_apply]
      using hpq)⟩

/-- Promote a bijective `MonadicOSMap` preserving and reflecting `orth` to a `MonadicOSIso`. -/
noncomputable def ofBijectiveOrthIff (φ : MonadicOSMap P X) (hbij : Function.Bijective φ)
    (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) : MonadicOSIso P X :=
  let iso : OSIso P X := OSIso.ofBijectiveOrthIff φ.toOSMap hbij horth
  { toMonadicOSMap := φ
    invMonadicOSMap :=
      { toOSMap := iso.invOSMap
        relImage_preimage' := fun U ↦ by
          let V : ClopenBiorthClosed X := ClopenBiorthClosed.comap iso.invOSMap U
          have hpreV : φ ⁻¹' (V : Set X) = (U : Set P) := by
            ext p
            change iso.invOSMap (φ p) ∈ U ↔ p ∈ U
            have hp : iso.invOSMap (φ p) = p := iso.left_inv p
            rw [hp]
          have hpre_rel : φ ⁻¹' relImage rel (V : Set X) = relImage rel (U : Set P) := by
            rw [← φ.relImage_preimage V, hpreV]
          ext x
          have hx : φ (iso.invOSMap x) = x := iso.right_inv x
          constructor
          · rintro ⟨y, hy, hyx⟩
            have hy_mem : y ∈ (V : Set X) := hy
            have hx_rel : x ∈ relImage rel (V : Set X) := ⟨y, hy_mem, hyx⟩
            have h1 : iso.invOSMap x ∈ φ ⁻¹' relImage rel (V : Set X) := by
              change φ (iso.invOSMap x) ∈ relImage rel (V : Set X)
              rwa [hx]
            rwa [hpre_rel] at h1
          · intro hx_rel
            have h1 : iso.invOSMap x ∈ φ ⁻¹' relImage rel (V : Set X) := by
              rwa [hpre_rel]
            have hx_relV : x ∈ relImage rel (V : Set X) := by
              change φ (iso.invOSMap x) ∈ relImage rel (V : Set X) at h1
              rwa [hx] at h1
            exact hx_relV }
    left_inv := iso.left_inv
    right_inv := iso.right_inv }

/-- Coercing `MonadicOSIso.ofBijectiveOrthIff` yields `φ`. -/
@[simp, grind =] theorem coe_ofBijectiveOrthIff (φ : MonadicOSMap P X)
    (hbij : Function.Bijective φ) (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) :
    (ofBijectiveOrthIff φ hbij horth : P → X) = φ := rfl

/-- Pointwise evaluation of `MonadicOSIso.ofBijectiveOrthIff`. -/
@[simp, grind =] theorem ofBijectiveOrthIff_apply (φ : MonadicOSMap P X)
    (hbij : Function.Bijective φ) (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) (p : P) :
    ofBijectiveOrthIff φ hbij horth p = φ p := rfl

/-- Underlying forward `MonadicOSMap` of `MonadicOSIso.ofBijectiveOrthIff` is `φ`. -/
@[simp] theorem toMonadicOSMap_ofBijectiveOrthIff (φ : MonadicOSMap P X)
    (hbij : Function.Bijective φ) (horth : ∀ p q : P, orth (φ p) (φ q) ↔ orth p q) :
    (ofBijectiveOrthIff φ hbij horth).toMonadicOSMap = φ := rfl

end MonadicOSIso

section MonadicOSEval

variable {X : Type*} [MonadicOrthospace X]

variable (X) in
/-- Spatial evaluation monadic orthospace morphism $g_X : X \to \mathcal{F}(\mathcal{C}(X))$. -/
def osEvalMonadicMap : MonadicOSMap X (ProperFilter (ClopenBiorthClosed X)) where
  toOSMap := osEvalMap X
  relImage_preimage' V := by
    obtain ⟨U₀, hU₀⟩ := exists_goldblattSet_of_isClopenBiorthClosed V.isClopenBiorthClosed_coe
    have hV_eq : (V : Set (ProperFilter (ClopenBiorthClosed X))) = goldblattSet U₀ := hU₀
    have hpre : osEvalMap X ⁻¹' (V : Set (ProperFilter (ClopenBiorthClosed X))) =
        (U₀ : Set X) := by
      ext x
      change osEvalMap X x ∈ (V : Set (ProperFilter (ClopenBiorthClosed X))) ↔ x ∈ U₀
      rw [hV_eq, mem_goldblattSet_iff, mem_osEvalMap_iff]
    have hLHS : relImage rel (osEvalMap X ⁻¹' (V : Set (ProperFilter (ClopenBiorthClosed X)))) =
        relImage rel (U₀ : Set X) := by
      rw [hpre]
    have hRHS : osEvalMap X ⁻¹' relImage rel (V : Set (ProperFilter (ClopenBiorthClosed X))) =
        relImage rel (U₀ : Set X) := by
      rw [hV_eq, relImage_goldblattSet]
      ext y
      change osEvalMap X y ∈ goldblattSet (quant U₀) ↔ y ∈ relImage rel (U₀ : Set X)
      rw [mem_goldblattSet_iff, mem_osEvalMap_iff, ClopenBiorthClosed.mem_quant_iff]
      rfl
    exact hLHS.trans hRHS.symm

/-- Coercing `osEvalMonadicMap X` to an `OSMap` yields `osEvalMap X`. -/
@[simp] theorem toOSMap_osEvalMonadicMap :
    (osEvalMonadicMap X).toOSMap = osEvalMap X := rfl

/-- Coercing `osEvalMonadicMap X` to a function yields `osEvalMap X`. -/
@[simp] theorem coe_osEvalMonadicMap :
    (osEvalMonadicMap X : X → ProperFilter (ClopenBiorthClosed X)) = osEvalMap X := rfl

/-- Pointwise evaluation of `osEvalMonadicMap X` at `x` is `osEvalFilter x`. -/
@[simp, grind =] theorem osEvalMonadicMap_apply (x : X) :
    osEvalMonadicMap X x = osEvalFilter x := rfl

/-- Membership in `osEvalMonadicMap X x` is `x ∈ U`. -/
@[grind =] theorem mem_osEvalMonadicMap_iff {x : X} {U : ClopenBiorthClosed X} :
    U ∈ osEvalMonadicMap X x ↔ x ∈ U := Iff.rfl

/-- `osEvalMonadicMap X` is an order embedding. -/
theorem osEvalMonadicMap_le_iff {x y : X} :
    osEvalMonadicMap X x ≤ osEvalMonadicMap X y ↔ x ≤ y := osEvalMap_le_iff

variable (X) in
/-- `osEvalMonadicMap X` is injective for every monadic orthospace `X`. -/
theorem osEvalMonadicMap_injective : Function.Injective (osEvalMonadicMap X) :=
  osEvalMap_injective X

/-- `osEvalMonadicMap X` preserves and reflects orthogonality. -/
theorem osEvalMonadicMap_orth_iff {x y : X} :
    orth (osEvalMonadicMap X x) (osEvalMonadicMap X y) ↔ orth x y := osEvalMap_orth_iff

variable (X) in
/-- `osEvalMonadicMap X` is a closed topological embedding for every monadic orthospace `X`. -/
theorem isClosedEmbedding_osEvalMonadicMap :
    Topology.IsClosedEmbedding (osEvalMonadicMap X) :=
  isClosedEmbedding_osEvalMap X

variable (X) in
/-- `osEvalMonadicMap X` is a topological embedding for every monadic orthospace `X`. -/
theorem isEmbedding_osEvalMonadicMap : Topology.IsEmbedding (osEvalMonadicMap X) :=
  isEmbedding_osEvalMap X

/-- Upgrade `osEvalMonadicMap X` to $g_X : X \cong \mathcal{F}(\mathcal{C}(X))$ when
`IsOrthoSober X`. -/
noncomputable def osEvalMonadicIsoOfOrthoSober (h : IsOrthoSober X) :
    MonadicOSIso X (ProperFilter (ClopenBiorthClosed X)) :=
  MonadicOSIso.ofBijectiveOrthIff (osEvalMonadicMap X)
    (isOrthoSober_iff_bijective_osEvalMap.mp h) (fun _ _ ↦ osEvalMonadicMap_orth_iff)

/-- Underlying forward `MonadicOSMap` of `osEvalMonadicIsoOfOrthoSober h` is
`osEvalMonadicMap X`. -/
@[simp] theorem toMonadicOSMap_osEvalMonadicIsoOfOrthoSober (h : IsOrthoSober X) :
    (osEvalMonadicIsoOfOrthoSober h).toMonadicOSMap = osEvalMonadicMap X := rfl

end MonadicOSEval

/-! ### Functoriality, bundled categories `MonadicOLCat` and `MonadicOSCat`, adjunction, and
duality -/

section MonadicFunctoriality

variable {L M N : Type*} [MonadicOrtholattice L] [MonadicOrtholattice M] [MonadicOrtholattice N]
  {P X Y : Type*} [MonadicOrthospace P] [MonadicOrthospace X] [MonadicOrthospace Y]

/-- Contravariant Goldblatt morphism $\mathcal{F}(f) : \mathcal{F}(M) \to \mathcal{F}(L)$ for
a monadic ortholattice homomorphism `f : MonadicOrtholatticeHom L M`. -/
def ProperFilter.comapMonadicOSMap (f : MonadicOrtholatticeHom L M) :
    MonadicOSMap (ProperFilter M) (ProperFilter L) where
  toOSMap := ProperFilter.comapOSMap f.toOrtholatticeHom
  relImage_preimage' U := by
    obtain ⟨a, hU⟩ := exists_goldblattSet_of_isClopenBiorthClosed U.isClopenBiorthClosed_coe
    have hpre : ProperFilter.comapOSMap f.toOrtholatticeHom ⁻¹' (U : Set (ProperFilter L)) =
        goldblattSet (f a) := by
      ext y; change ProperFilter.comapOSMap f.toOrtholatticeHom y ∈ (U : Set (ProperFilter L)) ↔
        y ∈ goldblattSet (f a)
      rw [hU]; rfl
    have hpre_quant :
        ProperFilter.comapOSMap f.toOrtholatticeHom ⁻¹' relImage rel (U : Set (ProperFilter L)) =
          goldblattSet (f (quant a)) := by
      rw [hU, relImage_goldblattSet]
      ext y; rfl
    change relImage rel
        (ProperFilter.comapOSMap f.toOrtholatticeHom ⁻¹' (U : Set (ProperFilter L))) =
      ProperFilter.comapOSMap f.toOrtholatticeHom ⁻¹' relImage rel (U : Set (ProperFilter L))
    rw [hpre, hpre_quant, relImage_goldblattSet, f.map_quant]

/-- Underlying `OSMap` of `ProperFilter.comapMonadicOSMap f` is `ProperFilter.comapOSMap
f.toOrtholatticeHom`. -/
@[simp] theorem ProperFilter.toOSMap_comapMonadicOSMap (f : MonadicOrtholatticeHom L M) :
    (ProperFilter.comapMonadicOSMap f).toOSMap =
      ProperFilter.comapOSMap f.toOrtholatticeHom := rfl

/-- Pointwise evaluation of `ProperFilter.comapMonadicOSMap f` is
`ProperFilter.comap f.toOrtholatticeHom`. -/
@[simp, grind =] theorem ProperFilter.comapMonadicOSMap_apply (f : MonadicOrtholatticeHom L M)
    (y : ProperFilter M) :
    ProperFilter.comapMonadicOSMap f y = ProperFilter.comap f.toOrtholatticeHom y := rfl

/-- Membership characterization for `ProperFilter.comapMonadicOSMap f y`. -/
@[grind =] theorem ProperFilter.mem_comapMonadicOSMap_iff {f : MonadicOrtholatticeHom L M}
    {y : ProperFilter M} {a : L} : a ∈ ProperFilter.comapMonadicOSMap f y ↔ f a ∈ y := Iff.rfl

variable (L) in
/-- Functorial identity law for `ProperFilter.comapMonadicOSMap`. -/
@[simp] theorem ProperFilter.comapMonadicOSMap_id :
    ProperFilter.comapMonadicOSMap (MonadicOrtholatticeHom.id L) =
      MonadicOSMap.id (ProperFilter L) := by ext y a; rfl

/-- Contravariant composition law for `ProperFilter.comapMonadicOSMap`. -/
theorem ProperFilter.comapMonadicOSMap_comp (g : MonadicOrtholatticeHom M N)
    (f : MonadicOrtholatticeHom L M) :
    ProperFilter.comapMonadicOSMap (g.comp f) =
      MonadicOSMap.comp (ProperFilter.comapMonadicOSMap f)
        (ProperFilter.comapMonadicOSMap g) := by
  ext z a; rfl

/-- Pullback monadic ortholattice homomorphism $\mathcal{C}(\phi) :
\mathcal{C}(X) \to \mathcal{C}(P)$ induced by `φ : MonadicOSMap P X`. -/
def ClopenBiorthClosed.monadicComap (φ : MonadicOSMap P X) :
    MonadicOrtholatticeHom (ClopenBiorthClosed X) (ClopenBiorthClosed P) where
  toOrtholatticeHom := ClopenBiorthClosed.comap φ.toOSMap
  map_quant' U := SetLike.coe_injective <| by
    change φ ⁻¹' relImage rel (U : Set X) = relImage rel (φ ⁻¹' (U : Set X))
    exact (φ.relImage_preimage U).symm

/-- Underlying `OrtholatticeHom` of `ClopenBiorthClosed.monadicComap φ` is
`ClopenBiorthClosed.comap φ.toOSMap`. -/
@[simp] theorem ClopenBiorthClosed.toOrtholatticeHom_monadicComap (φ : MonadicOSMap P X) :
    (ClopenBiorthClosed.monadicComap φ).toOrtholatticeHom =
      ClopenBiorthClosed.comap φ.toOSMap := rfl

/-- Underlying set of `ClopenBiorthClosed.monadicComap φ U` is `φ ⁻¹' (U : Set X)`. -/
@[simp, grind =] theorem ClopenBiorthClosed.coe_monadicComap (φ : MonadicOSMap P X)
    (U : ClopenBiorthClosed X) :
    ((ClopenBiorthClosed.monadicComap φ U : ClopenBiorthClosed P) : Set P) =
      φ ⁻¹' (U : Set X) := rfl

/-- Membership in `ClopenBiorthClosed.monadicComap φ U` is `φ p ∈ U`. -/
@[simp, grind =] theorem ClopenBiorthClosed.mem_monadicComap_iff {φ : MonadicOSMap P X}
    {U : ClopenBiorthClosed X} {p : P} :
    p ∈ ClopenBiorthClosed.monadicComap φ U ↔ φ p ∈ U := Iff.rfl

variable (X) in
/-- Functorial identity law for `ClopenBiorthClosed.monadicComap`. -/
@[simp] theorem ClopenBiorthClosed.monadicComap_id :
    ClopenBiorthClosed.monadicComap (MonadicOSMap.id X) =
      MonadicOrtholatticeHom.id (ClopenBiorthClosed X) := by ext U x; rfl

/-- Contravariant composition law for `ClopenBiorthClosed.monadicComap`. -/
theorem ClopenBiorthClosed.monadicComap_comp (ψ : MonadicOSMap X Y) (φ : MonadicOSMap P X) :
    ClopenBiorthClosed.monadicComap (MonadicOSMap.comp ψ φ) =
      (ClopenBiorthClosed.monadicComap φ).comp (ClopenBiorthClosed.monadicComap ψ) := by
  ext U p; rfl

/-- Naturality of `osEvalMonadicMap` with respect to `φ : MonadicOSMap P X`. -/
theorem osEvalMonadicMap_naturality (φ : MonadicOSMap P X) :
    MonadicOSMap.comp (ProperFilter.comapMonadicOSMap (ClopenBiorthClosed.monadicComap φ))
        (osEvalMonadicMap P) =
      MonadicOSMap.comp (osEvalMonadicMap X) φ := by ext p U; rfl

end MonadicFunctoriality

/-- Bundled category $\mathsf{mOL}$ of monadic ortholattices and homomorphisms. -/
structure MonadicOLCat : Type (u + 1) where
  /-- Bundle a type equipped with a `MonadicOrtholattice` instance as an object of
  `MonadicOLCat`. -/
  of ::
  /-- Underlying carrier type of an object of `MonadicOLCat`. -/
  carrier : Type u
  /-- Underlying `MonadicOrtholattice` structure on `carrier`. -/
  [str : MonadicOrtholattice carrier]

attribute [instance] MonadicOLCat.str

namespace MonadicOLCat

/-- Coerce an object of `MonadicOLCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort MonadicOLCat.{u} (Type u) := ⟨MonadicOLCat.carrier⟩
attribute [coe] MonadicOLCat.carrier

/-- Morphisms in `MonadicOLCat`, wrapping `MonadicOrtholatticeHom`. -/
@[ext] structure Hom (L M : MonadicOLCat.{u}) : Type u where
  /-- Wrap a `MonadicOrtholatticeHom` into `MonadicOLCat.Hom`. -/
  mk ::
  /-- Underlying `MonadicOrtholatticeHom`. -/
  hom' : MonadicOrtholatticeHom L M

/-- `LargeCategory` instance on `MonadicOLCat`. -/
instance instLargeCategory : LargeCategory.{u} MonadicOLCat.{u} where
  Hom := Hom; id L := ⟨MonadicOrtholatticeHom.id L⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `MonadicOLCat`. -/
instance instConcreteCategory :
    ConcreteCategory MonadicOLCat.{u} (fun L M ↦ MonadicOrtholatticeHom L M) where
  hom f := f.hom'; ofHom f := ⟨f⟩

/-- Extract the underlying `MonadicOrtholatticeHom` from a morphism in `MonadicOLCat`. -/
abbrev Hom.hom {L M : MonadicOLCat.{u}} (f : L ⟶ M) : MonadicOrtholatticeHom L M :=
  ConcreteCategory.hom (C := MonadicOLCat.{u}) f

/-- Bundle a `MonadicOrtholatticeHom` as a morphism in `MonadicOLCat`. -/
abbrev ofHom {L M : Type u} [MonadicOrtholattice L] [MonadicOrtholattice M]
    (f : MonadicOrtholatticeHom L M) : of L ⟶ of M :=
  ConcreteCategory.ofHom (C := MonadicOLCat.{u}) (X := of L) (Y := of M) f

/-- Pointwise extensionality for morphisms in `MonadicOLCat`. -/
@[ext] theorem ext {L M : MonadicOLCat.{u}} {f g : L ⟶ M} (w : ∀ a : L, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Underlying `MonadicOrtholatticeHom` of `𝟙 L`. -/
@[simp] theorem hom_id {L : MonadicOLCat.{u}} : Hom.hom (𝟙 L) = MonadicOrtholatticeHom.id L := rfl

/-- Underlying `MonadicOrtholatticeHom` of `f ≫ g`. -/
@[simp] theorem hom_comp {L M N : MonadicOLCat.{u}} (f : L ⟶ M) (g : M ⟶ N) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl

/-- Construct an isomorphism `L ≅ M` in `MonadicOLCat` from a `MonadicOrtholatticeIso L M`. -/
@[simps] def Iso.mk {L M : MonadicOLCat.{u}} (e : MonadicOrtholatticeIso L M) : L ≅ M where
  hom := Hom.mk e.toMonadicOrtholatticeHom; inv := Hom.mk e.symm.toMonadicOrtholatticeHom
  hom_inv_id := ext e.symm_apply_apply; inv_hom_id := ext e.apply_symm_apply

/-- Promote a `MonadicOrtholatticeIso L M` on types to `of L ≅ of M` in `MonadicOLCat`. -/
def isoOfMonadicOrtholatticeIso {L M : Type u} [MonadicOrtholattice L] [MonadicOrtholattice M]
    (e : MonadicOrtholatticeIso L M) : of L ≅ of M := Iso.mk e

/-- Extract a `MonadicOrtholatticeIso L M` from an isomorphism `L ≅ M` in `MonadicOLCat`. -/
noncomputable def monadicOrtholatticeIsoOfIso {L M : MonadicOLCat.{u}} (e : L ≅ M) :
    MonadicOrtholatticeIso L M :=
  MonadicOrtholatticeIso.ofBijective e.hom.hom'
    ⟨fun a b h ↦ by
        have ha := congrArg (fun k : L ⟶ L ↦ k a) e.hom_inv_id
        have hb := congrArg (fun k : L ⟶ L ↦ k b) e.hom_inv_id
        dsimp at ha hb; rw [← ha, ← hb]; exact congrArg e.inv h,
      fun b ↦ ⟨e.inv b, congrArg (fun k : M ⟶ M ↦ k b) e.inv_hom_id⟩⟩

/-- In `MonadicOLCat`, a morphism is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective {L M : MonadicOLCat.{u}} (f : L ⟶ M) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨fun a b h ↦ ?_, fun b ↦ ⟨inv f b, by simp⟩⟩,
    fun hbij ↦ (Iso.mk (MonadicOrtholatticeIso.ofBijective f.hom' hbij)).isIso_hom⟩
  have ha : (f ≫ inv f) a = a := by simp
  have hb : (f ≫ inv f) b = b := by simp
  rw [← ha, ← hb]; exact congrArg (inv f) h

end MonadicOLCat

/-- Bundled category $\mathsf{mOS}$ of monadic orthospaces and monadic orthospace morphisms. -/
structure MonadicOSCat : Type (u + 1) where
  /-- Bundle a type equipped with a `MonadicOrthospace` instance as an object of
  `MonadicOSCat`. -/
  of ::
  /-- Underlying carrier type of an object of `MonadicOSCat`. -/
  carrier : Type u
  /-- Underlying `MonadicOrthospace` structure on `carrier`. -/
  [str : MonadicOrthospace carrier]

attribute [instance] MonadicOSCat.str

namespace MonadicOSCat

/-- Coerce an object of `MonadicOSCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort MonadicOSCat.{u} (Type u) := ⟨MonadicOSCat.carrier⟩
attribute [coe] MonadicOSCat.carrier

/-- Morphisms in `MonadicOSCat`, wrapping `MonadicOSMap`. -/
@[ext] structure Hom (P X : MonadicOSCat.{u}) : Type u where
  /-- Wrap a `MonadicOSMap` into `MonadicOSCat.Hom`. -/
  mk ::
  /-- Underlying `MonadicOSMap`. -/
  hom' : MonadicOSMap P X

/-- `LargeCategory` instance on `MonadicOSCat`. -/
instance instLargeCategory : LargeCategory.{u} MonadicOSCat.{u} where
  Hom := Hom; id X := ⟨MonadicOSMap.id X⟩; comp f g := ⟨MonadicOSMap.comp g.hom' f.hom'⟩

/-- `ConcreteCategory` instance on `MonadicOSCat`. -/
instance instConcreteCategory :
    ConcreteCategory MonadicOSCat.{u} (fun P X ↦ MonadicOSMap P X) where
  hom f := f.hom'; ofHom φ := ⟨φ⟩

/-- Extract the underlying `MonadicOSMap` from a morphism in `MonadicOSCat`. -/
abbrev Hom.hom {P X : MonadicOSCat.{u}} (f : P ⟶ X) : MonadicOSMap P X :=
  ConcreteCategory.hom (C := MonadicOSCat.{u}) f

/-- Bundle a `MonadicOSMap` as a morphism in `MonadicOSCat`. -/
abbrev ofHom {P X : Type u} [MonadicOrthospace P] [MonadicOrthospace X]
    (φ : MonadicOSMap P X) : of P ⟶ of X :=
  ConcreteCategory.ofHom (C := MonadicOSCat.{u}) (X := of P) (Y := of X) φ

/-- Pointwise extensionality for morphisms in `MonadicOSCat`. -/
@[ext] theorem ext {P X : MonadicOSCat.{u}} {f g : P ⟶ X} (w : ∀ p : P, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Underlying `MonadicOSMap` of `𝟙 X`. -/
@[simp] theorem hom_id {X : MonadicOSCat.{u}} : Hom.hom (𝟙 X) = MonadicOSMap.id X := rfl

/-- Underlying `MonadicOSMap` of `f ≫ g`. -/
@[simp] theorem hom_comp {P X Y : MonadicOSCat.{u}} (f : P ⟶ X) (g : X ⟶ Y) :
    Hom.hom (f ≫ g) = MonadicOSMap.comp (Hom.hom g) (Hom.hom f) := rfl

/-- Construct an isomorphism `P ≅ X` in `MonadicOSCat` from a `MonadicOSIso P X`. -/
@[simps] def Iso.mk {P X : MonadicOSCat.{u}} (e : MonadicOSIso P X) : P ≅ X where
  hom := Hom.mk e.toMonadicOSMap; inv := Hom.mk e.invMonadicOSMap
  hom_inv_id := ext e.left_inv; inv_hom_id := ext e.right_inv

/-- Promote a `MonadicOSIso P X` on types to `of P ≅ of X` in `MonadicOSCat`. -/
def isoOfMonadicOSIso {P X : Type u} [MonadicOrthospace P] [MonadicOrthospace X]
    (e : MonadicOSIso P X) : of P ≅ of X := Iso.mk e

/-- Extract a `MonadicOSIso P X` from a categorical isomorphism `P ≅ X` in `MonadicOSCat`. -/
def monadicOSIsoOfIso {P X : MonadicOSCat.{u}} (e : P ≅ X) : MonadicOSIso P X where
  toMonadicOSMap := e.hom.hom'; invMonadicOSMap := e.inv.hom'
  left_inv p := congrArg (fun k : P ⟶ P ↦ k p) e.hom_inv_id
  right_inv x := congrArg (fun k : X ⟶ X ↦ k x) e.inv_hom_id

/-- Underlying `Equiv` between carrier types induced by `e : P ≅ X` in `MonadicOSCat`. -/
def equivOfIso {P X : MonadicOSCat.{u}} (e : P ≅ X) : P ≃ X where
  toFun := e.hom; invFun := e.inv
  left_inv p := congrArg (fun k : P ⟶ P ↦ k p) e.hom_inv_id
  right_inv x := congrArg (fun k : X ⟶ X ↦ k x) e.inv_hom_id

/-- In `MonadicOSCat`, `f : P ⟶ X` is an isomorphism iff it is bijective and preserves/reflects
`orth`. -/
theorem isIso_iff_bijective_and_orth_iff {P X : MonadicOSCat.{u}} (f : P ⟶ X) :
    IsIso f ↔ Function.Bijective f ∧ ∀ p q : P, orth (f p) (f q) ↔ orth p q :=
  ⟨fun _ ↦ ⟨(equivOfIso (asIso f)).bijective, fun _ _ ↦ (monadicOSIsoOfIso (asIso f)).map_orth_iff⟩,
    fun ⟨hbij, horth⟩ ↦ (Iso.mk (MonadicOSIso.ofBijectiveOrthIff f.hom' hbij horth)).isIso_hom⟩

end MonadicOSCat

/-- Contravariant Goldblatt functor $\mathcal{F} : \mathsf{mOL} \to \mathsf{mOS}^{\mathrm{op}}$. -/
def mOLToMOSOp : MonadicOLCat.{u} ⥤ (MonadicOSCat.{u})ᵒᵖ where
  obj L := op (MonadicOSCat.of (ProperFilter L))
  map f := Quiver.Hom.op (MonadicOSCat.Hom.mk (ProperFilter.comapMonadicOSMap f.hom') : _ ⟶ _)
  map_id _ := by
    apply Quiver.Hom.unop_inj; apply MonadicOSCat.Hom.ext
    exact ProperFilter.comapMonadicOSMap_id _
  map_comp f g := by
    apply Quiver.Hom.unop_inj; apply MonadicOSCat.Hom.ext
    exact ProperFilter.comapMonadicOSMap_comp g.hom' f.hom'

/-- Contravariant clopen bi-orthogonal functor $\mathcal{C} : \mathsf{mOS}^{\mathrm{op}} \to
\mathsf{mOL}$. -/
def mOSOpToMOL : (MonadicOSCat.{u})ᵒᵖ ⥤ MonadicOLCat.{u} where
  obj X := MonadicOLCat.of (ClopenBiorthClosed (X.unop : Type u))
  map φ := MonadicOLCat.Hom.mk (ClopenBiorthClosed.monadicComap φ.unop.hom')
  map_id _ := by apply MonadicOLCat.Hom.ext; exact ClopenBiorthClosed.monadicComap_id _
  map_comp φ ψ := by
    apply MonadicOLCat.Hom.ext
    exact ClopenBiorthClosed.monadicComap_comp φ.unop.hom' ψ.unop.hom'

/-- Goldblatt's unit natural isomorphism $h : 1_{\mathsf{mOL}} \cong \mathcal{C}\mathcal{F}$. -/
noncomputable def mOLUnitIso : 𝟭 MonadicOLCat.{u} ≅ mOLToMOSOp.{u} ⋙ mOSOpToMOL.{u} :=
  NatIso.ofComponents (fun L ↦ MonadicOLCat.Iso.mk (goldblattClopenMonadicIso L))
    (fun _ ↦ MonadicOLCat.ext fun _ ↦ ClopenBiorthClosed.ext fun _ ↦ Iff.rfl)

/-- Spatial evaluation counit natural transformation $g^{\mathrm{op}} :
\mathcal{F}\mathcal{C} \longrightarrow 1_{\mathsf{mOS}^{\mathrm{op}}}$. -/
def mOSCounitNatTrans : mOSOpToMOL.{u} ⋙ mOLToMOSOp.{u} ⟶ 𝟭 (MonadicOSCat.{u})ᵒᵖ where
  app X := Quiver.Hom.op (MonadicOSCat.Hom.mk (osEvalMonadicMap (X.unop : Type u)) : _ ⟶ _)
  naturality _ _ φ := by
    apply Quiver.Hom.unop_inj; apply MonadicOSCat.Hom.ext
    exact osEvalMonadicMap_naturality φ.unop.hom'

section MonadicAdjunctionHomSet

variable {L' L X' X : Type*} [MonadicOrtholattice L'] [MonadicOrtholattice L]
  [MonadicOrthospace X'] [MonadicOrthospace X]

/-- Right-transpose $f^-(x) = \{a \in L \mid x \in f(a)\} = (\mathcal{F}(f) \circ g_X)(x)$. -/
def mOLMOSHomMinus (f : MonadicOrtholatticeHom L (ClopenBiorthClosed X)) :
    MonadicOSMap X (ProperFilter L) :=
  MonadicOSMap.comp (ProperFilter.comapMonadicOSMap f) (osEvalMonadicMap X)

/-- Membership formula $a \in f^-(x) \iff x \in f(a)$. -/
@[simp, grind =] theorem mem_mOLMOSHomMinus_iff
    {f : MonadicOrtholatticeHom L (ClopenBiorthClosed X)} {x : X} {a : L} :
    a ∈ mOLMOSHomMinus f x ↔ x ∈ f a := Iff.rfl

/-- Factorization identity $f^- = \mathcal{F}(f) \circ g_X$. -/
theorem mOLMOSHomMinus_eq_comp (f : MonadicOrtholatticeHom L (ClopenBiorthClosed X)) :
    mOLMOSHomMinus f =
      MonadicOSMap.comp (ProperFilter.comapMonadicOSMap f) (osEvalMonadicMap X) := rfl

/-- Left-transpose $\phi^+(a) = \{x \in X \mid a \in \phi(x)\} = (\mathcal{C}(\phi) \circ
h_L)(a)$. -/
def mOLMOSHomPlus (φ : MonadicOSMap X (ProperFilter L)) :
    MonadicOrtholatticeHom L (ClopenBiorthClosed X) :=
  (ClopenBiorthClosed.monadicComap φ).comp (goldblattClopenMonadicHom L)

/-- Membership formula $x \in \phi^+(a) \iff a \in \phi(x)$. -/
@[simp, grind =] theorem mem_mOLMOSHomPlus_iff {φ : MonadicOSMap X (ProperFilter L)} {a : L}
    {x : X} : x ∈ mOLMOSHomPlus φ a ↔ a ∈ φ x := Iff.rfl

/-- Underlying set of `mOLMOSHomPlus φ a` is `{x : X | a ∈ φ x}`. -/
@[simp, grind =] theorem coe_mOLMOSHomPlus (φ : MonadicOSMap X (ProperFilter L)) (a : L) :
    ((mOLMOSHomPlus φ a : ClopenBiorthClosed X) : Set X) = {x : X | a ∈ φ x} := rfl

/-- Factorization identity $\phi^+ = \mathcal{C}(\phi) \circ h_L$. -/
theorem mOLMOSHomPlus_eq_comp (φ : MonadicOSMap X (ProperFilter L)) :
    mOLMOSHomPlus φ =
      (ClopenBiorthClosed.monadicComap φ).comp (goldblattClopenMonadicHom L) := rfl

/-- Mutual inverse law $(f^-)^+ = f$. -/
@[simp] theorem mOLMOSHomPlus_mOLMOSHomMinus
    (f : MonadicOrtholatticeHom L (ClopenBiorthClosed X)) :
    mOLMOSHomPlus (mOLMOSHomMinus f) = f := by ext a x; rfl

/-- Mutual inverse law $(\phi^+)^- = \phi$. -/
@[simp] theorem mOLMOSHomMinus_mOLMOSHomPlus (φ : MonadicOSMap X (ProperFilter L)) :
    mOLMOSHomMinus (mOLMOSHomPlus φ) = φ := by ext x a; rfl

/-- Naturality $(\alpha \circ \psi)^+ = \mathcal{C}(\psi) \circ \alpha^+$ in `X`. -/
theorem mOLMOSHomPlus_comp_monadicOSMap (ψ : MonadicOSMap X' X)
    (α : MonadicOSMap X (ProperFilter L)) :
    mOLMOSHomPlus (MonadicOSMap.comp α ψ) =
      (ClopenBiorthClosed.monadicComap ψ).comp (mOLMOSHomPlus α) := by ext a x'; rfl

/-- Naturality $(\mathcal{F}(f) \circ \alpha)^+ = \alpha^+ \circ f$ in `L`. -/
theorem mOLMOSHomPlus_comapMonadicOSMap_comp (f : MonadicOrtholatticeHom L' L)
    (α : MonadicOSMap X (ProperFilter L)) :
    mOLMOSHomPlus (MonadicOSMap.comp (ProperFilter.comapMonadicOSMap f) α) =
      (mOLMOSHomPlus α).comp f := by ext b x; rfl

variable (L X) in
/-- Hom-set bijection $\mathrm{Hom}_{\mathsf{mOL}}(L, \mathcal{C}(X)) \simeq
\mathrm{Hom}_{\mathsf{mOS}}(X, \mathcal{F}(L))$ given by $(\,\cdot\,)^-$ and $(\,\cdot\,)^+$. -/
def mOLMOSHomEquiv :
    MonadicOrtholatticeHom L (ClopenBiorthClosed X) ≃ MonadicOSMap X (ProperFilter L) where
  toFun := mOLMOSHomMinus; invFun := mOLMOSHomPlus
  left_inv := mOLMOSHomPlus_mOLMOSHomMinus; right_inv := mOLMOSHomMinus_mOLMOSHomPlus

/-- Forward evaluation of `mOLMOSHomEquiv` is `mOLMOSHomMinus`. -/
@[simp, grind =] theorem mOLMOSHomEquiv_apply
    (f : MonadicOrtholatticeHom L (ClopenBiorthClosed X)) :
    mOLMOSHomEquiv L X f = mOLMOSHomMinus f := rfl

/-- Inverse evaluation of `mOLMOSHomEquiv` is `mOLMOSHomPlus`. -/
@[simp, grind =] theorem mOLMOSHomEquiv_symm_apply (φ : MonadicOSMap X (ProperFilter L)) :
    (mOLMOSHomEquiv L X).symm φ = mOLMOSHomPlus φ := rfl

end MonadicAdjunctionHomSet

/-- Categorical dual adjunction $\mathcal{F} \dashv \mathcal{C}$ between `MonadicOLCat` and
`(MonadicOSCat)ᵒᵖ`. -/
noncomputable def mOLMOSAdjunction : mOLToMOSOp.{u} ⊣ mOSOpToMOL.{u} :=
  Adjunction.mk'
    { homEquiv := fun _ _ ↦
        { toFun := fun φ ↦ MonadicOLCat.Hom.mk (mOLMOSHomPlus φ.unop.hom')
          invFun := fun f ↦
            Quiver.Hom.op (MonadicOSCat.Hom.mk (mOLMOSHomMinus f.hom') : _ ⟶ _)
          left_inv := fun φ ↦ by
            apply Quiver.Hom.unop_inj; apply MonadicOSCat.Hom.ext
            exact mOLMOSHomMinus_mOLMOSHomPlus φ.unop.hom'
          right_inv := fun f ↦ by
            apply MonadicOLCat.Hom.ext; exact mOLMOSHomPlus_mOLMOSHomMinus f.hom' }
      unit := mOLUnitIso.{u}.hom, counit := mOSCounitNatTrans.{u}
      homEquiv_unit := fun {_ _ _} ↦ by apply MonadicOLCat.Hom.ext; rfl
      homEquiv_counit := fun {_ _ _} ↦ by
        apply Quiver.Hom.unop_inj; apply MonadicOSCat.Hom.ext; rfl }

/-- Object property on `MonadicOSCat` selecting ortho-sober monadic orthospaces. -/
def mOSOrthoSoberProp : ObjectProperty MonadicOSCat.{u} := fun X ↦ IsOrthoSober X

/-- Full subcategory $\mathsf{mOSOS}$ of `MonadicOSCat` consisting of ortho-sober monadic
orthospaces. -/
abbrev MonadicOSOSCat : Type (u + 1) := mOSOrthoSoberProp.{u}.FullSubcategory

/-- Contravariant functor $\mathcal{F} : \mathsf{mOL} \to \mathsf{mOSOS}^{\mathrm{op}}$. -/
def mOLToMOSOSOp : MonadicOLCat.{u} ⥤ (MonadicOSOSCat.{u})ᵒᵖ where
  obj L := op ⟨MonadicOSCat.of (ProperFilter L), ProperFilter.isOrthoSober L⟩
  map f := Quiver.Hom.op (ObjectProperty.homMk
    (MonadicOSCat.Hom.mk (ProperFilter.comapMonadicOSMap f.hom')))
  map_id _ := by
    apply Quiver.Hom.unop_inj; apply mOSOrthoSoberProp.hom_ext; apply MonadicOSCat.Hom.ext
    exact ProperFilter.comapMonadicOSMap_id _
  map_comp f g := by
    apply Quiver.Hom.unop_inj; apply mOSOrthoSoberProp.hom_ext; apply MonadicOSCat.Hom.ext
    exact ProperFilter.comapMonadicOSMap_comp g.hom' f.hom'

/-- Contravariant functor $\mathcal{C} : \mathsf{mOSOS}^{\mathrm{op}} \to \mathsf{mOL}$. -/
def mososOpToMOL : (MonadicOSOSCat.{u})ᵒᵖ ⥤ MonadicOLCat.{u} where
  obj X := MonadicOLCat.of (ClopenBiorthClosed (X.unop.obj : Type u))
  map φ := MonadicOLCat.Hom.mk (ClopenBiorthClosed.monadicComap φ.unop.hom.hom')
  map_id _ := by apply MonadicOLCat.Hom.ext; exact ClopenBiorthClosed.monadicComap_id _
  map_comp φ ψ := by
    apply MonadicOLCat.Hom.ext
    exact ClopenBiorthClosed.monadicComap_comp φ.unop.hom.hom' ψ.unop.hom.hom'

/-- Counit natural isomorphism $g^{\mathrm{op}} : \mathcal{F}\mathcal{C} \cong
1_{\mathsf{mOSOS}^{\mathrm{op}}}$ on ortho-sober monadic orthospaces. -/
noncomputable def mososCounitIso :
    mososOpToMOL.{u} ⋙ mOLToMOSOSOp.{u} ≅ 𝟭 (MonadicOSOSCat.{u})ᵒᵖ :=
  NatIso.ofComponents
    (fun X ↦ (mOSOrthoSoberProp.isoMk
      (MonadicOSCat.Iso.mk (osEvalMonadicIsoOfOrthoSober X.unop.property))).op)
    (fun φ ↦ by
      apply Quiver.Hom.unop_inj; apply mOSOrthoSoberProp.hom_ext; apply MonadicOSCat.Hom.ext
      exact osEvalMonadicMap_naturality φ.unop.hom.hom')

/-- Dual equivalence between $\mathsf{mOL}$ and $\mathsf{mOSOS}^{\mathrm{op}}$. -/
noncomputable def mOLEquivMOSOSOp : MonadicOLCat.{u} ≌ (MonadicOSOSCat.{u})ᵒᵖ where
  functor := mOLToMOSOSOp.{u}; inverse := mososOpToMOL.{u}
  unitIso := NatIso.ofComponents (fun L ↦ MonadicOLCat.Iso.mk (goldblattClopenMonadicIso L))
    (fun _ ↦ by apply MonadicOLCat.Hom.ext; ext a; rfl)
  counitIso := mososCounitIso.{u}
  functor_unitIso_comp _ := by
    apply Quiver.Hom.unop_inj; apply mOSOrthoSoberProp.hom_ext; apply MonadicOSCat.Hom.ext
    ext x; rfl

/-- Dual equivalence $(\mathsf{mOL})^{\mathrm{op}} \simeq \mathsf{mOSOS}$. -/
noncomputable def mOLOpEquivMOSOS : (MonadicOLCat.{u})ᵒᵖ ≌ MonadicOSOSCat.{u} :=
  mOLEquivMOSOSOp.{u}.leftOp

/-! ### Non-degenerate intended-domain witness in $\mathsf{mOSOS}$ -/

/-- The Goldblatt monadic orthospace of `BenzeneBoolMOL` belongs to `MonadicOSOSCat`, giving a
non-orthomodular, non-two-valued intended-domain witness whose clopen bi-orthogonal algebra is
isomorphic to `BenzeneBoolMOL`. -/
noncomputable def properFilterBenzeneBoolMOLObj : MonadicOSOSCat.{0} :=
  ⟨MonadicOSCat.of (ProperFilter BenzeneBoolMOL), ProperFilter.isOrthoSober BenzeneBoolMOL⟩

/-- In `properFilterBenzeneBoolMOLObj`, `ClopenBiorthClosed (ProperFilter BenzeneBoolMOL)` is
isomorphic as a monadic ortholattice to `BenzeneBoolMOL`, witnessing non-orthomodularity and
non-degeneracy of $\mathcal{C}(X)$ on an inhabited object of `MonadicOSOSCat`. -/
noncomputable def benzeneBoolMOLClopenIso :
    MonadicOrtholatticeIso BenzeneBoolMOL
      (ClopenBiorthClosed (properFilterBenzeneBoolMOLObj.obj : Type)) :=
  goldblattClopenMonadicIso BenzeneBoolMOL

/-- `properFilterBenzeneBoolMOLObj` is nonempty and its Goldblatt monadic orthospace relation
`rel` is not symmetric, confirming non-degeneracy on a genuine monadic orthospace. -/
theorem exists_rel_not_symm_properFilter_benzeneBoolMOL :
    ∃ x y : ProperFilter BenzeneBoolMOL, rel x y ∧ ¬ rel y x := by
  have ha : BenzeneBoolMOL.mk .a true ≠ ⊥ := fun h ↦ by
    have h1 : BenzeneO6.a = BenzeneO6.bot := congrArg BenzeneBoolMOL.fst h; nomatch h1
  have hb : BenzeneBoolMOL.mk .bot true ≠ ⊥ := fun h ↦ by
    have h2 : true = false := congrArg BenzeneBoolMOL.snd h; nomatch h2
  refine ⟨ProperFilter.principal ha, ProperFilter.principal hb, ?_, ?_⟩
  · rw [ProperFilter.rel_iff]
    rintro c ⟨d, hd, rfl⟩
    change (BenzeneO6.bot, true) ≤ (benzeneQuant d.1, d.2)
    have hd' : (BenzeneO6.a, true) ≤ d := hd
    exact ⟨bot_le, hd'.2⟩
  · rw [ProperFilter.rel_iff]
    intro h
    have hmem : quant (BenzeneBoolMOL.mk .bot true) ∈ ProperFilter.principal ha :=
      h ⟨BenzeneBoolMOL.mk .bot true, ProperFilter.mem_principal_self hb, rfl⟩
    have hmem' : (BenzeneO6.a, true) ≤ quant (BenzeneBoolMOL.mk .bot true) := hmem
    rw [BenzeneBoolMOL.quant_mk] at hmem'
    have hbot : BenzeneO6.a ≤ BenzeneO6.bot := hmem'.1
    nomatch hbot

end Papers.arxiv_2406_06917

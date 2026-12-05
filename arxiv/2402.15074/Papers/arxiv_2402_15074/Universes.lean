module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v1),
   https://arxiv.org/abs/2402.15074v1, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.W.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Setzer's Mahlo Universe and Palmgren-Style Higher-Order Universe Operators

This module formalizes the type-theoretic universe infrastructure and higher-order universe
operator constructions of Section 2 of Yuta Takahashi,
*Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe*
(`arXiv:2402.15074v1`):

1. **Tarski universes and Setzer's Mahlo universe**:
   - `TarskiUniverse`: a universe-polymorphic intensional Tarski-style universe `(U, El)` closed
     under codes for `ℕ`, finite types `Fin n`, dependent products `Π`, dependent sums `Σ`, binary
     sums `⊕`, Martin-Löf well-founded tree types `WType`, and intensional identity types `Id`
     (`idRefl`, `idElim`, `idElim_refl`), unconditionally inhabited by `typeTarskiUniverse` on
     `Type u`.
   - `HasExtensionalId`: separate extensional identity class (`Id^e-in`, `Id^e-el`, `Id^e-eq`)
     encoding `El (idCode a x y) ≃ ULift.{u} (PLift (x = y))`, used strictly in Appendix B.
   - `Fam`, `FirstOrderOp`, `FamOp`: small families `Σ (x : U), El x → U`, first-order operators
     `O := Fam U → Fam U`, and families of first-order operators `Fam O`.
   - `MahloUniverse`: Setzer's Mahlo universe `(𝕄, T_𝕄)` extending `TarskiUniverse` with recursive
     Tarski subuniverses `(SubU f, decodeSub f)` closed under `f : Fam 𝕄 → Fam 𝕄` via restriction
     constructors `res0` and `res1`.
2. **Universe examples and higher-order universe operator**:
   - `universeAboveOp`, `universeAboveCode`, `familyAboveCode`: universes above small families.
   - `superUniverseOp`, `superUniverseCode`, `superUniverseIterCode`: super universes closed under
     a universe operator.
   - `hMahlo`, `fMahlo`, `uMahlo`: the second-order universe operator `u^𝕄 : Fam O → O` reflecting
     indexed families of first-order universe operators.
   - `superViaUMahlo`: iterated super-universe and family-closure codes obtained from `u^𝕄`.

## Main declarations
* `Papers.arxiv_2402_15074.TarskiUniverse`, `Papers.arxiv_2402_15074.HasExtensionalId`
* `Papers.arxiv_2402_15074.typeTarskiUniverse`, `Papers.arxiv_2402_15074.typeHasExtensionalId`
* `Papers.arxiv_2402_15074.Fam`, `Papers.arxiv_2402_15074.FirstOrderOp`,
  `Papers.arxiv_2402_15074.FamOp`
* `Papers.arxiv_2402_15074.MahloUniverse`
* `Papers.arxiv_2402_15074.MahloUniverse.subTarskiUniverse`
* `Papers.arxiv_2402_15074.universeAboveOp`, `Papers.arxiv_2402_15074.superUniverseOp`
* `Papers.arxiv_2402_15074.hMahlo`, `Papers.arxiv_2402_15074.fMahlo`,
  `Papers.arxiv_2402_15074.uMahlo`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Section 2.1 (`\label{sec:mlm}`, lines 296–418): `TarskiUniverse`, `MahloUniverse`,
    `\label{exa:uni}` (`decodeSub_universeAboveCode`, `decodeSub_familyAboveCode`),
    `\label{exa:suni}` (`decodeSub_superUniverse_res0`, `decodeSub_superUniverse_res1`).
  - Section 2.2 (`\label{sec:high}`, lines 426–501): `FirstOrderOp`, `FamOp`,
    `\label{def:uop}` (`hMahlo`, `fMahlo`, `uMahlo`),
    `\label{exa:opu}` (`decodeSub_superViaUMahlo_base`, `decodeSub_superViaUMahlo_fiber`,
    `decodeSub_superViaUMahlo_op_fst`, `decodeSub_superViaUMahlo_op_snd`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

universe u v w w'

/-! ### 1. Tarski Universes and Small Families -/

/-- A universe-polymorphic intensional Tarski universe `(U, El)` closed under codes for `ℕ`, finite
types `Fin n`, dependent products `Π`, dependent sums `Σ`, disjoint sums `⊕`, well-founded tree
types `WType`, and intensional Martin-Löf identity types `Id` (`idRefl`, `idElim`, `idElim_refl`).
-/
class TarskiUniverse (U : Type v) where
  /-- Decoding function mapping each universe code `a : U` to its type `El a : Type u`. -/
  El : U → Type u
  /-- Code `N̂` for the natural numbers. -/
  natCode : U
  /-- Decoding equivalence `El natCode ≃ ℕ`. -/
  natEquiv : El natCode ≃ ℕ
  /-- Code `N̂_n` for the finite type with `n` elements. -/
  finCode : ℕ → U
  /-- Decoding equivalence `El (finCode n) ≃ Fin n`. -/
  finEquiv : ∀ n : ℕ, El (finCode n) ≃ Fin n
  /-- Code `Π̂(a, b)` for dependent function types. -/
  piCode : ∀ a : U, (El a → U) → U
  /-- Decoding equivalence `El (piCode a b) ≃ ∀ x : El a, El (b x)`. -/
  piEquiv : ∀ (a : U) (b : El a → U), El (piCode a b) ≃ ∀ x : El a, El (b x)
  /-- Code `Σ̂(a, b)` for dependent pair types. -/
  sigmaCode : ∀ a : U, (El a → U) → U
  /-- Decoding equivalence `El (sigmaCode a b) ≃ Σ x : El a, El (b x)`. -/
  sigmaEquiv : ∀ (a : U) (b : El a → U), El (sigmaCode a b) ≃ Σ x : El a, El (b x)
  /-- Code `a +̂ b` for binary disjoint sum types. -/
  sumCode : U → U → U
  /-- Decoding equivalence `El (sumCode a b) ≃ El a ⊕ El b`. -/
  sumEquiv : ∀ a b : U, El (sumCode a b) ≃ El a ⊕ El b
  /-- Code `Ŵ(a, b)` for Martin-Löf well-founded tree types. -/
  wCode : ∀ a : U, (El a → U) → U
  /-- Decoding equivalence `El (wCode a b) ≃ WType (fun x : El a ↦ El (b x))`. -/
  wEquiv : ∀ (a : U) (b : El a → U), El (wCode a b) ≃ WType (fun x : El a ↦ El (b x))
  /-- Code `Îd(a, x, y)` for identity types on `El a`. -/
  idCode : ∀ a : U, El a → El a → U
  /-- Introduction constructor `refl` (`Id-in`) for `El (idCode a x x)`. -/
  idRefl : ∀ (a : U) (x : El a), El (idCode a x x)
  /-- Intensional `J`-eliminator (`Id-el`) for `El (idCode a x y)` into `Type u`. -/
  idElim : ∀ (a : U) (C : ∀ x y : El a, El (idCode a x y) → Type u),
    (∀ v : El a, C v v (idRefl a v)) → ∀ {x y : El a} (d : El (idCode a x y)), C x y d
  /-- Intensional computation rule (`Id-eq`) for `idElim` on `idRefl`. -/
  idElim_refl : ∀ (a : U) (C : ∀ x y : El a, El (idCode a x y) → Type u)
    (c : ∀ v : El a, C v v (idRefl a v)) (v : El a), idElim a C c (idRefl a v) = c v

/-- Extensional identity type rules (`Id^e-in`, `Id^e-el`, `Id^e-eq`) for a `TarskiUniverse`,
expressed as a decoding equivalence `El (idCode a x y) ≃ ULift.{u} (PLift (x = y))`. -/
class HasExtensionalId (U : Type v) [TarskiUniverse.{u, v} U] : Type (max u v) where
  /-- Decoding equivalence `El (idCode a x y) ≃ ULift.{u} (PLift (x = y))`. -/
  idEquiv : ∀ (a : U) (x y : TarskiUniverse.El a),
    TarskiUniverse.El (TarskiUniverse.idCode a x y) ≃ ULift.{u} (PLift (x = y))

private theorem eqRec_equiv_symm_apply_aux {α β : Type w} (e : α ≃ β) (P : α → Type w')
    (F : ∀ b : β, P (e.symm b)) (b₀ b₁ : β) (h : b₁ = b₀) :
    Eq.rec (motive := fun a _ ↦ P a) (F b₁) (congrArg e.symm h) = F b₀ := by
  cases h; rfl

/-- Transports computation across an equivalence `e : α ≃ β` along `e.symm_apply_apply`. -/
theorem eqRec_equiv_symm_apply {α β : Type w} (e : α ≃ β) (P : α → Type w')
    (F : ∀ b : β, P (e.symm b)) (b₀ : β) (p : e.symm (e (e.symm b₀)) = e.symm b₀) :
    Eq.rec (motive := fun a _ ↦ P a) (F (e (e.symm b₀))) p = F b₀ := by
  have hp : p = congrArg e.symm (e.apply_symm_apply b₀) := Subsingleton.elim _ _
  rw [hp]
  exact eqRec_equiv_symm_apply_aux e P F b₀ (e (e.symm b₀)) (e.apply_symm_apply b₀)

/-- Canonical Tarski universe structure on `Type u` with identity decoding `El := id`, providing an
unconditional non-degenerate model of `TarskiUniverse.{u, u + 1}` under standard Lean axioms. -/
@[expose, instance_reducible]
def typeTarskiUniverse : TarskiUniverse.{u, u + 1} (Type u) where
  El X := X
  natCode := ULift.{u} ℕ
  natEquiv := Equiv.ulift
  finCode n := ULift.{u} (Fin n)
  finEquiv _ := Equiv.ulift
  piCode A B := ∀ x : A, B x
  piEquiv _ _ := Equiv.refl _
  sigmaCode A B := Σ x : A, B x
  sigmaEquiv _ _ := Equiv.refl _
  sumCode A B := A ⊕ B
  sumEquiv _ _ := Equiv.refl _
  wCode _ B := WType B
  wEquiv _ _ := Equiv.refl _
  idCode _ x y := ULift.{u} (PLift (x = y))
  idRefl _ _ := ULift.up (PLift.up rfl)
  idElim _ _ c _ _ d := match d with | ⟨⟨rfl⟩⟩ => c _
  idElim_refl _ _ _ _ := rfl

/-- Canonical extensional identity structure on `typeTarskiUniverse.{u}`. -/
@[expose, instance_reducible]
def typeHasExtensionalId : @HasExtensionalId.{u, u + 1} (Type u) typeTarskiUniverse :=
  @HasExtensionalId.mk (Type u) typeTarskiUniverse.{u} fun _ _ _ ↦ Equiv.refl _

@[simp]
lemma typeTarskiUniverse_el (X : Type u) :
    TarskiUniverse.El (self := typeTarskiUniverse.{u}) X = X := by rfl

section Families

variable (U : Type v) [TarskiUniverse.{u, v} U]

/-- The type `Fam(U) := Σ (x : U), (El x → U)` of small families in a Tarski universe `U`. -/
abbrev Fam : Type (max u v) :=
  Σ x : U, TarskiUniverse.El x → U

/-- The type `O := Fam(U) → Fam(U)` of first-order universe operators on `U`. -/
abbrev FirstOrderOp : Type (max u v) :=
  Fam U → Fam U

/-- The type `Fam(O) := Σ (x : U), (El x → O)` of `U`-indexed families of first-order operators. -/
abbrev FamOp : Type (max u v) :=
  Σ x : U, TarskiUniverse.El x → FirstOrderOp U

end Families

/-! ### 2. Setzer's Mahlo Universe `(𝕄, T_𝕄)` -/

/-- Setzer's Mahlo universe `(𝕄, El)` extending `TarskiUniverse` with recursive subuniverses
`(SubU f, decodeSub f)` reflecting arbitrary first-order operators `f : Fam 𝕄 → Fam 𝕄` via `res0`
and `res1`. -/
class MahloUniverse (M : Type v) extends TarskiUniverse.{u, v} M where
  /-- The recursive subuniverse `U_f` closed under `f : Fam M → Fam M`. -/
  SubU : FirstOrderOp M → Type u
  /-- Code `Û_f : M` of the subuniverse `SubU f` inside `M`. -/
  uCode : FirstOrderOp M → M
  /-- Decoding equivalence `El (uCode f) ≃ SubU f` (`T_𝕄(Û_f) = U_f`). -/
  uEquiv : ∀ f : FirstOrderOp M, El (uCode f) ≃ SubU f
  /-- Recursive decoding `T̂_f : SubU f → M` embedding subuniverse codes into `M`. -/
  decodeSub : ∀ f : FirstOrderOp M, SubU f → M
  /-- Code `N̂_f : SubU f` for `ℕ` in the subuniverse `SubU f`. -/
  subNat : ∀ f : FirstOrderOp M, SubU f
  /-- Computation rule `T̂_f(N̂_f) = N̂_𝕄`. -/
  decodeSub_subNat : ∀ f : FirstOrderOp M, decodeSub f (subNat f) = natCode
  /-- Code `(N̂_n)_f : SubU f` for `Fin n` in `SubU f`. -/
  subFin : ∀ (_ : FirstOrderOp M), ℕ → SubU ‹_›
  /-- Computation rule `T̂_f((N̂_n)_f) = (N̂_n)_𝕄`. -/
  decodeSub_subFin : ∀ (f : FirstOrderOp M) (n : ℕ), decodeSub f (subFin f n) = finCode n
  /-- Code `Π̂_f(a, b) : SubU f` for dependent function types in `SubU f`. -/
  subPi : ∀ (f : FirstOrderOp M) (a : SubU f), (El (decodeSub f a) → SubU f) → SubU f
  /-- Computation rule `T̂_f(Π̂_f(a, b)) = Π̂_𝕄(T̂_f(a), λ x. T̂_f(b x))`. -/
  decodeSub_subPi : ∀ (f : FirstOrderOp M) (a : SubU f) (b : El (decodeSub f a) → SubU f),
    decodeSub f (subPi f a b) = piCode (decodeSub f a) (fun x ↦ decodeSub f (b x))
  /-- Code `Σ̂_f(a, b) : SubU f` for dependent pair types in `SubU f`. -/
  subSigma : ∀ (f : FirstOrderOp M) (a : SubU f), (El (decodeSub f a) → SubU f) → SubU f
  /-- Computation rule `T̂_f(Σ̂_f(a, b)) = Σ̂_𝕄(T̂_f(a), λ x. T̂_f(b x))`. -/
  decodeSub_subSigma : ∀ (f : FirstOrderOp M) (a : SubU f) (b : El (decodeSub f a) → SubU f),
    decodeSub f (subSigma f a b) = sigmaCode (decodeSub f a) (fun x ↦ decodeSub f (b x))
  /-- Code `a +̂_f b : SubU f` for binary sum types in `SubU f`. -/
  subSum : ∀ f : FirstOrderOp M, SubU f → SubU f → SubU f
  /-- Computation rule `T̂_f(a +̂_f b) = T̂_f(a) +̂_𝕄 T̂_f(b)`. -/
  decodeSub_subSum : ∀ (f : FirstOrderOp M) (a b : SubU f),
    decodeSub f (subSum f a b) = sumCode (decodeSub f a) (decodeSub f b)
  /-- Code `Ŵ_f(a, b) : SubU f` for `WType` in `SubU f`. -/
  subW : ∀ (f : FirstOrderOp M) (a : SubU f), (El (decodeSub f a) → SubU f) → SubU f
  /-- Computation rule `T̂_f(Ŵ_f(a, b)) = Ŵ_𝕄(T̂_f(a), λ x. T̂_f(b x))`. -/
  decodeSub_subW : ∀ (f : FirstOrderOp M) (a : SubU f) (b : El (decodeSub f a) → SubU f),
    decodeSub f (subW f a b) = wCode (decodeSub f a) (fun x ↦ decodeSub f (b x))
  /-- Code `Îd_f(a, x, y) : SubU f` for identity types in `SubU f`. -/
  subId : ∀ (f : FirstOrderOp M) (a : SubU f), El (decodeSub f a) → El (decodeSub f a) → SubU f
  /-- Computation rule `T̂_f(Îd_f(a, x, y)) = Îd_𝕄(T̂_f(a), x, y)`. -/
  decodeSub_subId : ∀ (f : FirstOrderOp M) (a : SubU f) (x y : El (decodeSub f a)),
    decodeSub f (subId f a x y) = idCode (decodeSub f a) x y
  /-- First restriction constructor `res^0_f(a, b) : SubU f` reflecting the index code of `f`. -/
  res0 : ∀ (f : FirstOrderOp M) (a : SubU f), (El (decodeSub f a) → SubU f) → SubU f
  /-- Computation rule `T̂_f(res^0_f(a, b)) = (f ⟨T̂_f(a), λ x. T̂_f(b x)⟩).1`. -/
  decodeSub_res0 : ∀ (f : FirstOrderOp M) (a : SubU f) (b : El (decodeSub f a) → SubU f),
    decodeSub f (res0 f a b) = (f ⟨decodeSub f a, fun x ↦ decodeSub f (b x)⟩).1
  /-- Second restriction constructor `res^1_f(a, b, c) : SubU f` reflecting the fiber of `f`. -/
  res1 : ∀ (f : FirstOrderOp M) (a : SubU f) (b : El (decodeSub f a) → SubU f),
    El (decodeSub f (res0 f a b)) → SubU f
  /-- Computation rule `T̂_f(res^1_f(a, b, c)) = (f ⟨T̂_f(a), λ x. T̂_f(b x)⟩).2 c` (transported
  along `decodeSub_res0 f a b`). -/
  decodeSub_res1 : ∀ (f : FirstOrderOp M) (a : SubU f) (b : El (decodeSub f a) → SubU f)
    (c : El (decodeSub f (res0 f a b))),
    decodeSub f (res1 f a b c) =
      (f ⟨decodeSub f a, fun x ↦ decodeSub f (b x)⟩).2
        (Equiv.cast (congrArg El (decodeSub_res0 f a b)) c)

namespace MahloUniverse

section SubUniverseAPI

variable {M : Type v} [MahloUniverse.{u, v} M]

/-- The decoded type `T_f(a) := T_𝕄(T̂_f(a))` of a subuniverse code `a : SubU f`. -/
abbrev SubEl (f : FirstOrderOp M) (a : SubU f) : Type u :=
  TarskiUniverse.El (decodeSub f a)

attribute [local simp] decodeSub_subNat decodeSub_subFin decodeSub_subPi decodeSub_subSigma
  decodeSub_subSum decodeSub_subW decodeSub_subId decodeSub_res0 decodeSub_res1

/-- Variant of `res1` accepting `c` directly in `El ((f ⟨T̂_f a, λ x. T̂_f (b x)⟩).1)` without
manual transport at call sites. -/
def res1Of (f : FirstOrderOp M) (a : SubU f) (b : SubEl f a → SubU f)
    (c : TarskiUniverse.El (f ⟨decodeSub f a, fun x ↦ decodeSub f (b x)⟩).1) : SubU f :=
  res1 f a b ((Equiv.cast (congrArg TarskiUniverse.El (decodeSub_res0 f a b))).symm c)

@[simp]
lemma decodeSub_res1Of (f : FirstOrderOp M) (a : SubU f) (b : SubEl f a → SubU f)
    (c : TarskiUniverse.El (f ⟨decodeSub f a, fun x ↦ decodeSub f (b x)⟩).1) :
    decodeSub f (res1Of f a b c) = (f ⟨decodeSub f a, fun x ↦ decodeSub f (b x)⟩).2 c := by
  simp [res1Of]

/-- Canonical dummy empty family `(N̂_0)_f` with empty-eliminator fiber in `SubU f`. -/
def emptySubFamily (f : FirstOrderOp M) : Σ a : SubU f, SubEl f a → SubU f :=
  ⟨subFin f 0, fun v ↦
    Fin.elim0 (TarskiUniverse.finEquiv 0
      (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subFin f 0)) v))⟩

/-- Every recursive subuniverse `(SubU f, SubEl f)` of a `MahloUniverse` forms a `TarskiUniverse`
in `Type u`. -/
@[expose, instance_reducible]
def subTarskiUniverse (f : FirstOrderOp M) : TarskiUniverse.{u, u} (SubU f) where
  El := SubEl f
  natCode := subNat f
  natEquiv :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subNat f))).trans TarskiUniverse.natEquiv
  finCode := subFin f
  finEquiv n :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subFin f n))).trans
      (TarskiUniverse.finEquiv n)
  piCode := subPi f
  piEquiv a b :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subPi f a b))).trans
      (TarskiUniverse.piEquiv (decodeSub f a) (fun x ↦ decodeSub f (b x)))
  sigmaCode := subSigma f
  sigmaEquiv a b :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subSigma f a b))).trans
      (TarskiUniverse.sigmaEquiv (decodeSub f a) (fun x ↦ decodeSub f (b x)))
  sumCode := subSum f
  sumEquiv a b :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subSum f a b))).trans
      (TarskiUniverse.sumEquiv (decodeSub f a) (decodeSub f b))
  wCode := subW f
  wEquiv a b :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subW f a b))).trans
      (TarskiUniverse.wEquiv (decodeSub f a) (fun x ↦ decodeSub f (b x)))
  idCode := subId f
  idRefl a x :=
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a x x))).symm
      (TarskiUniverse.idRefl (decodeSub f a) x)
  idElim a C c {x y} d :=
    let e := Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a x y))
    Eq.rec (motive := fun d' _ ↦ C x y d')
      (TarskiUniverse.idElim (decodeSub f a)
        (fun x' y' d' ↦
          C x' y'
            ((Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a x' y'))).symm d'))
        c (e d))
      (e.symm_apply_apply d)
  idElim_refl a C c v := by
    let e := Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a v v))
    refine (eqRec_equiv_symm_apply e (fun d' ↦ C v v d')
      (fun d' ↦ TarskiUniverse.idElim (decodeSub f a)
        (fun x' y' d'' ↦
          C x' y'
            ((Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a x' y'))).symm d''))
        c d')
      (TarskiUniverse.idRefl (decodeSub f a) v) _).trans ?_
    exact TarskiUniverse.idElim_refl (decodeSub f a)
      (fun x' y' d'' ↦
        C x' y'
          ((Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a x' y'))).symm d''))
      c v

/-- Every recursive subuniverse `(SubU f, SubEl f)` inherits `HasExtensionalId` when the
ambient Mahlo universe `M` satisfies `HasExtensionalId M`. -/
@[expose, instance_reducible]
def subHasExtensionalId [HasExtensionalId.{u, v} M] (f : FirstOrderOp M) :
    @HasExtensionalId.{u, u} (SubU f) (subTarskiUniverse f) :=
  @HasExtensionalId.mk (SubU f) (subTarskiUniverse f) fun a x y ↦
    (Equiv.cast (congrArg TarskiUniverse.El (decodeSub_subId f a x y))).trans
      (HasExtensionalId.idEquiv (decodeSub f a) x y)

end SubUniverseAPI

end MahloUniverse

/-! ### 3. Universes above Small Families and Super Universes -/

section Examples21

variable {M : Type v} [MahloUniverse.{u, v} M]
open TarskiUniverse MahloUniverse

/-- Constant first-order operator `f₀ := λ _. (a₀, b₀)` whose reflected subuniverse
`SubU (universeAboveOp a₀ b₀)` sits above the small family `(a₀, b₀)`. -/
@[expose]
def universeAboveOp (a₀ : M) (b₀ : El a₀ → M) : FirstOrderOp M :=
  fun _ ↦ ⟨a₀, b₀⟩

@[simp]
lemma universeAboveOp_apply (a₀ : M) (b₀ : El a₀ → M) (w : Fam M) :
    universeAboveOp a₀ b₀ w = ⟨a₀, b₀⟩ := by rfl

/-- Code `res^0_{f₀}(N̂_0, λ v. E_0(v))` for `a₀` inside `SubU (universeAboveOp a₀ b₀)`. -/
def universeAboveCode (a₀ : M) (b₀ : El a₀ → M) : SubU (universeAboveOp a₀ b₀) :=
  let d := emptySubFamily (universeAboveOp a₀ b₀)
  res0 (universeAboveOp a₀ b₀) d.1 d.2

/-- Code `res^1_{f₀}(N̂_0, λ v. E_0(v), c)` for `b₀ c` inside `SubU (universeAboveOp a₀ b₀)`. -/
def familyAboveCode (a₀ : M) (b₀ : El a₀ → M) (c : El a₀) : SubU (universeAboveOp a₀ b₀) :=
  let d := emptySubFamily (universeAboveOp a₀ b₀)
  res1Of (universeAboveOp a₀ b₀) d.1 d.2 c

/-- Computation equation `T̂_{f₀}(universeAboveCode a₀ b₀) = a₀` for the universe above `(a₀, b₀)`.
-/
@[simp]
theorem decodeSub_universeAboveCode (a₀ : M) (b₀ : El a₀ → M) :
    decodeSub (universeAboveOp a₀ b₀) (universeAboveCode a₀ b₀) = a₀ := by
  simp [universeAboveCode, decodeSub_res0]

/-- Computation equation `T̂_{f₀}(familyAboveCode a₀ b₀ c) = b₀ c` for the family above
`(a₀, b₀)`. -/
@[simp]
theorem decodeSub_familyAboveCode (a₀ : M) (b₀ : El a₀ → M) (c : El a₀) :
    decodeSub (universeAboveOp a₀ b₀) (familyAboveCode a₀ b₀ c) = b₀ c := by
  exact decodeSub_res1Of (universeAboveOp a₀ b₀)
    (emptySubFamily (universeAboveOp a₀ b₀)).1 (emptySubFamily (universeAboveOp a₀ b₀)).2 c

/-- The first-order universe operator `g := λ y. (Û_{λ z. y}, T̂_{λ z. y} ∘ uEquiv)` mapping each
small family `y : Fam M` to a Tarski universe above `y`. -/
@[expose]
def superUniverseOp : FirstOrderOp M :=
  fun y ↦
    let f₁ : FirstOrderOp M := fun _ ↦ y
    ⟨uCode f₁, fun x ↦ decodeSub f₁ (uEquiv f₁ x)⟩

@[simp]
lemma superUniverseOp_fst (y : Fam M) :
    (superUniverseOp y).1 = uCode (fun _ ↦ y) := by rfl

@[simp]
lemma superUniverseOp_snd (y : Fam M) (x : El (uCode (fun _ ↦ y))) :
    (superUniverseOp y).2 x = decodeSub (fun _ ↦ y) (uEquiv (fun _ ↦ y) x) := by rfl

/-- First computation equation for `superUniverseOp`: `SubU superUniverseOp` contains a code
`res0 superUniverseOp a b` for the universe above `(T̂_g a, λ v. T̂_g (b v))`. -/
theorem decodeSub_superUniverse_res0 (a : SubU (superUniverseOp (M := M)))
    (b : SubEl (superUniverseOp (M := M)) a → SubU (superUniverseOp (M := M))) :
    decodeSub (superUniverseOp (M := M)) (res0 (superUniverseOp (M := M)) a b) =
      uCode (fun _ ↦
        ⟨decodeSub (superUniverseOp (M := M)) a,
          fun v ↦ decodeSub (superUniverseOp (M := M)) (b v)⟩) := by
  simp [decodeSub_res0]

/-- Second computation equation for `superUniverseOp`: `res1Of superUniverseOp a b c` decodes to
the decoding function of the universe above `(T̂_g a, λ v. T̂_g (b v))` at `c`. -/
theorem decodeSub_superUniverse_res1 (a : SubU (superUniverseOp (M := M)))
    (b : SubEl (superUniverseOp (M := M)) a → SubU (superUniverseOp (M := M)))
    (c : El (uCode (fun _ ↦
      ⟨decodeSub (superUniverseOp (M := M)) a,
        fun v ↦ decodeSub (superUniverseOp (M := M)) (b v)⟩))) :
    decodeSub (superUniverseOp (M := M)) (res1Of (superUniverseOp (M := M)) a b c) =
      decodeSub
        (fun _ ↦ ⟨decodeSub (superUniverseOp (M := M)) a,
          fun v ↦ decodeSub (superUniverseOp (M := M)) (b v)⟩)
        (uEquiv
          (fun _ ↦ ⟨decodeSub (superUniverseOp (M := M)) a,
            fun v ↦ decodeSub (superUniverseOp (M := M)) (b v)⟩) c) := by
  exact decodeSub_res1Of (superUniverseOp (M := M)) a b c

/-- Iterated universe-closure code `res^0_g(res^0_g(a, b), res^1_g(a, b))` inside the super
universe `SubU superUniverseOp`. -/
def superUniverseIterCode (a : SubU (superUniverseOp (M := M)))
    (b : SubEl (superUniverseOp (M := M)) a → SubU (superUniverseOp (M := M))) :
    SubU (superUniverseOp (M := M)) :=
  res0 (superUniverseOp (M := M))
    (res0 (superUniverseOp (M := M)) a b)
    (res1 (superUniverseOp (M := M)) a b)

end Examples21

/-! ### 4. Higher-Order Universe Operator `u^𝕄 : Fam(O) → O` -/

section HigherOrderOperator

variable {M : Type v} [MahloUniverse.{u, v} M]
open TarskiUniverse MahloUniverse

/-- Left-associative 4-way sum index type
`((Fin 1 ⊕ El x) ⊕ El z) ⊕ (Σ w' : El z, El (v w' w).1)` underlying `h^𝕄`. -/
abbrev HMahloDom (z : M) (v : El z → FirstOrderOp M) (x : M) (w : Fam M) : Type u :=
  ((Fin 1 ⊕ El x) ⊕ El z) ⊕ Σ w' : El z, El (v w' w).1

/-- The 4-branch small-type family `h^𝕄` combining a base family `(x, y)` with the operator family
`(z, v)` evaluated at `w`. -/
@[expose]
def hMahlo (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M) :
    HMahloDom z v x w → M
  | .inl (.inl (.inl _)) => x
  | .inl (.inl (.inr x₂)) => y x₂
  | .inl (.inr y₁) => (v y₁ w).1
  | .inr ⟨y₁, z₁⟩ => (v y₁ w).2 z₁

@[simp]
lemma hMahlo_iii (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M)
    (x₁ : Fin 1) :
    hMahlo z v x y w (.inl (.inl (.inl x₁))) = x := by rfl

@[simp]
lemma hMahlo_iij (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M)
    (x₂ : El x) :
    hMahlo z v x y w (.inl (.inl (.inr x₂))) = y x₂ := by rfl

@[simp]
lemma hMahlo_ij (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M)
    (y₁ : El z) :
    hMahlo z v x y w (.inl (.inr y₁)) = (v y₁ w).1 := by rfl

@[simp]
lemma hMahlo_j (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M)
    (y₁ : El z) (z₁ : El (v y₁ w).1) :
    hMahlo z v x y w (.inr ⟨y₁, z₁⟩) = (v y₁ w).2 z₁ := by rfl

/-- Universe code `(N̂_1 +̂ x +̂ z) +̂ Σ̂(z, λ w'. p_1(v w' w))` for the domain of
`f^𝕄[z, v, x, y] w`. -/
@[expose]
def fMahloDomCode (z : M) (v : El z → FirstOrderOp M) (x : M) (w : Fam M) : M :=
  sumCode (sumCode (sumCode (finCode 1) x) z) (sigmaCode z (fun w' ↦ (v w' w).1))

/-- Canonical equivalence between `El (fMahloDomCode z v x w)` and the 4-way sum
`HMahloDom z v x w`. -/
@[expose]
def fMahloDomEquiv (z : M) (v : El z → FirstOrderOp M) (x : M) (w : Fam M) :
    El (fMahloDomCode z v x w) ≃ HMahloDom z v x w :=
  (sumEquiv _ _).trans <|
    Equiv.sumCongr
      ((sumEquiv _ _).trans <|
        Equiv.sumCongr
          ((sumEquiv _ _).trans <| Equiv.sumCongr (finEquiv 1) (Equiv.refl (El x)))
          (Equiv.refl (El z)))
      (sigmaEquiv z (fun w' ↦ (v w' w).1))

/-- The auxiliary first-order operator `f^𝕄[z, v, x, y] : O` packing `(x, y)` and the operator
family `(z, v)` into a single Mahlo reflection operator. -/
@[expose]
def fMahlo (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) : FirstOrderOp M :=
  fun w ↦ ⟨fMahloDomCode z v x w, fun u ↦ hMahlo z v x y w (fMahloDomEquiv z v x w u)⟩

@[simp]
lemma fMahlo_fst (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M) :
    (fMahlo z v x y w).1 = fMahloDomCode z v x w := by rfl

@[simp]
lemma fMahlo_snd_symm (z : M) (v : El z → FirstOrderOp M) (x : M) (y : El x → M) (w : Fam M)
    (q : HMahloDom z v x w) :
    (fMahlo z v x y w).2 ((fMahloDomEquiv z v x w).symm q) = hMahlo z v x y w q := by
  simp [fMahlo]

/-- Palmgren-style higher-order universe operator `u^𝕄 : Fam(O) → O` constructed via the Mahlo
universe reflection rule. -/
@[expose]
def uMahlo (zv : FamOp M) (xy : Fam M) : Fam M :=
  let f := fMahlo zv.1 zv.2 xy.1 xy.2
  ⟨uCode f, fun u ↦ decodeSub f (uEquiv f u)⟩

lemma uMahlo_def (zv : FamOp M) (xy : Fam M) :
    uMahlo zv xy =
      ⟨uCode (fMahlo zv.1 zv.2 xy.1 xy.2),
        fun u ↦ decodeSub (fMahlo zv.1 zv.2 xy.1 xy.2)
          (uEquiv (fMahlo zv.1 zv.2 xy.1 xy.2) u)⟩ := by rfl

@[simp]
lemma uMahlo_fst (zv : FamOp M) (xy : Fam M) :
    (uMahlo zv xy).1 = uCode (fMahlo zv.1 zv.2 xy.1 xy.2) := by rfl

@[simp]
lemma uMahlo_snd (zv : FamOp M) (xy : Fam M)
    (u : El (uCode (fMahlo zv.1 zv.2 xy.1 xy.2))) :
    (uMahlo zv xy).2 u =
      decodeSub (fMahlo zv.1 zv.2 xy.1 xy.2) (uEquiv (fMahlo zv.1 zv.2 xy.1 xy.2) u) := by rfl

/-! ### 5. Super Universe and Family Closure via `u^𝕄` -/

/-- The singleton operator family `(N̂_1, λ _. superUniverseOp)`. -/
@[expose]
def singletonSuperFamOp : FamOp M :=
  ⟨finCode 1, fun _ ↦ superUniverseOp⟩

/-- Operator `g* := f^𝕄[N̂_1, λ _. superUniverseOp, a, b]` producing a super universe above
`(a, b)`. -/
abbrev superViaUMahlo (a : M) (b : El a → M) : FirstOrderOp M :=
  fMahlo (singletonSuperFamOp (M := M)).1 (singletonSuperFamOp (M := M)).2 a b

/-- First base-inclusion equation for `superViaUMahlo`: `SubU g*` contains a code decoding to `a`.
-/
theorem decodeSub_superViaUMahlo_base (a : M) (b : El a → M) :
    let gStar := superViaUMahlo a b
    let d := emptySubFamily gStar
    let idx := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
      ⟨decodeSub gStar d.1, fun x ↦ decodeSub gStar (d.2 x)⟩).symm (.inl (.inl (.inl 0)))
    decodeSub gStar (res1Of gStar d.1 d.2 idx) = a := by
  let gStar := superViaUMahlo a b
  let d := emptySubFamily gStar
  let w : Fam M := ⟨decodeSub gStar d.1, fun x ↦ decodeSub gStar (d.2 x)⟩
  exact (decodeSub_res1Of gStar d.1 d.2 _).trans
    (fMahlo_snd_symm (finCode 1) (fun _ ↦ superUniverseOp) a b w (.inl (.inl (.inl 0))))

/-- Second base-inclusion equation for `superViaUMahlo`: `SubU g*` contains a code decoding to
`b c` for every `c : El a`. -/
theorem decodeSub_superViaUMahlo_fiber (a : M) (b : El a → M) (c : El a) :
    let gStar := superViaUMahlo a b
    let d := emptySubFamily gStar
    let idx := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
      ⟨decodeSub gStar d.1, fun x ↦ decodeSub gStar (d.2 x)⟩).symm (.inl (.inl (.inr c)))
    decodeSub gStar (res1Of gStar d.1 d.2 idx) = b c := by
  let gStar := superViaUMahlo a b
  let d := emptySubFamily gStar
  let w : Fam M := ⟨decodeSub gStar d.1, fun x ↦ decodeSub gStar (d.2 x)⟩
  exact (decodeSub_res1Of gStar d.1 d.2 _).trans
    (fMahlo_snd_symm (finCode 1) (fun _ ↦ superUniverseOp) a b w (.inl (.inl (.inr c))))

/-- First operator-closure equation for `superViaUMahlo`: `SubU g*` is closed under the universe
code of `superUniverseOp`. -/
theorem decodeSub_superViaUMahlo_op_fst (a : M) (b : El a → M)
    (a' : SubU (superViaUMahlo a b))
    (b' : SubEl (superViaUMahlo a b) a' → SubU (superViaUMahlo a b)) :
    let gStar := superViaUMahlo a b
    let y₀ : El (finCode (U := M) 1) := (finEquiv 1).symm 0
    let idx := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
      ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩).symm (.inl (.inr y₀))
    decodeSub gStar (res1Of gStar a' b' idx) =
      uCode (fun _ ↦ ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩) := by
  let gStar := superViaUMahlo a b
  let y₀ : El (finCode (U := M) 1) := (finEquiv 1).symm 0
  let w : Fam M := ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩
  exact (decodeSub_res1Of gStar a' b' _).trans
    (fMahlo_snd_symm (finCode 1) (fun _ ↦ superUniverseOp) a b w (.inl (.inr y₀)))

/-- Second operator-closure equation for `superViaUMahlo`: `SubU g*` is closed under the decoding
family of `superUniverseOp`. -/
theorem decodeSub_superViaUMahlo_op_snd (a : M) (b : El a → M)
    (a' : SubU (superViaUMahlo a b))
    (b' : SubEl (superViaUMahlo a b) a' → SubU (superViaUMahlo a b))
    (c : El (uCode (fun _ ↦
      ⟨decodeSub (superViaUMahlo a b) a', fun x ↦ decodeSub (superViaUMahlo a b) (b' x)⟩))) :
    let gStar := superViaUMahlo a b
    let y₀ : El (finCode (U := M) 1) := (finEquiv 1).symm 0
    let idx := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
      ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩).symm (.inr ⟨y₀, c⟩)
    decodeSub gStar (res1Of gStar a' b' idx) =
      decodeSub
        (fun _ ↦ ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩)
        (uEquiv (fun _ ↦ ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩) c) := by
  let gStar := superViaUMahlo a b
  let y₀ : El (finCode (U := M) 1) := (finEquiv 1).symm 0
  let w : Fam M := ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩
  exact (decodeSub_res1Of gStar a' b' _).trans
    (fMahlo_snd_symm (finCode 1) (fun _ ↦ superUniverseOp) a b w (.inr ⟨y₀, c⟩))

/-- Iterated universe code
`res^1_{g*}(res^1_{g*}(a', b', ij 0_1), λ w'. res^1_{g*}(a', b', j(0_1, w')), ij 0_1)` inside
`SubU (superViaUMahlo a b)`. -/
def superViaUMahloIterCode (a : M) (b : El a → M)
    (a' : SubU (superViaUMahlo a b))
    (b' : SubEl (superViaUMahlo a b) a' → SubU (superViaUMahlo a b)) :
    SubU (superViaUMahlo a b) :=
  let gStar := superViaUMahlo a b
  let y₀ : El (finCode (U := M) 1) := (finEquiv 1).symm 0
  let idx₀ := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
    ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩).symm (.inl (.inr y₀))
  let a'' : SubU gStar := res1Of gStar a' b' idx₀
  let b'' : SubEl gStar a'' → SubU gStar := fun w' ↦
    let c : El (superUniverseOp ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩).1 :=
      Equiv.cast (congrArg El (decodeSub_superViaUMahlo_op_fst a b a' b')) w'
    let idx₁ := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
      ⟨decodeSub gStar a', fun x ↦ decodeSub gStar (b' x)⟩).symm (.inr ⟨y₀, c⟩)
    res1Of gStar a' b' idx₁
  let idx₂ := (fMahloDomEquiv (finCode 1) (fun _ ↦ superUniverseOp) a
    ⟨decodeSub gStar a'', fun x ↦ decodeSub gStar (b'' x)⟩).symm (.inl (.inr y₀))
  res1Of gStar a'' b'' idx₂

end HigherOrderOperator

end Papers.arxiv_2402_15074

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

public import Papers.arxiv_2402_15074.IterativeSets

/-!
# Accessibility Predicate in Extensional Martin-Löf Type Theory

This module formalizes Appendix B (`\label{sec:accproof}`, lines 1726–1882) of Yuta Takahashi,
*Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe*
(`arXiv:2402.15074v1`), showing that in the extensional variant of Martin-Löf type theory (with
extensional identity types and function extensionality) the accessibility predicate `Acc` on
Aczel's iterative sets `IterativeSet U` can be defined directly from `W`-types and `Π`-codes
without adding `Acc` as a primitive inductive family to the core type theory:

1. **Extensional identity types and function extensionality (lines 1737–1768)**:
   - `IdCodeType`: universe-decoded identity type `El (idCode a x y)` in any `TarskiUniverse`.
   - `extIdIntro`, `extIdElim`, `extIdUniq`: the three extensional identity rules `Id^e-in`,
     `Id^e-el`, and `Id^e-eq` under `[HasExtensionalId U]`, together with
     `instSubsingletonIdCodeType`.
   - `extPiFunext_dep`, `extPiFunext`, `extPiFunext_eq`: function extensionality for dependent
     function types `∀ x : A, El (b x)` and universe-decoded `Π`-codes `El (piCode a b)`.
2. **Transitive-closure transfinite induction principles (lines 1730–1735, 1770–1786)**:
   - `tiTc` (re-exported from `IterativeSets` for `\label{lem:tctrans}`).
   - `tiTc_propositional_eq` and `tiTcIdCode`: the propositional induction principle for `tiTc`
     both for propositional equality and inside `IdCodeType`.
3. **`W`-type construction of `ExtAcc` and proof irrelevance (lines 1787–1808)**:
   - `gAcc`, `extAccCode`, `ExtAcc`: definition of `Acc γ := El (tiTc gAcc γ)` from `tiTc` and
     `piCode`, together with `extAccCode_eq` and `extAccEquiv`.
   - `extAcc_eq`, `instSubsingletonExtAcc`, `extIdIntro_extAcc`: proof irrelevance of `ExtAcc α`
     proved by `tiTc` and function extensionality.
4. **Derived rules for `ExtAcc`, equivalence with `TcAcc`, and Mahlo iteration
   (lines 1811–1881)**:
   - `extProg`, `extElimAcc`, `extElimAcc_extProg`: introduction, elimination, and computation
     rules for `ExtAcc` constructed purely from `tiTc` and `extAccEquiv` without `TcAcc`.
   - `extAccAll`, `tcAcc_eq`, `ExtAcc.toTcAcc`, `TcAcc.toExtAcc`, `extAccEquivTcAcc`: universal
     accessibility and canonical equivalence `ULift.{v} (ExtAcc α) ≃ TcAcc α`.
   - `extPhiIter`, `extPhiIter_extProg`, `decodeSub_subExtAccCode`, and concrete `omegaV`
     non-vacuity on `typeTarskiUniverse`: extensional iteration of `uMahlo` over `MahloUniverse`.

All proofs hold under standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Main declarations
* `Papers.arxiv_2402_15074.IdCodeType`, `Papers.arxiv_2402_15074.extIdIntro`,
  `Papers.arxiv_2402_15074.extIdElim`, `Papers.arxiv_2402_15074.extIdUniq`
* `Papers.arxiv_2402_15074.extPiFunext_dep`, `Papers.arxiv_2402_15074.extPiFunext`,
  `Papers.arxiv_2402_15074.extPiFunext_eq`
* `Papers.arxiv_2402_15074.tiTc_propositional_eq`, `Papers.arxiv_2402_15074.tiTcIdCode`
* `Papers.arxiv_2402_15074.gAcc`, `Papers.arxiv_2402_15074.extAccCode`,
  `Papers.arxiv_2402_15074.ExtAcc`, `Papers.arxiv_2402_15074.extAccCode_eq`,
  `Papers.arxiv_2402_15074.extAccEquiv`
* `Papers.arxiv_2402_15074.extAcc_eq`, `Papers.arxiv_2402_15074.instSubsingletonExtAcc`,
  `Papers.arxiv_2402_15074.extIdIntro_extAcc`
* `Papers.arxiv_2402_15074.extProg`, `Papers.arxiv_2402_15074.extElimAcc`,
  `Papers.arxiv_2402_15074.extElimAcc_extProg`
* `Papers.arxiv_2402_15074.extAccAll`, `Papers.arxiv_2402_15074.extAccEquivTcAcc`,
  `Papers.arxiv_2402_15074.extPhiIter`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Appendix B, Lemma B.1 (`\label{lem:tctrans}`, lines 1730–1735): `tiTc` (re-exported from
    `Papers.arxiv_2402_15074.IterativeSets`).
  - Appendix B, extensional identity rules & Function Extensionality (lines 1737–1768):
    `IdCodeType`, `extIdIntro`, `extIdElim`, `extIdUniq`, `extPiFunext_dep`, `extPiFunext`,
    `extPiFunext_eq`.
  - Appendix B, Lemma B.2 (`\label{lem:tcind}`, lines 1770–1786): `tiTc_propositional_eq`,
    `tiTcIdCode`.
  - Appendix B, `W`-type definition of `Acc` (lines 1787–1792, 1804–1805): `gAcc`,
    `extAccCode`, `ExtAcc`, `extAccCode_eq`, `extAccEquiv`.
  - Appendix B, Lemma B.3 (`\label{lem:accprop}`, lines 1794–1808): `extAcc_eq`,
    `instSubsingletonExtAcc`, `extIdIntro_extAcc`.
  - Appendix B, Proposition B.4 (lines 1811–1881): `extProg`, `extElimAcc`,
    `extElimAcc_extProg`, plus `extAccAll`, `extAccEquivTcAcc`, and `extPhiIter` (line 1727).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2402_15074

public section

universe u v w u₁ u₂
open TarskiUniverse

section ExtensionalTypeTheory

variable {U : Type v} [TarskiUniverse.{u, v} U]

/-! ### 1. Extensional Identity Types and Function Extensionality -/

/-- Universe-decoded identity type `El (idCode a x y)` for elements `x y : El a` in a Tarski
universe `U`. -/
@[expose] def IdCodeType (a : U) (x y : El a) : Type u :=
  El (idCode a x y)

section ExtensionalIdentity

variable [HasExtensionalId.{u, v} U]

/-- Extensional identity introduction rule (`Id^e-in`): any propositional equality `x = y` in
`El a` yields a canonical element `erefl : El (idCode a x y)`. -/
@[expose] def extIdIntro {a : U} {x y : El a} (h : x = y) : El (idCode a x y) :=
  (HasExtensionalId.idEquiv a x y).symm (ULift.up (PLift.up h))

/-- Extensional identity elimination rule (`Id^e-el`): any inhabitant `d : El (idCode a x y)`
projects to the equality `x = y` in `El a`. -/
theorem extIdElim {a : U} {x y : El a} (d : El (idCode a x y)) : x = y := by
  exact ((HasExtensionalId.idEquiv a x y d).down).down

/-- Extensional identity uniqueness rule (`Id^e-eq`): every element `d : El (idCode a x y)`
coincides with the canonical reflexivity witness `extIdIntro (extIdElim d)`. -/
theorem extIdUniq {a : U} {x y : El a} (d : El (idCode a x y)) :
    d = extIdIntro (extIdElim d) := by
  apply (HasExtensionalId.idEquiv a x y).injective
  simp only [extIdIntro, Equiv.apply_symm_apply]

/-- Eliminating `extIdIntro h` recovers `h` by proof irrelevance. -/
theorem extIdElim_extIdIntro {a : U} {x y : El a} (h : x = y) :
    extIdElim (U := U) (a := a) (extIdIntro h) = h := by
  rfl

/-- Every universe-decoded identity type `IdCodeType a x y` is a subsingleton. -/
instance instSubsingletonIdCodeType (a : U) (x y : El a) : Subsingleton (IdCodeType a x y) :=
  ⟨fun d₁ d₂ ↦ (extIdUniq d₁).trans (extIdUniq d₂).symm⟩

/-- Dependent function extensionality from pointwise universe-decoded identity witnesses: if
`El (idCode (b x) (f x) (g x))` holds for every `x : A`, then `f = g` in `∀ x : A, El (b x)`. -/
theorem extPiFunext_dep {A : Type w} {b : A → U} {f g : ∀ x : A, El (b x)}
    (h : ∀ x : A, El (idCode (b x) (f x) (g x))) : f = g := by
  funext x
  exact extIdElim (h x)

end ExtensionalIdentity

/-- Propositional function extensionality on universe-decoded dependent product codes
`El (piCode a b)`: pointwise equality after `piEquiv a b` implies `f = g`. -/
theorem extPiFunext_eq {a : U} {b : El a → U} {f g : El (piCode a b)}
    (h : ∀ x : El a, piEquiv a b f x = piEquiv a b g x) : f = g := by
  apply (piEquiv a b).injective
  funext x
  exact h x

/-- Universe-internal function extensionality combinator producing an `IdCodeType` witness on
`piCode a b` from pointwise `IdCodeType` witnesses on the decoded fibers `El (b x)`. -/
@[expose] def extPiFunext [HasExtensionalId.{u, v} U] {a : U} {b : El a → U}
    (f g : El (piCode a b))
    (h : ∀ x : El a, El (idCode (b x) (piEquiv a b f x) (piEquiv a b g x))) :
    El (idCode (piCode a b) f g) :=
  extIdIntro (extPiFunext_eq fun x ↦ extIdElim (h x))

/-! ### 2. Propositional Induction Principle for Transitive-Closure Induction `tiTc` -/

/-- Propositional unfolding principle for strong transitive-closure transfinite induction `tiTc`:
for every family `F : IterativeSet U → Type w`, step function `g`, and iterative set `α`,
`tiTc g α` equals `g α (fun x ↦ tiTc g ((tcV α).child x))`. -/
theorem tiTc_propositional_eq {F : IterativeSet U → Type w}
    (g : ∀ α : IterativeSet U, BAll (tcV α) F → F α) (α : IterativeSet U) :
    tiTc g α = g α (fun x ↦ tiTc g ((tcV α).child x)) := by
  exact tiTc_eq g α

/-- Universe-internal propositional induction witness for `tiTc` when the target family is
decoded from a code family `c : IterativeSet U → U` via `F β := El (c β)`. -/
def tiTcIdCode [HasExtensionalId.{u, v} U] {c : IterativeSet U → U}
    (g : ∀ α : IterativeSet U, BAll (tcV α) (fun β ↦ El (c β)) → El (c α))
    (α : IterativeSet U) :
    IdCodeType (c α) (tiTc g α) (g α (fun x ↦ tiTc g ((tcV α).child x))) :=
  extIdIntro (tiTc_propositional_eq g α)

/-! ### 3. `W`-Type Construction of `ExtAcc` and Proof Irrelevance -/

/-- Step operator `gAcc α f := piCode (tcV α).head (fun x ↦ f x)` constructing the universe
code of the accessibility predicate by transitive-closure transfinite induction `tiTc`. -/
@[expose] def gAcc : ∀ α : IterativeSet U, BAll (tcV α) (fun _ ↦ U) → U :=
  fun α f ↦ piCode (tcV α).head (fun x ↦ f x)

/-- Universe code `tiTc gAcc γ : U` of the extensional accessibility predicate at `γ`. -/
@[expose] def extAccCode (γ : IterativeSet U) : U :=
  tiTc gAcc γ

/-- Extensional accessibility predicate `ExtAcc γ := El (extAccCode γ)` on `IterativeSet U`,
defined purely from `W`-types (`IterativeSet U`, `tcV`) and `Π`-codes (`piCode`) via `tiTc`. -/
@[expose] def ExtAcc (γ : IterativeSet U) : Type u :=
  El (extAccCode γ)

/-- Unfolding equation `extAccCode α = piCode (tcV α).head (fun x ↦ ...)` derived from the
`tiTc` fixpoint rule applied to `gAcc`. -/
theorem extAccCode_eq (α : IterativeSet U) :
    extAccCode α = piCode (tcV α).head (fun x ↦ extAccCode ((tcV α).child x)) := by
  exact tiTc_propositional_eq gAcc α

/-- Canonical unfolding equivalence identifying `ExtAcc α` with the dependent product
`∀ x : El (tcV α).head, ExtAcc ((tcV α).child x)` (`BAll (tcV α) ExtAcc`). -/
@[expose] def extAccEquiv (α : IterativeSet U) :
    ExtAcc α ≃ ∀ x : El (tcV α).head, ExtAcc ((tcV α).child x) :=
  (Equiv.cast (congrArg El (extAccCode_eq α))).trans
    (piEquiv (tcV α).head (fun x ↦ extAccCode ((tcV α).child x)))

/-- Proof irrelevance of `ExtAcc α`: any two accessibility witnesses `d e : ExtAcc α` are equal,
proved by `tiTc` on `α` and function extensionality across `extAccEquiv α`. -/
theorem extAcc_eq (α : IterativeSet U) (d e : ExtAcc α) : d = e := by
  have h : ∀ β : IterativeSet U, PLift (∀ d' e' : ExtAcc β, d' = e') :=
    tiTc fun β ih ↦ ⟨fun d' e' ↦
      (extAccEquiv β).injective (funext fun x ↦ (ih x).down _ _)⟩
  exact (h α).down d e

/-- Subsingleton instance for `ExtAcc α` induced by `extAcc_eq`. -/
instance instSubsingletonExtAcc (α : IterativeSet U) : Subsingleton (ExtAcc α) :=
  ⟨extAcc_eq α⟩

/-- Universe-internal identity witness `El (idCode (extAccCode α) d e)` between any two
inhabitants `d e : ExtAcc α`. -/
def extIdIntro_extAcc [HasExtensionalId.{u, v} U] (α : IterativeSet U) (d e : ExtAcc α) :
    El (idCode (extAccCode α) d e) :=
  extIdIntro (extAcc_eq α d e)

/-! ### 4. Introduction, Elimination, and Computation Rules for `ExtAcc` -/

/-- Introduction constructor `extProg` (`Acc-in`) mapping a family of child accessibility
witnesses `f : ∀ x : El (tcV α).head, ExtAcc ((tcV α).child x)` to `ExtAcc α`. -/
@[expose] def extProg {α : IterativeSet U}
    (f : ∀ x : El (tcV α).head, ExtAcc ((tcV α).child x)) : ExtAcc α :=
  (extAccEquiv α).symm f

/-- Unfolding `extProg f` along `extAccEquiv α` recovers `f`. -/
@[simp] theorem extAccEquiv_extProg {α : IterativeSet U}
    (f : ∀ x : El (tcV α).head, ExtAcc ((tcV α).child x)) :
    extAccEquiv α (extProg f) = f := by
  exact (extAccEquiv α).apply_symm_apply f

/-- Eta law `extProg (extAccEquiv α c) = c` for `ExtAcc α`. -/
@[simp] theorem extProg_extAccEquiv (α : IterativeSet U) (c : ExtAcc α) :
    extProg (extAccEquiv α c) = c := by
  exact (extAccEquiv α).symm_apply_apply c

/-- Dependent elimination combinator `extElimAcc` (`Acc-el`) for `ExtAcc`, constructed purely
from `tiTc` on the motive `fun β ↦ ∀ c : ExtAcc β, C β c` and transport along
`extProg_extAccEquiv` without using inductive `TcAcc`. -/
@[expose] def extElimAcc {C : ∀ β : IterativeSet U, ExtAcc β → Type w}
    (α : IterativeSet U) (t : ExtAcc α)
    (g : ∀ (γ : IterativeSet U)
      (f : ∀ y : El (tcV γ).head, ExtAcc ((tcV γ).child y)),
      (∀ y : El (tcV γ).head, C ((tcV γ).child y) (f y)) → C γ (extProg f)) :
    C α t :=
  tiTc (F := fun β ↦ ∀ c : ExtAcc β, C β c)
    (fun γ f' c ↦
      Eq.rec (motive := fun d _ ↦ C γ d)
        (g γ (extAccEquiv γ c) (fun y ↦ f' y (extAccEquiv γ c y)))
        (extProg_extAccEquiv γ c))
    α t

private lemma eqRec_congr_arg {X : Type u₁} {Y : Type u₂} (k : X → Y) (P : Y → Type w)
    (F : ∀ x : X, P (k x)) {x₀ x₁ : X} (hx : x₀ = x₁) (hk : k x₀ = k x₁) :
    Eq.rec (motive := fun y _ ↦ P y) (F x₀) hk = F x₁ := by
  subst hx
  have hkr : hk = rfl := rfl
  rw [hkr]

/-- Computation rule (`Acc-eq`) for `extElimAcc` on `extProg f`:
`extElimAcc α (extProg f) g = g α f (fun y ↦ extElimAcc ((tcV α).child y) (f y) g)`. -/
@[simp] theorem extElimAcc_extProg {C : ∀ β : IterativeSet U, ExtAcc β → Type w}
    (α : IterativeSet U) (f : ∀ y : El (tcV α).head, ExtAcc ((tcV α).child y))
    (g : ∀ (γ : IterativeSet U)
      (f' : ∀ y : El (tcV γ).head, ExtAcc ((tcV γ).child y)),
      (∀ y : El (tcV γ).head, C ((tcV γ).child y) (f' y)) → C γ (extProg f')) :
    extElimAcc α (extProg f) g =
      g α f (fun y ↦ extElimAcc ((tcV α).child y) (f y) g) := by
  let step : ∀ γ : IterativeSet U,
      BAll (tcV γ) (fun β ↦ ∀ c : ExtAcc β, C β c) → ∀ c : ExtAcc γ, C γ c :=
    fun γ f' c ↦
      Eq.rec (motive := fun d _ ↦ C γ d)
        (g γ (extAccEquiv γ c) (fun y ↦ f' y (extAccEquiv γ c y)))
        (extProg_extAccEquiv γ c)
  have hunf : extElimAcc α (extProg f) g =
      step α (fun y ↦ tiTc step ((tcV α).child y)) (extProg f) :=
    congrFun (tiTc_eq step α) (extProg f)
  rw [hunf]
  exact eqRec_congr_arg extProg (C α)
    (fun h ↦ g α h (fun y ↦ extElimAcc ((tcV α).child y) (h y) g))
    (extAccEquiv_extProg f)
    (extProg_extAccEquiv α (extProg f))

/-! ### 5. Universal Accessibility and Equivalence with Inductive `TcAcc` -/

/-- Universal extensional accessibility witness `extAccAll α : ExtAcc α` constructed directly by
`tiTc` and `extProg`. -/
@[expose] def extAccAll (α : IterativeSet U) : ExtAcc α :=
  tiTc (fun _ ih ↦ extProg ih) α

/-- Fixpoint unfolding equation
`extAccAll α = extProg (fun x ↦ extAccAll ((tcV α).child x))`. -/
theorem extAccAll_eq (α : IterativeSet U) :
    extAccAll α = extProg (fun x ↦ extAccAll ((tcV α).child x)) := by
  exact tiTc_eq (fun _ ih ↦ extProg ih) α

/-- Evaluating `extAccAll α` at child index `x` via `extAccEquiv α` yields
`extAccAll ((tcV α).child x)`. -/
@[simp] theorem extAccEquiv_extAccAll (α : IterativeSet U) (x : El (tcV α).head) :
    extAccEquiv α (extAccAll α) x = extAccAll ((tcV α).child x) := by
  conv_lhs => rw [extAccAll_eq α]
  simp only [extAccEquiv_extProg]

/-- Every `ExtAcc α` is canonically inhabited by `extAccAll α`. -/
instance instInhabitedExtAcc (α : IterativeSet U) : Inhabited (ExtAcc α) :=
  ⟨extAccAll α⟩

/-- Proof irrelevance of inductive accessibility `TcAcc α`: any two inhabitants
`t₁ t₂ : TcAcc α` are propositionally equal. -/
theorem tcAcc_eq (α : IterativeSet U) (t₁ t₂ : TcAcc α) : t₁ = t₂ := by
  induction t₁ with
  | prog f₁ ih =>
    cases t₂ with
    | prog f₂ =>
      congr 1
      funext x
      exact ih x (f₂ x)

/-- Subsingleton instance for inductive accessibility `TcAcc α`. -/
instance instSubsingletonTcAcc (α : IterativeSet U) : Subsingleton (TcAcc α) :=
  ⟨tcAcc_eq α⟩

/-- Canonical recursive map `ExtAcc α → TcAcc α` defined via `extElimAcc` and `TcAcc.prog`. -/
@[expose] def ExtAcc.toTcAcc (α : IterativeSet U) (t : ExtAcc α) : TcAcc α :=
  extElimAcc (C := fun β _ ↦ TcAcc β) α t (fun _ _ ih ↦ TcAcc.prog ih)

/-- Structural recursion equation for `ExtAcc.toTcAcc` on `extProg f`. -/
@[simp] theorem ExtAcc.toTcAcc_extProg (α : IterativeSet U)
    (f : ∀ y : El (tcV α).head, ExtAcc ((tcV α).child y)) :
    ExtAcc.toTcAcc α (extProg f) =
      TcAcc.prog (fun y ↦ ExtAcc.toTcAcc ((tcV α).child y) (f y)) := by
  exact extElimAcc_extProg (C := fun β _ ↦ TcAcc β) α f (fun _ _ ih ↦ TcAcc.prog ih)

/-- Canonical recursive map `TcAcc α → ExtAcc α` defined via `elimTcAcc` and `extProg`. -/
@[expose] def TcAcc.toExtAcc (α : IterativeSet U) (t : TcAcc α) : ExtAcc α :=
  elimTcAcc (C := fun β _ ↦ ExtAcc β) α t (fun _ _ ih ↦ extProg ih)

/-- Structural recursion equation for `TcAcc.toExtAcc` on `TcAcc.prog f`. -/
@[simp] theorem TcAcc.toExtAcc_prog (α : IterativeSet U)
    (f : ∀ y : El (tcV α).head, TcAcc ((tcV α).child y)) :
    TcAcc.toExtAcc α (TcAcc.prog f) =
      extProg (fun y ↦ TcAcc.toExtAcc ((tcV α).child y) (f y)) := by
  rfl

/-- Canonical equivalence `ULift.{v} (ExtAcc α) ≃ TcAcc α` relating the `W`-type accessibility
construction `ExtAcc` to the inductive predicate `TcAcc`. -/
@[expose] def extAccEquivTcAcc (α : IterativeSet U) : ULift.{v} (ExtAcc α) ≃ TcAcc α where
  toFun x := ExtAcc.toTcAcc α x.down
  invFun t := ULift.up (TcAcc.toExtAcc α t)
  left_inv x := congrArg ULift.up (extAcc_eq α _ _)
  right_inv t := by
    induction t with
    | prog f ih =>
      simp only [TcAcc.toExtAcc_prog, ExtAcc.toTcAcc_extProg]
      congr 1
      funext y
      exact ih y

end ExtensionalTypeTheory

/-! ### 6. Mahlo Universe Simulation and Concrete Non-Vacuity -/

section MahloExtensional

variable {M : Type v} [MahloUniverse.{u, v} M]
open MahloUniverse

attribute [local instance] MahloUniverse.subTarskiUniverse

/-- Extensional iterator of the higher-order Mahlo operator `uMahlo` along `ExtAcc` constructed
via `extElimAcc`, simulating `Φ` without primitive inductive `TcAcc`. -/
@[expose] def extPhiIter (α : IterativeSet M) (t : ExtAcc α) : FirstOrderOp M :=
  extElimAcc (C := fun _ _ ↦ FirstOrderOp M) α t
    (fun γ _ ih ch ↦ uMahlo ⟨(tcV γ).head, ih⟩ ch)

/-- Computation equation for `extPhiIter` on `extProg f` derived from `extElimAcc_extProg`. -/
@[simp] theorem extPhiIter_extProg (α : IterativeSet M)
    (f : ∀ x : El (tcV α).head, ExtAcc ((tcV α).child x)) (ch : Fam M) :
    extPhiIter α (extProg f) ch =
      uMahlo ⟨(tcV α).head, fun x ↦ extPhiIter ((tcV α).child x) (f x)⟩ ch := by
  exact congrFun
    (extElimAcc_extProg (C := fun _ _ ↦ FirstOrderOp M) α f
      (fun γ _ ih ch' ↦ uMahlo ⟨(tcV γ).head, ih⟩ ch'))
    ch

/-- In every reflected subuniverse `SubU f` of a Mahlo universe `M`, `decodeSub f` commutes with
the unfolding of `extAccCode` into `piCode` in `M`. -/
theorem decodeSub_subExtAccCode (f : FirstOrderOp M) (α : IterativeSet (SubU f)) :
    decodeSub f (extAccCode α) =
      piCode (decodeSub f (tcV α).head)
        (fun x ↦ decodeSub f (extAccCode ((tcV α).child x))) := by
  rw [extAccCode_eq α]
  exact decodeSub_subPi f (tcV α).head (fun x ↦ extAccCode ((tcV α).child x))

end MahloExtensional

section ConcreteNonVacuity

attribute [local instance] typeTarskiUniverse typeHasExtensionalId

/-- Unconditional verification of `ExtAcc` and `extAccEquivTcAcc` on the infinite iterative set
`omegaV` in the canonical model `typeTarskiUniverse` on `Type u` under standard Lean axioms. -/
theorem extAccEquivTcAcc_omegaV_typeTarski :
    extAccEquivTcAcc (omegaV (U := Type u))
        (ULift.up (extAccAll (omegaV (U := Type u)))) =
      accTcAcc (omegaV (U := Type u)) := by
  exact tcAcc_eq (omegaV (U := Type u)) _ _

/-- Unconditional verification of `extIdIntro_extAcc` and `extIdElim` on `omegaV` under
`typeTarskiUniverse` and `typeHasExtensionalId`. -/
theorem extId_omegaV_typeTarski (d e : ExtAcc (omegaV (U := Type u))) :
    extIdElim (U := Type u) (a := extAccCode (omegaV (U := Type u)))
      (extIdIntro_extAcc (omegaV (U := Type u)) d e) = extAcc_eq _ d e := by
  rfl

end ConcreteNonVacuity

end

end Papers.arxiv_2402_15074

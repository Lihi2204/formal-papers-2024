module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.Defs
public import Mathlib.Order.Lattice

/-!
# Reflections of Matched Products and Strong Semilattices of Solutions

This module formalizes Section 5.1 (matched product reflections) and Section 5.2 (strong
semilattice reflections) of Andrea Albano, Marzia Mazzotta, and Paola Stefanelli, *Reflections to
set-theoretic solutions of the Yang-Baxter equation* (`arXiv:2405.19105`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2405.19105».IsMatchedProduct`,
  `Papers.«arxiv-2405.19105».matchedProductSol`,
  `Papers.«arxiv-2405.19105».isLeftNondegenerate_matchedProductSol`: matched product conditions
  `(s1)`--`(s6)` and matched product map `r_S ⋈ r_T` on `S × T`.
- `Papers.«arxiv-2405.19105».reflT_matchedProductSol_map`,
  `Papers.«arxiv-2405.19105».reflT_matchedProductSol`,
  `Papers.«arxiv-2405.19105».reflQ_matchedProductSol_map`,
  `Papers.«arxiv-2405.19105».prodMap_reflQ_matchedProductSol`: component identities `(T)` and `(Q)`
  for `Prod.map κ ω` on `matchedProductSol` under commuting condition `(M)`.
- `Papers.«arxiv-2405.19105».isReflection_matchedProductSol`,
  `Papers.«arxiv-2405.19105».isReflection_matchedProductSol_iff`,
  `Papers.«arxiv-2405.19105».isLambdaCentralizing_and_isReflection_matchedProductSol`,
  `Papers.«arxiv-2405.19105».isMatchedProduct_ybeLeftEquiv`: reflection characterization for
  matched products, the involutive left non-degenerate `λ`-centralizing specialization, and the
  canonical `α = λ`, `β = λ` case.
- `Papers.«arxiv-2405.19105».isMatchedProduct_swap_semidirect`,
  `Papers.«arxiv-2405.19105».isYBESolution_matchedProductSol_swap_semidirect`,
  `Papers.«arxiv-2405.19105».isReflection_matchedProductSol_swap_semidirect`,
  `Papers.«arxiv-2405.19105».isRhoInvariant_matchedProductSol_swap_semidirect_iff`: semidirect
  product example showing `ρ`-invariance is not preserved in general.
- `Papers.«arxiv-2405.19105».IsStrongSemilattice`,
  `Papers.«arxiv-2405.19105».strongSemilatticeSol`,
  `Papers.«arxiv-2405.19105».isYBESolution_strongSemilatticeSol`,
  `Papers.«arxiv-2405.19105».isReflection_strongSemilatticeSol`,
  `Papers.«arxiv-2405.19105».isLambdaCentralizing_strongSemilatticeSol`,
  `Papers.«arxiv-2405.19105».isRhoInvariant_strongSemilatticeSol`: strong semilattice of solutions
  on `Σ α : Y, X α`, its YBE solution theorem, the repaired sufficiency reflection theorem under
  compatibility `(S)`, and preservation of `λ`-centralizing and `ρ`-invariance properties.

## Source correspondence

- Section 5.1 (`\label{eq:primo}`--`\label{eq:quarto}`): `IsMatchedProduct`, `matchedProductSol`.
- `\label{lemma1}`: `reflT_matchedProductSol_map`, `reflT_matchedProductSol`.
- `\label{lemma2}`: `reflQ_matchedProductSol_map`, `prodMap_reflQ_matchedProductSol`.
- `\label{teo_matched}` (`\label{cond_match_ref}`): `isReflection_matchedProductSol`,
  `isReflection_matchedProductSol_iff`.
- `\label{cor:mathc-inv-lnd}` and following remark:
  `isLambdaCentralizing_and_isReflection_matchedProductSol`, `isMatchedProduct_ybeLeftEquiv`,
  `ybeLeftEquiv_comp_eq_of_isLambdaCentralizing`.
- Semidirect example (Section 5.1): `isMatchedProduct_swap_semidirect`,
  `isYBESolution_matchedProductSol_swap_semidirect`,
  `isReflection_matchedProductSol_swap_semidirect`,
  `isRhoInvariant_matchedProductSol_swap_semidirect_iff`.
- Section 5.2 (`\label{cond_strong}`): `IsStrongSemilattice`, `strongSemilatticeSol`,
  `isYBESolution_strongSemilatticeSol`, `isReflection_strongSemilatticeSol`,
  `isLambdaCentralizing_strongSemilatticeSol`, `isRhoInvariant_strongSemilatticeSol`.

## Source notes

In Section 5.2, the source theorem for strong semilattices writes `\alpha \ge \beta` on
`\phi_{\beta, \alpha\beta} \kappa_\beta = \kappa_{\alpha\beta} \phi_{\beta, \alpha\beta}` and
states an equivalence. The intended compatibility quantifier is `\alpha \le \beta` (equivalently,
compatibility along all restrictions `φ h` for `h : α ≤ β`), and the necessity direction does not
hold in general even with that quantifier; `isReflection_strongSemilatticeSol` formalizes the
valid sufficiency direction, and `isReflection_matchedProductSol_iff` makes the standing
nonemptiness hypotheses `[Nonempty S] [Nonempty T]` explicit for the converse direction.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter

/-! ### Section 5.1: Matched Products of Solutions -/

section MatchedProducts

section MatchedDefinitions
variable {S T : Type*}

/-- A quadruple `(rS, rT, α, β)` satisfies the matched product conditions `(s1)`--`(s6)` if
`α : T → Equiv.Perm S` and `β : S → Equiv.Perm T` satisfy the compatibility equations relating
`ybeLeft` and `ybeRight` of `rS` and `rT`. -/
def IsMatchedProduct (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) : Prop :=
  (∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u)) ∧
  (∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a)) ∧
  (∀ (a b : S) (u : T),
    ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
      (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a)) ∧
  (∀ (a : S) (u v : T),
    ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
      (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u)) ∧
  (∀ (a c : S) (u : T),
    ybeLeft rS a (α ((β a).symm u) c) = α u (ybeLeft rS ((α u).symm a) c)) ∧
  (∀ (a : S) (u w : T),
    ybeLeft rT u (β ((α u).symm a) w) = β a (ybeLeft rT ((β a).symm u) w))

lemma isMatchedProduct_def (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) :
    IsMatchedProduct rS rT α β =
      ((∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u)) ∧
      (∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a)) ∧
      (∀ (a b : S) (u : T),
        ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
          (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a)) ∧
      (∀ (a : S) (u v : T),
        ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
          (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u)) ∧
      (∀ (a c : S) (u : T),
        ybeLeft rS a (α ((β a).symm u) c) = α u (ybeLeft rS ((α u).symm a) c)) ∧
      (∀ (a : S) (u w : T),
        ybeLeft rT u (β ((α u).symm a) w) = β a (ybeLeft rT ((β a).symm u) w))) := rfl

@[simp, grind =] lemma isMatchedProduct_iff (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) :
    IsMatchedProduct rS rT α β ↔
      (∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u)) ∧
      (∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a)) ∧
      (∀ (a b : S) (u : T),
        ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
          (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a)) ∧
      (∀ (a : S) (u v : T),
        ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
          (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u)) ∧
      (∀ (a c : S) (u : T),
        ybeLeft rS a (α ((β a).symm u) c) = α u (ybeLeft rS ((α u).symm a) c)) ∧
      (∀ (a : S) (u w : T),
        ybeLeft rT u (β ((α u).symm a) w) = β a (ybeLeft rT ((β a).symm u) w)) := Iff.rfl

lemma IsMatchedProduct.s1 {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β)
    (u v : T) : α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u) :=
  h.1 u v

lemma IsMatchedProduct.s2 {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β)
    (a b : S) : β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a) :=
  h.2.1 a b

lemma IsMatchedProduct.s3 {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β)
    (a b : S) (u : T) :
    ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
      (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a) :=
  h.2.2.1 a b u

lemma IsMatchedProduct.s4 {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β)
    (a : S) (u v : T) :
    ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
      (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u) :=
  h.2.2.2.1 a u v

lemma IsMatchedProduct.s5 {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β)
    (a c : S) (u : T) :
    ybeLeft rS a (α ((β a).symm u) c) = α u (ybeLeft rS ((α u).symm a) c) :=
  h.2.2.2.2.1 a c u

lemma IsMatchedProduct.s6 {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β)
    (a : S) (u w : T) :
    ybeLeft rT u (β ((α u).symm a) w) = β a (ybeLeft rT ((β a).symm u) w) :=
  h.2.2.2.2.2 a u w

/-- Swapping `(S, rS, α)` and `(T, rT, β)` preserves `IsMatchedProduct`. -/
theorem IsMatchedProduct.symm {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (h : IsMatchedProduct rS rT α β) :
    IsMatchedProduct rT rS β α :=
  ⟨h.2.1, h.1, fun a b u ↦ h.s4 u a b, fun a u v ↦ h.s3 u v a,
    fun a c u ↦ h.s6 u a c, fun a u w ↦ h.s5 u w a⟩

/-- The matched product map $r_S \bowtie r_T$ on $(S \times T) \times (S \times T)$ induced by
maps `rS`, `rT`, `α`, and `β`. -/
def matchedProductSol (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) (p : (S × T) × (S × T)) :
    (S × T) × (S × T) :=
  let a := p.1.1
  let u := p.1.2
  let b := p.2.1
  let v := p.2.2
  let aBar := (α u).symm a
  let uBar := (β a).symm u
  let A := α u (ybeLeft rS aBar b)
  let U := β a (ybeLeft rT uBar v)
  let ABar := (α U).symm A
  let UBar := (β A).symm U
  ((A, U),
    ((α UBar).symm (ybeRight rS (α uBar b) a),
     (β ABar).symm (ybeRight rT (β aBar v) u)))

lemma matchedProductSol_def (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) (p : (S × T) × (S × T)) :
    matchedProductSol rS rT α β p =
      let a := p.1.1
      let u := p.1.2
      let b := p.2.1
      let v := p.2.2
      let aBar := (α u).symm a
      let uBar := (β a).symm u
      let A := α u (ybeLeft rS aBar b)
      let U := β a (ybeLeft rT uBar v)
      let ABar := (α U).symm A
      let UBar := (β A).symm U
      ((A, U),
        ((α UBar).symm (ybeRight rS (α uBar b) a),
         (β ABar).symm (ybeRight rT (β aBar v) u))) := rfl

@[simp, grind =] lemma matchedProductSol_apply (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) (a b : S) (u v : T) :
    matchedProductSol rS rT α β ((a, u), (b, v)) =
      let A := α u (ybeLeft rS ((α u).symm a) b)
      let U := β a (ybeLeft rT ((β a).symm u) v)
      ((A, U),
        ((α ((β A).symm U)).symm (ybeRight rS (α ((β a).symm u) b) a),
         (β ((α U).symm A)).symm (ybeRight rT (β ((α u).symm a) v) u))) := rfl

@[simp, grind =] lemma ybeLeft_matchedProductSol (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) (a b : S) (u v : T) :
    ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v) =
      (α u (ybeLeft rS ((α u).symm a) b), β a (ybeLeft rT ((β a).symm u) v)) := rfl

@[simp, grind =] lemma ybeRight_matchedProductSol (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) (a b : S) (u v : T) :
    ybeRight (matchedProductSol rS rT α β) (b, v) (a, u) =
      let A := α u (ybeLeft rS ((α u).symm a) b)
      let U := β a (ybeLeft rT ((β a).symm u) v)
      ((α ((β A).symm U)).symm (ybeRight rS (α ((β a).symm u) b) a),
       (β ((α U).symm A)).symm (ybeRight rT (β ((α u).symm a) v) u)) := rfl

/-- Under `(s5)` and `(s6)`, `ybeLeft` of `matchedProductSol` simplifies to
`(λ_a (α_{β_a⁻¹ u} b), λ_u (β_{α_u⁻¹ a} v))`. -/
lemma ybeLeft_matchedProductSol_eq {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    (a b : S) (u v : T) :
    ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v) =
      (ybeLeft rS a (α ((β a).symm u) b), ybeLeft rT u (β ((α u).symm a) v)) := by
  simp only [ybeLeft_matchedProductSol, hmp.s5, hmp.s6]

/-- Conjugation by `Prod.swap` intertwines `matchedProductSol rS rT α β` and
`matchedProductSol rT rS β α`. -/
lemma matchedProductSol_swap (rS : S × S → S × S) (rT : T × T → T × T)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) (p q : S × T) :
    matchedProductSol rT rS β α (Prod.swap p, Prod.swap q) =
      Prod.map Prod.swap Prod.swap (matchedProductSol rS rT α β (p, q)) := rfl

/-- If `rS` and `rT` are left non-degenerate, then `matchedProductSol rS rT α β` is left
non-degenerate. -/
theorem isLeftNondegenerate_matchedProductSol {rS : S × S → S × S} {rT : T × T → T × T}
    (hlS : IsLeftNondegenerate rS) (hlT : IsLeftNondegenerate rT)
    (α : T → Equiv.Perm S) (β : S → Equiv.Perm T) :
    IsLeftNondegenerate (matchedProductSol rS rT α β) := by
  rintro ⟨a, u⟩
  have h1 : Function.Bijective (fun b : S ↦ α u (ybeLeft rS ((α u).symm a) b)) :=
    (α u).bijective.comp (hlS ((α u).symm a))
  have h2 : Function.Bijective (fun v : T ↦ β a (ybeLeft rT ((β a).symm u) v)) :=
    (β a).bijective.comp (hlT ((β a).symm u))
  have hfn : ybeLeft (matchedProductSol rS rT α β) (a, u) =
      Prod.map (fun b : S ↦ α u (ybeLeft rS ((α u).symm a) b))
        (fun v : T ↦ β a (ybeLeft rT ((β a).symm u) v)) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [hfn]
  exact h1.prodMap h2

end MatchedDefinitions

section ReflectionTheory
variable {S T : Type*}

private lemma perm_comp_apply {X : Type*} {e : Equiv.Perm X} {f : X → X}
    (h : e ∘ f = f ∘ e) (x : X) : e (f x) = f (e x) :=
  congr_fun h x

private lemma perm_symm_comp_apply {X : Type*} {e : Equiv.Perm X} {f : X → X}
    (h : e ∘ f = f ∘ e) (x : X) : e.symm (f x) = f (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, perm_comp_apply h, e.apply_symm_apply]

private lemma reflT_matchedProductSol_fst {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    (κ : S → S) (ω : T → T) (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (a b : S) (u v : T) :
    (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).1 =
      ybeLeft rS (α u (ybeLeft rS ((α u).symm a) b))
        (κ (ybeRight rS (α ((β a).symm u) b) a)) := by
  rw [reflT_apply, ybeLeft_matchedProductSol, ybeRight_matchedProductSol, Prod.map_apply,
    ybeLeft_matchedProductSol]
  dsimp only
  rw [← hmp.s5, perm_comp_apply (hα _), Equiv.apply_symm_apply]

/-- Lemma 1 (`\label{lemma1}`), part 1: computes `reflT` of `matchedProductSol` at
`((a, u), (κ b, ω v))` under `(M)`. -/
theorem reflT_matchedProductSol_map {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    let uBar := (β a).symm u
    let aBar := (α u).symm a
    let A := ybeLeft rS a (α uBar (κ b))
    let U := ybeLeft rT u (β aBar (ω v))
    reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v) =
      (ybeLeft rS A (κ (ybeRight rS (α uBar (κ b)) a)),
       ybeLeft rT U (ω (ybeRight rT (β aBar (ω v)) u))) := by
  have h1 := reflT_matchedProductSol_fst hmp κ ω hα a (κ b) u (ω v)
  have h2 := reflT_matchedProductSol_fst hmp.symm ω κ hβ u (ω v) a (κ b)
  change (_ : S × T) = _
  rw [← hmp.s5 a (κ b) u] at h1
  rw [← hmp.s6 a u (ω v)] at h2
  exact Prod.ext h1 h2

/-- Lemma 1 (`\label{lemma1}`), part 2: computes `reflT` of `matchedProductSol` at
`((a, u), (b, v))` under `(M)`. -/
theorem reflT_matchedProductSol {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    let uBar := (β a).symm u
    let aBar := (α u).symm a
    let A := α u (ybeLeft rS aBar b)
    let U := β a (ybeLeft rT uBar v)
    reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v) =
      (ybeLeft rS A (κ (ybeRight rS (α uBar b) a)),
       ybeLeft rT U (ω (ybeRight rT (β aBar v) u))) := by
  have h1 := reflT_matchedProductSol_fst hmp κ ω hα a b u v
  have h2 := reflT_matchedProductSol_fst hmp.symm ω κ hβ u v a b
  exact Prod.ext h1 h2

private lemma reflT_matchedProductSol_eq_prod {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v) =
      (reflT rS κ a (α ((β a).symm u) b), reflT rT ω u (β ((α u).symm a) v)) := by
  have h := reflT_matchedProductSol hmp hα hβ a b u v
  dsimp only at h
  rw [← hmp.s5 a b u, ← hmp.s6 a u v] at h
  exact h

private lemma reflQ_matchedProductSol_fst {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    (κ : S → S) (ω : T → T) (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (a b : S) (u v : T) :
    let t := reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)
    (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).1 =
      (α ((β t.1).symm t.2)).symm
        (ybeRight rS (κ (ybeRight rS (α ((β a).symm u) b) a))
          (ybeLeft rS a (α ((β a).symm u) b))) := by
  let p := ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)
  let q := Prod.map κ ω (ybeRight (matchedProductSol rS rT α β) (b, v) (a, u))
  have houter : (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).1 =
      (α ((β (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).1).symm
        (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).2)).symm
        (ybeRight rS (α ((β p.1).symm p.2) q.1) p.1) := rfl
  have hp1 : p.1 = ybeLeft rS a (α ((β a).symm u) b) := by
    dsimp only [p]
    rw [ybeLeft_matchedProductSol_eq hmp]
  have hq1 : α ((β p.1).symm p.2) q.1 = κ (ybeRight rS (α ((β a).symm u) b) a) := by
    dsimp only [p, q]
    rw [ybeLeft_matchedProductSol, ybeRight_matchedProductSol, Prod.map_apply]
    dsimp only
    rw [perm_comp_apply (hα _), Equiv.apply_symm_apply]
  rw [houter, hq1, hp1]

/-- Lemma 2 (`\label{lemma2}`), part 1: computes `reflQ` of `matchedProductSol` at
`((a, u), (κ b, ω v))` under `(M)`. -/
theorem reflQ_matchedProductSol_map {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    let uBar := (β a).symm u
    let aBar := (α u).symm a
    let A := ybeLeft rS a (α uBar (κ b))
    let U := ybeLeft rT u (β aBar (ω v))
    let A' := α U (ybeLeft rS ((α U).symm A) (κ ((α ((β A).symm U)).symm
      (ybeRight rS (α uBar (κ b)) a))))
    let U' := β A (ybeLeft rT ((β A).symm U) (ω ((β ((α U).symm A)).symm
      (ybeRight rT (β aBar (ω v)) u))))
    reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v) =
      ((α ((β A').symm U')).symm
        (ybeRight rS (κ (ybeRight rS (κ (α uBar b)) a)) (ybeLeft rS a (κ (α uBar b)))),
       (β ((α U').symm A')).symm
        (ybeRight rT (ω (ybeRight rT (ω (β aBar v)) u)) (ybeLeft rT u (ω (β aBar v))))) := by
  have h1 := reflQ_matchedProductSol_fst hmp κ ω hα a (κ b) u (ω v)
  have h2 := reflQ_matchedProductSol_fst hmp.symm ω κ hβ u (ω v) a (κ b)
  change (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).2 =
    (β ((α (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).2).symm
      (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).1)).symm
      (ybeRight rT (ω (ybeRight rT (β ((α u).symm a) (ω v)) u))
        (ybeLeft rT u (β ((α u).symm a) (ω v)))) at h2
  dsimp only at h1 h2 ⊢
  have hA' : (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).1 =
      α (ybeLeft rT u (β ((α u).symm a) (ω v)))
        (ybeLeft rS ((α (ybeLeft rT u (β ((α u).symm a) (ω v)))).symm
          (ybeLeft rS a (α ((β a).symm u) (κ b))))
          (κ ((α ((β (ybeLeft rS a (α ((β a).symm u) (κ b)))).symm
            (ybeLeft rT u (β ((α u).symm a) (ω v))))).symm
            (ybeRight rS (α ((β a).symm u) (κ b)) a)))) := by
    rw [reflT_apply, ybeLeft_matchedProductSol, ybeLeft_matchedProductSol_eq hmp,
      ybeRight_matchedProductSol, Prod.map_apply]
    dsimp only
    rw [← hmp.s5 a (κ b) u, ← hmp.s6 a u (ω v)]
  have hU' : (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).2 =
      β (ybeLeft rS a (α ((β a).symm u) (κ b)))
        (ybeLeft rT ((β (ybeLeft rS a (α ((β a).symm u) (κ b)))).symm
          (ybeLeft rT u (β ((α u).symm a) (ω v))))
          (ω ((β ((α (ybeLeft rT u (β ((α u).symm a) (ω v)))).symm
            (ybeLeft rS a (α ((β a).symm u) (κ b))))).symm
            (ybeRight rT (β ((α u).symm a) (ω v)) u)))) := by
    rw [reflT_apply, ybeLeft_matchedProductSol, ybeLeft_matchedProductSol_eq hmp,
      ybeRight_matchedProductSol, Prod.map_apply]
    dsimp only
    rw [← hmp.s5 a (κ b) u, ← hmp.s6 a u (ω v)]
  rw [perm_comp_apply (hα ((β a).symm u))] at h1
  rw [perm_comp_apply (hβ ((α u).symm a))] at h2
  rw [hA', hU'] at h1 h2
  exact Prod.ext h1 h2

/-- Lemma 2 (`\label{lemma2}`), part 2: computes `(κ × ω) (reflQ ... (a, u) (b, v))` under `(M)`
(with the inner right translation included in the first coordinate). -/
theorem prodMap_reflQ_matchedProductSol {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    let uBar := (β a).symm u
    let aBar := (α u).symm a
    let A := α u (ybeLeft rS aBar b)
    let U := β a (ybeLeft rT uBar v)
    let A'' := α U (ybeLeft rS ((α U).symm A) (κ ((α ((β A).symm U)).symm
      (ybeRight rS (α uBar b) a))))
    let U'' := β A (ybeLeft rT ((β A).symm U) (ω ((β ((α U).symm A)).symm
      (ybeRight rT (β aBar v) u))))
    Prod.map κ ω (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)) =
      ((α ((β A'').symm U'')).symm
        (κ (ybeRight rS (κ (ybeRight rS (α uBar b) a)) (ybeLeft rS a (α uBar b)))),
       (β ((α U'').symm A'')).symm
        (ω (ybeRight rT (ω (ybeRight rT (β aBar v) u)) (ybeLeft rT u (β aBar v))))) := by
  have h1 := congr_arg κ (reflQ_matchedProductSol_fst hmp κ ω hα a b u v)
  have h2 := congr_arg ω (reflQ_matchedProductSol_fst hmp.symm ω κ hβ u v a b)
  change ω (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).2 =
    ω ((β ((α (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).2).symm
      (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).1)).symm
      (ybeRight rT (ω (ybeRight rT (β ((α u).symm a) v) u))
        (ybeLeft rT u (β ((α u).symm a) v)))) at h2
  dsimp only at h1 h2 ⊢
  rw [← perm_symm_comp_apply (hα _)] at h1
  rw [← perm_symm_comp_apply (hβ _)] at h2
  exact Prod.ext h1 h2

private lemma reflQ_matchedProductSol_map_eq_reflT {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    let t' := reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)
    reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v) =
      ((α ((β t'.1).symm t'.2)).symm (reflQ rS κ a (κ (α ((β a).symm u) b))),
       (β ((α t'.2).symm t'.1)).symm (reflQ rT ω u (ω (β ((α u).symm a) v)))) := by
  have h1 := reflQ_matchedProductSol_fst hmp κ ω hα a (κ b) u (ω v)
  have h2 := reflQ_matchedProductSol_fst hmp.symm ω κ hβ u (ω v) a (κ b)
  change (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).2 =
    (β ((α (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).2).symm
      (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v)).1)).symm
      (ybeRight rT (ω (ybeRight rT (β ((α u).symm a) (ω v)) u))
        (ybeLeft rT u (β ((α u).symm a) (ω v)))) at h2
  dsimp only at h1 h2 ⊢
  rw [perm_comp_apply (hα ((β a).symm u))] at h1
  rw [perm_comp_apply (hβ ((α u).symm a))] at h2
  exact Prod.ext h1 h2

private lemma prodMap_reflQ_matchedProductSol_eq_reflT {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (a b : S) (u v : T) :
    let t'' := reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)
    Prod.map κ ω (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)) =
      ((α ((β t''.1).symm t''.2)).symm (κ (reflQ rS κ a (α ((β a).symm u) b))),
       (β ((α t''.2).symm t''.1)).symm (ω (reflQ rT ω u (β ((α u).symm a) v)))) := by
  have h1 := congr_arg κ (reflQ_matchedProductSol_fst hmp κ ω hα a b u v)
  have h2 := congr_arg ω (reflQ_matchedProductSol_fst hmp.symm ω κ hβ u v a b)
  change ω (reflQ (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).2 =
    ω ((β ((α (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).2).symm
      (reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v)).1)).symm
      (ybeRight rT (ω (ybeRight rT (β ((α u).symm a) v) u))
        (ybeLeft rT u (β ((α u).symm a) v)))) at h2
  dsimp only at h1 h2 ⊢
  rw [← perm_symm_comp_apply (hα _)] at h1
  rw [← perm_symm_comp_apply (hβ _)] at h2
  exact Prod.ext h1 h2

/-- Forward direction of Theorem `\label{teo_matched}`: if `κ` and `ω` are reflections for `rS`
and `rT` satisfying `(M)`, then `Prod.map κ ω` is a reflection for `matchedProductSol rS rT α β`
(without requiring nonemptiness of `S` or `T`). -/
theorem isReflection_matchedProductSol {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (hκ : IsReflection rS κ) (hω : IsReflection rT ω) :
    IsReflection (matchedProductSol rS rT α β) (Prod.map κ ω) := by
  rw [isReflection_iff_reflT_reflQ]
  have hκ' := (isReflection_iff_reflT_reflQ rS κ).mp hκ
  have hω' := (isReflection_iff_reflT_reflQ rT ω).mp hω
  have ht : ∀ p q : S × T,
      reflT (matchedProductSol rS rT α β) (Prod.map κ ω) p (Prod.map κ ω q) =
        reflT (matchedProductSol rS rT α β) (Prod.map κ ω) p q := by
    rintro ⟨a, u⟩ ⟨b, v⟩
    rw [Prod.map_apply, reflT_matchedProductSol_eq_prod hmp hα hβ,
      reflT_matchedProductSol_eq_prod hmp hα hβ]
    rw [perm_comp_apply (hα ((β a).symm u)), perm_comp_apply (hβ ((α u).symm a))]
    exact Prod.ext (hκ'.1 a (α ((β a).symm u) b)) (hω'.1 u (β ((α u).symm a) v))
  refine ⟨ht, fun ⟨a, u⟩ ⟨b, v⟩ ↦ ?_⟩
  rw [Prod.map_apply, reflQ_matchedProductSol_map_eq_reflT hmp hα hβ,
    prodMap_reflQ_matchedProductSol_eq_reflT hmp hα hβ]
  have htuv : reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b, ω v) =
      reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b, v) := ht (a, u) (b, v)
  rw [htuv, hκ'.2 a (α ((β a).symm u) b), hω'.2 u (β ((α u).symm a) v)]

/-- Left component of the converse direction of Theorem `\label{teo_matched}` (requires `T` to be
nonempty). -/
theorem isReflection_left_of_matchedProductSol [Nonempty T]
    {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (h : IsReflection (matchedProductSol rS rT α β) (Prod.map κ ω)) :
    IsReflection rS κ := by
  obtain ⟨u⟩ := ‹Nonempty T›
  have h' := (isReflection_iff_reflT_reflQ _ _).mp h
  rw [isReflection_iff_reflT_reflQ]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · let b' := (α ((β a).symm u)).symm b
    have hb' : α ((β a).symm u) b' = b := Equiv.apply_symm_apply _ _
    have ht := congr_arg Prod.fst (h'.1 (a, u) (b', u))
    rw [Prod.map_apply, reflT_matchedProductSol_eq_prod hmp hα hβ,
      reflT_matchedProductSol_eq_prod hmp hα hβ] at ht
    dsimp only at ht
    rwa [perm_comp_apply (hα ((β a).symm u)), hb'] at ht
  · let b' := (α ((β a).symm u)).symm b
    have hb' : α ((β a).symm u) b' = b := Equiv.apply_symm_apply _ _
    have htuv : reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (κ b', ω u) =
        reflT (matchedProductSol rS rT α β) (Prod.map κ ω) (a, u) (b', u) := by
      simpa only [Prod.map_apply] using h'.1 (a, u) (b', u)
    have hq := congr_arg Prod.fst (h'.2 (a, u) (b', u))
    rw [Prod.map_apply, reflQ_matchedProductSol_map_eq_reflT hmp hα hβ,
      prodMap_reflQ_matchedProductSol_eq_reflT hmp hα hβ] at hq
    dsimp only at hq
    rw [htuv] at hq
    have hq' := (α _).symm.injective hq
    rwa [hb'] at hq'

/-- Right component of the converse direction of Theorem `\label{teo_matched}` (requires `S` to be
nonempty). -/
theorem isReflection_right_of_matchedProductSol [Nonempty S]
    {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (h : IsReflection (matchedProductSol rS rT α β) (Prod.map κ ω)) :
    IsReflection rT ω := by
  apply isReflection_left_of_matchedProductSol hmp.symm hβ hα
  rw [isReflection_iff_forall] at h ⊢
  rintro ⟨u, a⟩ ⟨v, b⟩
  have h1 := congr_arg (Prod.map Prod.swap Prod.swap) (h (a, u) (b, v))
  exact h1

/-- Theorem `\label{teo_matched}`: for nonempty `S` and `T`, under `IsMatchedProduct` and `(M)`,
`κ` and `ω` are reflections for `rS` and `rT` if and only if `Prod.map κ ω` is a reflection for
`matchedProductSol rS rT α β`. -/
theorem isReflection_matchedProductSol_iff [Nonempty S] [Nonempty T]
    {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a) :
    (IsReflection rS κ ∧ IsReflection rT ω) ↔
      IsReflection (matchedProductSol rS rT α β) (Prod.map κ ω) :=
  ⟨fun ⟨hκ, hω⟩ ↦ isReflection_matchedProductSol hmp hα hβ hκ hω,
   fun h ↦ ⟨isReflection_left_of_matchedProductSol hmp hα hβ h,
     isReflection_right_of_matchedProductSol hmp hα hβ h⟩⟩

/-- If `κ` and `ω` are `λ`-centralizing for `rS` and `rT` and satisfy `(M)`, then `Prod.map κ ω`
is `λ`-centralizing for `matchedProductSol rS rT α β`. -/
theorem isLambdaCentralizing_matchedProductSol {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T}
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (hκ : IsLambdaCentralizing rS κ) (hω : IsLambdaCentralizing rT ω) :
    IsLambdaCentralizing (matchedProductSol rS rT α β) (Prod.map κ ω) := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  simp only [Prod.map_apply, ybeLeft_matchedProductSol, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [hκ ((α u).symm a) b, perm_comp_apply (hα u)]
  · rw [hω ((β a).symm u) v, perm_comp_apply (hβ a)]

/-- Corollary `\label{cor:mathc-inv-lnd}`: for involutive left non-degenerate solutions `rS` and
`rT` forming a matched product, if `κ` and `ω` are `λ`-centralizing maps satisfying `(M)`, then
`Prod.map κ ω` is a `λ`-centralizing reflection for `matchedProductSol rS rT α β`. -/
theorem isLambdaCentralizing_and_isReflection_matchedProductSol
    {rS : S × S → S × S} {rT : T × T → T × T}
    (hinvS : IsInvolutiveYBESolution rS) (hlS : IsLeftNondegenerate rS)
    (hinvT : IsInvolutiveYBESolution rT) (hlT : IsLeftNondegenerate rT)
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T} (hmp : IsMatchedProduct rS rT α β)
    {κ : S → S} {ω : T → T} (hα : ∀ u : T, α u ∘ κ = κ ∘ α u) (hβ : ∀ a : S, β a ∘ ω = ω ∘ β a)
    (hκ : IsLambdaCentralizing rS κ) (hω : IsLambdaCentralizing rT ω) :
    IsLambdaCentralizing (matchedProductSol rS rT α β) (Prod.map κ ω) ∧
      IsReflection (matchedProductSol rS rT α β) (Prod.map κ ω) :=
  ⟨isLambdaCentralizing_matchedProductSol hα hβ hκ hω,
   isReflection_matchedProductSol hmp hα hβ
     (hκ.isReflection_of_involutive_leftNondegenerate hinvS hlS)
     (hω.isReflection_of_involutive_leftNondegenerate hinvT hlT)⟩

/-- For an involutive left non-degenerate solution `(X, r)`, choosing `α = ybeLeftEquiv hl` and
`β = ybeLeftEquiv hl` yields a matched product `(r, r, α, β)`. -/
theorem isMatchedProduct_ybeLeftEquiv {X : Type*} {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r) :
    IsMatchedProduct r r (ybeLeftEquiv hl) (ybeLeftEquiv hl) := by
  have hfst : ∀ x y : X, ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x := fun x y ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.fst (hinv.2 (x, y))
  have hrho : ∀ x y : X, ybeRight r y x = (ybeLeftEquiv hl (ybeLeft r x y)).symm x := fun x y ↦
    ((Equiv.symm_apply_eq _).mpr (hfst x y).symm).symm
  have hs1 : ∀ u v : X,
      ybeLeftEquiv hl u * ybeLeftEquiv hl v =
        ybeLeftEquiv hl (ybeLeft r u v) * ybeLeftEquiv hl (ybeRight r v u) := fun u v ↦ by
    ext z
    simpa only [Equiv.Perm.mul_apply, ybeLeftEquiv_apply] using ybe_y1 hinv.1 u v z
  have hs5 : ∀ a c u : X,
      ybeLeft r a (ybeLeftEquiv hl ((ybeLeftEquiv hl a).symm u) c) =
        ybeLeftEquiv hl u (ybeLeft r ((ybeLeftEquiv hl u).symm a) c) := fun a c u ↦ by
    have hu : ybeLeft r a ((ybeLeftEquiv hl a).symm u) = u := ybeLeft_ybeLeftEquiv_symm hl a u
    have hy1 := ybe_y1 hinv.1 a ((ybeLeftEquiv hl a).symm u) c
    rwa [hu, hrho a ((ybeLeftEquiv hl a).symm u), hu] at hy1
  have hs3 : ∀ a b u : X,
      ybeRight r ((ybeLeftEquiv hl u).symm b) ((ybeLeftEquiv hl (ybeLeftEquiv hl a u)).symm a) =
        (ybeLeftEquiv hl (ybeLeftEquiv hl (ybeRight r b a)
          ((ybeLeftEquiv hl b).symm u))).symm (ybeRight r b a) := fun a b u ↦ by
    let x := (ybeLeftEquiv hl (ybeLeft r a u)).symm a
    have hcomp1 : ybeLeftEquiv hl (ybeLeft r a u) * ybeLeftEquiv hl x =
        ybeLeftEquiv hl a * ybeLeftEquiv hl u := by
      ext z
      simpa only [Equiv.Perm.mul_apply, ybeLeftEquiv_apply, x,
        ybeLeftEquiv_symm_ybeLeft] using hs5 (ybeLeft r a u) z a
    have hcomp2 : ybeLeftEquiv hl (ybeLeft r a b) * ybeLeftEquiv hl (ybeRight r b a) =
        ybeLeftEquiv hl a * ybeLeftEquiv hl b := (hs1 a b).symm
    have hev1 : ybeLeft r (ybeLeft r a u) (ybeLeft r x ((ybeLeftEquiv hl u).symm b)) =
        ybeLeft r a b := by
      have h := congr_arg (fun e : Equiv.Perm X ↦ e ((ybeLeftEquiv hl u).symm b)) hcomp1
      simpa only [Equiv.Perm.mul_apply, ybeLeftEquiv_apply, ybeLeft_ybeLeftEquiv_symm] using h
    have hev2 : ybeLeft r (ybeLeft r a b)
        (ybeLeft r (ybeRight r b a) ((ybeLeftEquiv hl b).symm u)) =
        ybeLeft r a u := by
      have h := congr_arg (fun e : Equiv.Perm X ↦ e ((ybeLeftEquiv hl b).symm u)) hcomp2
      simpa only [Equiv.Perm.mul_apply, ybeLeftEquiv_apply, ybeLeft_ybeLeftEquiv_symm] using h
    have hy1l : ybeLeftEquiv hl (ybeLeft r a u) *
          ybeLeftEquiv hl (ybeLeft r x ((ybeLeftEquiv hl u).symm b)) =
        ybeLeftEquiv hl (ybeLeft r a b) *
          ybeLeftEquiv hl (ybeLeft r (ybeRight r b a) ((ybeLeftEquiv hl b).symm u)) := by
      calc ybeLeftEquiv hl (ybeLeft r a u) *
            ybeLeftEquiv hl (ybeLeft r x ((ybeLeftEquiv hl u).symm b))
          = ybeLeftEquiv hl (ybeLeft r (ybeLeft r a u)
              (ybeLeft r x ((ybeLeftEquiv hl u).symm b))) *
            ybeLeftEquiv hl (ybeRight r (ybeLeft r x ((ybeLeftEquiv hl u).symm b))
              (ybeLeft r a u)) := hs1 _ _
        _ = ybeLeftEquiv hl (ybeLeft r a b) *
            ybeLeftEquiv hl ((ybeLeftEquiv hl (ybeLeft r a b)).symm (ybeLeft r a u)) := by
          rw [hev1, hrho (ybeLeft r a u) (ybeLeft r x ((ybeLeftEquiv hl u).symm b)), hev1]
        _ = ybeLeftEquiv hl (ybeLeft r a b) *
            ybeLeftEquiv hl (ybeLeft r (ybeRight r b a) ((ybeLeftEquiv hl b).symm u)) := by
          rw [← hev2, ybeLeftEquiv_symm_ybeLeft]
    have hc := congr_arg (fun e : Equiv.Perm X ↦ e.symm a) hy1l
    change (ybeLeftEquiv hl (ybeLeft r x ((ybeLeftEquiv hl u).symm b))).symm
        ((ybeLeftEquiv hl (ybeLeft r a u)).symm a) =
      (ybeLeftEquiv hl (ybeLeft r (ybeRight r b a) ((ybeLeftEquiv hl b).symm u))).symm
        ((ybeLeftEquiv hl (ybeLeft r a b)).symm a) at hc
    rw [← hrho x ((ybeLeftEquiv hl u).symm b), ← hrho a b] at hc
    exact hc
  exact ⟨hs1, hs1, fun a b u ↦ hs3 a b u, fun a u v ↦ hs3 u v a,
    fun a c u ↦ hs5 a c u, fun a u w ↦ hs5 u w a⟩

/-- When `α_u = λ_u` (`ybeLeftEquiv hl u`), `λ`-centralizing implies condition `(M)`
automatically (Remark after `\label{cor:mathc-inv-lnd}`). -/
theorem ybeLeftEquiv_comp_eq_of_isLambdaCentralizing {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) {κ : X → X} (hκ : IsLambdaCentralizing r κ) (u : X) :
    (ybeLeftEquiv hl u : X → X) ∘ κ = κ ∘ (ybeLeftEquiv hl u : X → X) :=
  funext fun x ↦ hκ u x

/-- Full specialization of Corollary `\label{cor:mathc-inv-lnd}` to `α = β = ybeLeftEquiv hl`
for an involutive left non-degenerate solution `(X, r)`. -/
theorem isLambdaCentralizing_and_isReflection_matchedProductSol_ybeLeftEquiv {X : Type*}
    {r : X × X → X × X} (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r)
    {κ ω : X → X} (hκ : IsLambdaCentralizing r κ) (hω : IsLambdaCentralizing r ω) :
    IsLambdaCentralizing (matchedProductSol r r (ybeLeftEquiv hl) (ybeLeftEquiv hl))
        (Prod.map κ ω) ∧
      IsReflection (matchedProductSol r r (ybeLeftEquiv hl) (ybeLeftEquiv hl)) (Prod.map κ ω) :=
  isLambdaCentralizing_and_isReflection_matchedProductSol hinv hl hinv hl
    (isMatchedProduct_ybeLeftEquiv hinv hl)
    (ybeLeftEquiv_comp_eq_of_isLambdaCentralizing hl hκ)
    (ybeLeftEquiv_comp_eq_of_isLambdaCentralizing hl hω)
    hκ hω

end ReflectionTheory

section SemidirectExample
variable {S T : Type*}

/-- Semidirect product example (Section 5.1): for `rS = Prod.swap`, `rT = Prod.swap`,
`β _ = 1`, and commuting `α : T → Equiv.Perm S`, `(Prod.swap, Prod.swap, α, fun _ ↦ 1)` is a
matched product. -/
theorem isMatchedProduct_swap_semidirect (α : T → Equiv.Perm S)
    (hcomm : ∀ u v : T, α u * α v = α v * α u) :
    IsMatchedProduct (Prod.swap : S × S → S × S) (Prod.swap : T × T → T × T) α
      (fun _ : S ↦ (1 : Equiv.Perm T)) := by
  refine ⟨fun u v ↦ hcomm u v, fun _ _ ↦ rfl, fun a b u ↦ ?_, fun a u v ↦ rfl,
    fun a c u ↦ rfl, fun a u w ↦ rfl⟩
  have h1 : ((1 : Equiv.Perm T)).symm u = u := rfl
  simp only [ybeRight_swap, Equiv.Perm.coe_one, id_eq, h1]

/-- The semidirect product of `Prod.swap` by commuting `α : T → Equiv.Perm S` is a
Yang--Baxter solution. -/
theorem isYBESolution_matchedProductSol_swap_semidirect (α : T → Equiv.Perm S)
    (hcomm : ∀ u v : T, α u * α v = α v * α u) :
    IsYBESolution (matchedProductSol (Prod.swap : S × S → S × S) (Prod.swap : T × T → T × T)
      α (fun _ : S ↦ (1 : Equiv.Perm T))) := by
  rw [isYBESolution_iff_forall]
  rintro ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩
  have hcomm' : ∀ u₁ u₂ : T, ∀ x : S, α u₁ (α u₂ x) = α u₂ (α u₁ x) := fun u₁ u₂ x ↦
    congr_arg (fun e : Equiv.Perm S ↦ e x) (hcomm u₁ u₂)
  have h2 : ∀ u₁ u₂ : T, ∀ x : S,
      (α u₁).symm ((α u₂).symm x) = (α u₂).symm ((α u₁).symm x) := fun u₁ u₂ x ↦ by
    apply (α u₂).injective
    apply (α u₁).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hcomm' u₁ u₂,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h3 : ∀ u₁ u₂ : T, ∀ x : S, (α u₁).symm (α u₂ x) = α u₂ ((α u₁).symm x) := fun u₁ u₂ x ↦ by
    apply (α u₁).injective
    rw [Equiv.apply_symm_apply, hcomm' u₁ u₂, Equiv.apply_symm_apply]
  have hOne : ∀ t : T, ((1 : Equiv.Perm T)).symm t = t := fun _ ↦ rfl
  simp only [map12_apply, map23_apply, matchedProductSol_apply, ybeLeft_swap, ybeRight_swap,
    Equiv.Perm.coe_one, id_eq, hOne]
  simp only [hcomm', h2, h3]

/-- In the semidirect example, `Prod.map id ω` is always a reflection for
`matchedProductSol Prod.swap Prod.swap α (fun _ ↦ 1)` for any map `ω : T → T`. -/
theorem isReflection_matchedProductSol_swap_semidirect (α : T → Equiv.Perm S)
    (hcomm : ∀ u v : T, α u * α v = α v * α u) (ω : T → T) :
    IsReflection (matchedProductSol (Prod.swap : S × S → S × S) (Prod.swap : T × T → T × T)
      α (fun _ : S ↦ (1 : Equiv.Perm T))) (Prod.map id ω) := by
  refine isReflection_matchedProductSol (isMatchedProduct_swap_semidirect α hcomm)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ ?_
  · rw [isReflection_iff_forall]
    intro _ _
    rfl
  · rw [isReflection_iff_forall]
    intro _ _
    rfl

/-- Characterization of `ρ`-invariance in the semidirect example (Section 5.1):
`Prod.map id ω` is `ρ`-invariant iff `α u = α (ω u)` for all `u : T`. -/
theorem isRhoInvariant_matchedProductSol_swap_semidirect_iff (α : T → Equiv.Perm S) (ω : T → T) :
    IsRhoInvariant (matchedProductSol (Prod.swap : S × S → S × S) (Prod.swap : T × T → T × T)
      α (fun _ : S ↦ (1 : Equiv.Perm T))) (Prod.map id ω) ↔ ∀ u : T, α u = α (ω u) := by
  have hOne : ∀ t : T, ((1 : Equiv.Perm T)).symm t = t := fun _ ↦ rfl
  rw [isRhoInvariant_iff]
  constructor
  · intro h u
    apply Equiv.symm_bijective.injective
    ext a
    have ha := congr_arg Prod.fst (h (a, u) (a, u))
    simp only [Prod.map_apply, id_eq, ybeRight_matchedProductSol, ybeRight_swap, ybeLeft_swap,
      Equiv.Perm.coe_one, hOne] at ha
    exact ha.symm
  · intro h ⟨b, v⟩ ⟨a, u⟩
    simp only [Prod.map_apply, id_eq, ybeRight_matchedProductSol, ybeRight_swap, ybeLeft_swap,
      Equiv.Perm.coe_one, hOne, h v]

/-- Concrete witness on `Bool` for the semidirect example (Section 5.1): `id` and `ω` are
`ρ`-invariant reflections for `Prod.swap`, yet `Prod.map id ω` fails to be `ρ`-invariant for the
matched product when `α u ≠ α (ω u)`. -/
theorem not_isRhoInvariant_matchedProductSol_swap_semidirect_bool :
    let α : Bool → Equiv.Perm Bool := fun u ↦ if u then Equiv.swap false true else 1
    let ω : Bool → Bool := fun _ ↦ false
    IsYBESolution (matchedProductSol (Prod.swap : Bool × Bool → Bool × Bool)
        (Prod.swap : Bool × Bool → Bool × Bool) α (fun _ ↦ 1)) ∧
      IsRhoInvariant (Prod.swap : Bool × Bool → Bool × Bool) id ∧
      IsRhoInvariant (Prod.swap : Bool × Bool → Bool × Bool) ω ∧
      IsReflection (matchedProductSol (Prod.swap : Bool × Bool → Bool × Bool)
        (Prod.swap : Bool × Bool → Bool × Bool) α (fun _ ↦ 1)) (Prod.map id ω) ∧
      ¬ IsRhoInvariant (matchedProductSol (Prod.swap : Bool × Bool → Bool × Bool)
        (Prod.swap : Bool × Bool → Bool × Bool) α (fun _ ↦ 1)) (Prod.map id ω) := by
  intro α ω
  have hcomm : ∀ u v : Bool, α u * α v = α v * α u := by
    intro u v
    cases u <;> cases v <;> rfl
  refine ⟨isYBESolution_matchedProductSol_swap_semidirect α hcomm,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    isReflection_matchedProductSol_swap_semidirect α hcomm ω, ?_⟩
  rw [isRhoInvariant_matchedProductSol_swap_semidirect_iff]
  intro h
  have htrue := congr_arg (fun e : Equiv.Perm Bool ↦ e false) (h true)
  simp only [α, ω, ↓reduceIte, Bool.false_eq_true, Equiv.swap_apply_left, Equiv.Perm.coe_one,
    id_eq] at htrue
  exact absurd htrue (by decide)

end SemidirectExample

end MatchedProducts

/-! ### Section 5.2: Strong Semilattices of Solutions -/

section StrongSemilattices

section SemilatticeDefinitions

/-- Strong semilattice compatibility for a family of maps `r α : X α × X α → X α × X α` over a
meet-semilattice `Y` with transition maps `φ h : X α → X β` (`β ≤ α`): identity at `le_refl`,
functoriality under composition, and equivariance with `(r α)` and `(r β)`. -/
def IsStrongSemilattice (Y : Type*) [SemilatticeInf Y] (X : Y → Type*)
    (r : ∀ α : Y, X α × X α → X α × X α) (φ : ∀ {α β : Y}, β ≤ α → X α → X β) : Prop :=
  (∀ (α : Y) (x : X α), φ (le_refl α) x = x) ∧
  (∀ {α β γ : Y} (h1 : γ ≤ β) (h2 : β ≤ α) (x : X α),
    φ h1 (φ h2 x) = φ (h1.trans h2) x) ∧
  (∀ {α β : Y} (h : β ≤ α) (p : X α × X α),
    Prod.map (φ h) (φ h) (r α p) = r β (Prod.map (φ h) (φ h) p))

lemma isStrongSemilattice_def (Y : Type*) [SemilatticeInf Y] (X : Y → Type*)
    (r : ∀ α : Y, X α × X α → X α × X α) (φ : ∀ {α β : Y}, β ≤ α → X α → X β) :
    IsStrongSemilattice Y X r φ =
      ((∀ (α : Y) (x : X α), φ (le_refl α) x = x) ∧
      (∀ {α β γ : Y} (h1 : γ ≤ β) (h2 : β ≤ α) (x : X α),
        φ h1 (φ h2 x) = φ (h1.trans h2) x) ∧
      (∀ {α β : Y} (h : β ≤ α) (p : X α × X α),
        Prod.map (φ h) (φ h) (r α p) = r β (Prod.map (φ h) (φ h) p))) := rfl

@[simp, grind =] lemma isStrongSemilattice_iff (Y : Type*) [SemilatticeInf Y] (X : Y → Type*)
    (r : ∀ α : Y, X α × X α → X α × X α) (φ : ∀ {α β : Y}, β ≤ α → X α → X β) :
    IsStrongSemilattice Y X r φ ↔
      (∀ (α : Y) (x : X α), φ (le_refl α) x = x) ∧
      (∀ {α β γ : Y} (h1 : γ ≤ β) (h2 : β ≤ α) (x : X α),
        φ h1 (φ h2 x) = φ (h1.trans h2) x) ∧
      (∀ {α β : Y} (h : β ≤ α) (p : X α × X α),
        Prod.map (φ h) (φ h) (r α p) = r β (Prod.map (φ h) (φ h) p)) := Iff.rfl

variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}

lemma IsStrongSemilattice.id {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    (α : Y) (x : X α) : φ (le_refl α) x = x :=
  hs.1 α x

lemma IsStrongSemilattice.comp {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    {α β γ : Y} (h1 : γ ≤ β) (h2 : β ≤ α) (x : X α) :
    φ h1 (φ h2 x) = φ (h1.trans h2) x :=
  hs.2.1 h1 h2 x

lemma IsStrongSemilattice.map_sol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    {α β : Y} (h : β ≤ α) (p : X α × X α) :
    Prod.map (φ h) (φ h) (r α p) = r β (Prod.map (φ h) (φ h) p) :=
  hs.2.2 h p

lemma IsStrongSemilattice.ybeLeft_map {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    {α β : Y} (h : β ≤ α) (x y : X α) :
    φ h (ybeLeft (r α) x y) = ybeLeft (r β) (φ h x) (φ h y) :=
  congr_arg Prod.fst (hs.map_sol h (x, y))

lemma IsStrongSemilattice.ybeRight_map {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    {α β : Y} (h : β ≤ α) (y x : X α) :
    φ h (ybeRight (r α) y x) = ybeRight (r β) (φ h y) (φ h x) :=
  congr_arg Prod.snd (hs.map_sol h (x, y))

/-- Strong semilattice map on `(Σ α : Y, X α) × (Σ α : Y, X α)` built from component maps `r α`
and transition maps `φ`. -/
def strongSemilatticeSol
    (r : ∀ α : Y, X α × X α → X α × X α) (φ : ∀ {α β : Y}, β ≤ α → X α → X β)
    (p : (Σ α : Y, X α) × (Σ α : Y, X α)) : (Σ α : Y, X α) × (Σ α : Y, X α) :=
  let α := p.1.1
  let a := p.1.2
  let β := p.2.1
  let b := p.2.2
  let q := r (α ⊓ β) (φ inf_le_left a, φ inf_le_right b)
  (⟨α ⊓ β, q.1⟩, ⟨α ⊓ β, q.2⟩)

lemma strongSemilatticeSol_def (r : ∀ α : Y, X α × X α → X α × X α)
    (φ : ∀ {α β : Y}, β ≤ α → X α → X β) (p : (Σ α : Y, X α) × (Σ α : Y, X α)) :
    strongSemilatticeSol r φ p =
      let α := p.1.1
      let a := p.1.2
      let β := p.2.1
      let b := p.2.2
      let q := r (α ⊓ β) (φ inf_le_left a, φ inf_le_right b)
      (⟨α ⊓ β, q.1⟩, ⟨α ⊓ β, q.2⟩) := rfl

@[simp, grind =] lemma strongSemilatticeSol_apply (r : ∀ α : Y, X α × X α → X α × X α)
    (φ : ∀ {α β : Y}, β ≤ α → X α → X β) (α β : Y) (a : X α) (b : X β) :
    strongSemilatticeSol r φ (⟨α, a⟩, ⟨β, b⟩) =
      let q := r (α ⊓ β) (φ inf_le_left a, φ inf_le_right b)
      (⟨α ⊓ β, q.1⟩, ⟨α ⊓ β, q.2⟩) := rfl

@[simp, grind =] lemma ybeLeft_strongSemilatticeSol (r : ∀ α : Y, X α × X α → X α × X α)
    (φ : ∀ {α β : Y}, β ≤ α → X α → X β) (α β : Y) (a : X α) (b : X β) :
    ybeLeft (strongSemilatticeSol r φ) ⟨α, a⟩ ⟨β, b⟩ =
      ⟨α ⊓ β, ybeLeft (r (α ⊓ β)) (φ inf_le_left a) (φ inf_le_right b)⟩ := rfl

@[simp, grind =] lemma ybeRight_strongSemilatticeSol (r : ∀ α : Y, X α × X α → X α × X α)
    (φ : ∀ {α β : Y}, β ≤ α → X α → X β) (α β : Y) (a : X α) (b : X β) :
    ybeRight (strongSemilatticeSol r φ) ⟨β, b⟩ ⟨α, a⟩ =
      ⟨α ⊓ β, ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)⟩ := rfl

lemma ybeLeft_strongSemilatticeSol_diag {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    (μ : Y) (x y : X μ) :
    ybeLeft (strongSemilatticeSol r φ) ⟨μ, x⟩ ⟨μ, y⟩ = ⟨μ, ybeLeft (r μ) x y⟩ := by
  have h : ∀ (μ' : Y) (hm : μ' = μ) (h1 h2 : μ' ≤ μ),
      (⟨μ', ybeLeft (r μ') (φ h1 x) (φ h2 y)⟩ : Σ α : Y, X α) = ⟨μ, ybeLeft (r μ) x y⟩ := by
    intro μ' hm h1 h2
    subst hm
    simp only [hs.id]
  exact h (μ ⊓ μ) (inf_idem μ) inf_le_left inf_le_right

lemma ybeRight_strongSemilatticeSol_diag {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    (μ : Y) (y x : X μ) :
    ybeRight (strongSemilatticeSol r φ) ⟨μ, y⟩ ⟨μ, x⟩ = ⟨μ, ybeRight (r μ) y x⟩ := by
  have h : ∀ (μ' : Y) (hm : μ' = μ) (h1 h2 : μ' ≤ μ),
      (⟨μ', ybeRight (r μ') (φ h1 y) (φ h2 x)⟩ : Σ α : Y, X α) = ⟨μ, ybeRight (r μ) y x⟩ := by
    intro μ' hm h1 h2
    subst hm
    simp only [hs.id]
  exact h (μ ⊓ μ) (inf_idem μ) inf_le_right inf_le_left

end SemilatticeDefinitions

section SemilatticeTheorems
variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}

private lemma sigma_mk_ybe_congr {α β γ μ₁ μ₂ : Y} (hμ : μ₁ = μ₂)
    (F : ∀ μ : Y, μ ≤ α → μ ≤ β → μ ≤ γ → X μ)
    (h1α : μ₁ ≤ α) (h1β : μ₁ ≤ β) (h1γ : μ₁ ≤ γ)
    (h2α : μ₂ ≤ α) (h2β : μ₂ ≤ β) (h2γ : μ₂ ≤ γ) :
    (⟨μ₁, F μ₁ h1α h1β h1γ⟩ : Σ i : Y, X i) = ⟨μ₂, F μ₂ h2α h2β h2γ⟩ := by
  subst hμ
  rfl

/-- Theorem (`[CCoSt20x-2, Theorem 4.1]`): if every `(X α, r α)` is a Yang--Baxter solution and
`hs : IsStrongSemilattice Y X r φ`, then `strongSemilatticeSol r φ` is a Yang--Baxter solution on
`Σ α : Y, X α`. -/
theorem isYBESolution_strongSemilatticeSol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    (hr : ∀ α : Y, IsYBESolution (r α)) :
    IsYBESolution (strongSemilatticeSol r φ) := by
  rw [isYBESolution_iff_y1_y2_y3]
  have hL : ∀ {α β μ : Y} (hμ : μ ≤ α ⊓ β) (hα : μ ≤ α) (hβ : μ ≤ β) (a : X α) (b : X β),
      φ hμ (ybeLeft (r (α ⊓ β)) (φ inf_le_left a) (φ inf_le_right b)) =
        ybeLeft (r μ) (φ hα a) (φ hβ b) := fun hμ hα hβ a b ↦ by
    rw [hs.ybeLeft_map hμ, hs.comp hμ inf_le_left a, hs.comp hμ inf_le_right b]
  have hR : ∀ {α β μ : Y} (hμ : μ ≤ α ⊓ β) (hα : μ ≤ α) (hβ : μ ≤ β) (b : X β) (a : X α),
      φ hμ (ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)) =
        ybeRight (r μ) (φ hβ b) (φ hα a) := fun hμ hα hβ b a ↦ by
    rw [hs.ybeRight_map hμ, hs.comp hμ inf_le_right b, hs.comp hμ inf_le_left a]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, a⟩ ⟨β, b⟩ ⟨γ, c⟩
    simp only [ybeLeft_strongSemilatticeSol, ybeRight_strongSemilatticeSol]
    have hLHS :
        (⟨α ⊓ (β ⊓ γ), ybeLeft (r (α ⊓ (β ⊓ γ))) (φ inf_le_left a)
            (φ inf_le_right (ybeLeft (r (β ⊓ γ)) (φ inf_le_left b) (φ inf_le_right c)))⟩ :
          Σ i : Y, X i) =
        ⟨α ⊓ (β ⊓ γ), ybeLeft (r (α ⊓ (β ⊓ γ))) (φ inf_le_left a)
          (ybeLeft (r (α ⊓ (β ⊓ γ))) (φ (inf_le_right.trans inf_le_left) b)
            (φ (inf_le_right.trans inf_le_right) c))⟩ := by
      refine congrArg (Sigma.mk _) ?_
      rw [hL inf_le_right (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) b c]
    have hRHS :
        (⟨(α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ),
            ybeLeft (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
              (φ inf_le_left (ybeLeft (r (α ⊓ β)) (φ inf_le_left a) (φ inf_le_right b)))
              (φ inf_le_right (ybeLeft (r ((α ⊓ β) ⊓ γ))
                (φ inf_le_left (ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)))
                (φ inf_le_right c)))⟩ : Σ i : Y, X i) =
        ⟨(α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ),
          ybeLeft (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
            (φ (inf_le_left.trans inf_le_left) a)
            (ybeLeft (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
              (φ (inf_le_left.trans inf_le_right) b)
              (φ (inf_le_right.trans inf_le_right) c))⟩ := by
      refine congrArg (Sigma.mk _) ?_
      have h1 := hL (inf_le_left : (α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ) ≤ α ⊓ β)
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) a b
      have h2 := hL (inf_le_right : (α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ) ≤ (α ⊓ β) ⊓ γ)
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
        (ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)) c
      have h3 := hR (inf_le_right.trans inf_le_left : (α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ) ≤ α ⊓ β)
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) b a
      rw [h1, h2, h3, ← ybe_y1 (hr _)]
    rw [hLHS, hRHS]
    exact sigma_mk_ybe_congr
      (by apply le_antisymm <;> simp only [le_inf_iff, inf_le_left, inf_le_right,
        inf_le_of_left_le, inf_le_of_right_le, and_self])
      (fun μ hα hβ hγ ↦ ybeLeft (r μ) (φ hα a) (ybeLeft (r μ) (φ hβ b) (φ hγ c)))
      _ _ _ _ _ _
  · rintro ⟨α, a⟩ ⟨β, b⟩ ⟨γ, c⟩
    simp only [ybeLeft_strongSemilatticeSol, ybeRight_strongSemilatticeSol]
    have hLHS' :
        (⟨(α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ),
            ybeLeft (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
              (φ inf_le_left (ybeRight (r (α ⊓ (β ⊓ γ)))
                (φ inf_le_right (ybeLeft (r (β ⊓ γ)) (φ inf_le_left b) (φ inf_le_right c)))
                (φ inf_le_left a)))
              (φ inf_le_right (ybeRight (r (β ⊓ γ)) (φ inf_le_right c) (φ inf_le_left b)))⟩ :
          Σ i : Y, X i) =
        ⟨(α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ),
          ybeLeft (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
            (ybeRight (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
              (ybeLeft (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
                (φ (inf_le_right.trans inf_le_left) b)
                (φ (inf_le_right.trans inf_le_right) c))
              (φ (inf_le_left.trans inf_le_left) a))
            (ybeRight (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
              (φ (inf_le_right.trans inf_le_right) c)
              (φ (inf_le_right.trans inf_le_left) b))⟩ := by
      refine congrArg (Sigma.mk _) ?_
      have h1 := hR (inf_le_left : (α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ) ≤ α ⊓ (β ⊓ γ))
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
        (ybeLeft (r (β ⊓ γ)) (φ inf_le_left b) (φ inf_le_right c)) a
      have h2 := hL (inf_le_left.trans inf_le_right : (α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ) ≤ β ⊓ γ)
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) b c
      have h3 := hR (inf_le_right : (α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ) ≤ β ⊓ γ)
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) c b
      rw [h1, h2, h3]
    have hRHS' :
        (⟨(α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ),
            ybeRight (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
              (φ inf_le_right (ybeLeft (r ((α ⊓ β) ⊓ γ))
                (φ inf_le_left (ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)))
                (φ inf_le_right c)))
              (φ inf_le_left (ybeLeft (r (α ⊓ β)) (φ inf_le_left a) (φ inf_le_right b)))⟩ :
          Σ i : Y, X i) =
        ⟨(α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ),
          ybeLeft (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
            (ybeRight (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
              (ybeLeft (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
                (φ (inf_le_left.trans inf_le_right) b)
                (φ (inf_le_right.trans inf_le_right) c))
              (φ (inf_le_left.trans inf_le_left) a))
            (ybeRight (r ((α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ)))
              (φ (inf_le_right.trans inf_le_right) c)
              (φ (inf_le_left.trans inf_le_right) b))⟩ := by
      refine congrArg (Sigma.mk _) ?_
      have h1 := hL (inf_le_right : (α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ) ≤ (α ⊓ β) ⊓ γ)
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
        (ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)) c
      have h2 := hR (inf_le_right.trans inf_le_left : (α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ) ≤ α ⊓ β)
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) b a
      have h3 := hL (inf_le_left : (α ⊓ β) ⊓ ((α ⊓ β) ⊓ γ) ≤ α ⊓ β)
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) a b
      rw [h1, h2, h3, ← ybe_y2 (hr _)]
    rw [hLHS', hRHS']
    exact sigma_mk_ybe_congr
      (by apply le_antisymm <;> simp only [le_inf_iff, inf_le_left, inf_le_right,
        inf_le_of_left_le, inf_le_of_right_le, and_self])
      (fun μ hα hβ hγ ↦
        ybeLeft (r μ) (ybeRight (r μ) (ybeLeft (r μ) (φ hβ b) (φ hγ c)) (φ hα a))
          (ybeRight (r μ) (φ hγ c) (φ hβ b)))
      _ _ _ _ _ _
  · rintro ⟨α, a⟩ ⟨β, b⟩ ⟨γ, c⟩
    simp only [ybeLeft_strongSemilatticeSol, ybeRight_strongSemilatticeSol]
    have hLHS :
        (⟨(α ⊓ β) ⊓ γ,
            ybeRight (r ((α ⊓ β) ⊓ γ)) (φ inf_le_right c)
              (φ inf_le_left (ybeRight (r (α ⊓ β)) (φ inf_le_right b) (φ inf_le_left a)))⟩ :
          Σ i : Y, X i) =
        ⟨(α ⊓ β) ⊓ γ,
          ybeRight (r ((α ⊓ β) ⊓ γ)) (φ inf_le_right c)
            (ybeRight (r ((α ⊓ β) ⊓ γ))
              (φ (inf_le_left.trans inf_le_right) b)
              (φ (inf_le_left.trans inf_le_left) a))⟩ := by
      refine congrArg (Sigma.mk _) ?_
      rw [hR inf_le_left (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) b a]
    have hRHS :
        (⟨(α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ),
            ybeRight (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
              (φ inf_le_right (ybeRight (r (β ⊓ γ)) (φ inf_le_right c) (φ inf_le_left b)))
              (φ inf_le_left (ybeRight (r (α ⊓ (β ⊓ γ)))
                (φ inf_le_right (ybeLeft (r (β ⊓ γ)) (φ inf_le_left b) (φ inf_le_right c)))
                (φ inf_le_left a)))⟩ : Σ i : Y, X i) =
        ⟨(α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ),
          ybeRight (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ))) (φ (inf_le_right.trans inf_le_right) c)
            (ybeRight (r ((α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ)))
              (φ (inf_le_right.trans inf_le_left) b)
              (φ (inf_le_left.trans inf_le_left) a))⟩ := by
      refine congrArg (Sigma.mk _) ?_
      have h1 := hR (inf_le_right : (α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ) ≤ β ⊓ γ)
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) c b
      have h2 := hR (inf_le_left : (α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ) ≤ α ⊓ (β ⊓ γ))
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
        (ybeLeft (r (β ⊓ γ)) (φ inf_le_left b) (φ inf_le_right c)) a
      have h3 := hL (inf_le_left.trans inf_le_right : (α ⊓ (β ⊓ γ)) ⊓ (β ⊓ γ) ≤ β ⊓ γ)
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) b c
      rw [h1, h2, h3, ← ybe_y3 (hr _)]
    rw [hLHS, hRHS]
    exact sigma_mk_ybe_congr
      (by apply le_antisymm <;> simp only [le_inf_iff, inf_le_left, inf_le_right,
        inf_le_of_left_le, inf_le_of_right_le, and_self])
      (fun μ hα hβ hγ ↦ ybeRight (r μ) (φ hγ c) (ybeRight (r μ) (φ hβ b) (φ hα a)))
      _ _ _ _ _ _

/-- Computes `reflT` of `strongSemilatticeSol` for `Sigma.map id κ`. -/
lemma reflT_strongSemilatticeSol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    (κ : ∀ α : Y, X α → X α) (α β : Y) (a : X α) (b : X β) :
    reflT (strongSemilatticeSol r φ) (Sigma.map id κ) ⟨α, a⟩ ⟨β, b⟩ =
      ⟨α ⊓ β, reflT (r (α ⊓ β)) (κ (α ⊓ β)) (φ inf_le_left a) (φ inf_le_right b)⟩ := by
  rw [reflT_apply, ybeLeft_strongSemilatticeSol, ybeRight_strongSemilatticeSol]
  change ybeLeft (strongSemilatticeSol r φ) ⟨α ⊓ β, _⟩ ⟨α ⊓ β, κ (α ⊓ β) _⟩ = _
  rw [ybeLeft_strongSemilatticeSol_diag hs]
  rfl

/-- Computes `reflQ` of `strongSemilatticeSol` for `Sigma.map id κ`. -/
lemma reflQ_strongSemilatticeSol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    (κ : ∀ α : Y, X α → X α) (α β : Y) (a : X α) (b : X β) :
    reflQ (strongSemilatticeSol r φ) (Sigma.map id κ) ⟨α, a⟩ ⟨β, b⟩ =
      ⟨α ⊓ β, reflQ (r (α ⊓ β)) (κ (α ⊓ β)) (φ inf_le_left a) (φ inf_le_right b)⟩ := by
  rw [reflQ_apply, ybeLeft_strongSemilatticeSol, ybeRight_strongSemilatticeSol]
  change ybeRight (strongSemilatticeSol r φ) ⟨α ⊓ β, κ (α ⊓ β) _⟩ ⟨α ⊓ β, _⟩ = _
  rw [ybeRight_strongSemilatticeSol_diag hs]
  rfl

/-- Repaired Theorem of Section 5.2: if every `κ α` is a reflection for `(X α, r α)` and
compatibility `(S)` holds for all `α ≤ β`, then `Sigma.map id κ` is a reflection for
`strongSemilatticeSol r φ`. -/
theorem isReflection_strongSemilatticeSol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β} (hs : IsStrongSemilattice Y X r φ)
    {κ : ∀ α : Y, X α → X α} (hκ : ∀ α : Y, IsReflection (r α) (κ α))
    (hS : ∀ {α β : Y} (h : α ≤ β) (x : X β), φ h (κ β x) = κ α (φ h x)) :
    IsReflection (strongSemilatticeSol r φ) (Sigma.map id κ) := by
  rw [isReflection_iff_reflT_reflQ]
  refine ⟨fun ⟨α, a⟩ ⟨β, b⟩ ↦ ?_, fun ⟨α, a⟩ ⟨β, b⟩ ↦ ?_⟩
  · have hκT := ((isReflection_iff_reflT_reflQ (r (α ⊓ β)) (κ (α ⊓ β))).mp (hκ (α ⊓ β))).1
    change reflT (strongSemilatticeSol r φ) (Sigma.map id κ) ⟨α, a⟩ ⟨β, κ β b⟩ =
      reflT (strongSemilatticeSol r φ) (Sigma.map id κ) ⟨α, a⟩ ⟨β, b⟩
    rw [reflT_strongSemilatticeSol hs, reflT_strongSemilatticeSol hs, hS inf_le_right b, hκT]
  · have hκQ := ((isReflection_iff_reflT_reflQ (r (α ⊓ β)) (κ (α ⊓ β))).mp (hκ (α ⊓ β))).2
    change reflQ (strongSemilatticeSol r φ) (Sigma.map id κ) ⟨α, a⟩ ⟨β, κ β b⟩ =
      Sigma.map id κ (reflQ (strongSemilatticeSol r φ) (Sigma.map id κ) ⟨α, a⟩ ⟨β, b⟩)
    rw [reflQ_strongSemilatticeSol hs, reflQ_strongSemilatticeSol hs, hS inf_le_right b, hκQ]
    rfl

/-- Corollary of Section 5.2, part 1: under compatibility `(S)`, if each `κ α` is
`λ`-centralizing for `(X α, r α)`, then `Sigma.map id κ` is `λ`-centralizing for
`strongSemilatticeSol r φ`. -/
theorem isLambdaCentralizing_strongSemilatticeSol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β}
    {κ : ∀ α : Y, X α → X α} (hlam : ∀ α : Y, IsLambdaCentralizing (r α) (κ α))
    (hS : ∀ {α β : Y} (h : α ≤ β) (x : X β), φ h (κ β x) = κ α (φ h x)) :
    IsLambdaCentralizing (strongSemilatticeSol r φ) (Sigma.map id κ) := by
  rintro ⟨α, a⟩ ⟨β, b⟩
  change ybeLeft (strongSemilatticeSol r φ) ⟨α, a⟩ ⟨β, κ β b⟩ =
    Sigma.map id κ (ybeLeft (strongSemilatticeSol r φ) ⟨α, a⟩ ⟨β, b⟩)
  rw [ybeLeft_strongSemilatticeSol, ybeLeft_strongSemilatticeSol, hS inf_le_right b,
    hlam (α ⊓ β) (φ inf_le_left a) (φ inf_le_right b)]
  rfl

/-- Corollary of Section 5.2, part 2: under compatibility `(S)`, if each `κ α` is `ρ`-invariant
for `(X α, r α)`, then `Sigma.map id κ` is `ρ`-invariant for `strongSemilatticeSol r φ`. -/
theorem isRhoInvariant_strongSemilatticeSol {r : ∀ α : Y, X α × X α → X α × X α}
    {φ : ∀ {α β : Y}, β ≤ α → X α → X β}
    {κ : ∀ α : Y, X α → X α} (hrho : ∀ α : Y, IsRhoInvariant (r α) (κ α))
    (hS : ∀ {α β : Y} (h : α ≤ β) (x : X β), φ h (κ β x) = κ α (φ h x)) :
    IsRhoInvariant (strongSemilatticeSol r φ) (Sigma.map id κ) := by
  rintro ⟨β, b⟩ ⟨α, a⟩
  change ybeRight (strongSemilatticeSol r φ) ⟨β, κ β b⟩ ⟨α, a⟩ =
    ybeRight (strongSemilatticeSol r φ) ⟨β, b⟩ ⟨α, a⟩
  rw [ybeRight_strongSemilatticeSol, ybeRight_strongSemilatticeSol, hS inf_le_right b,
    hrho (α ⊓ β) (φ inf_le_right b) (φ inf_le_left a)]

/-- Joint non-vacuity witness for Section 5.2 on a 2-component semilattice `Bool` with unequal
component types (`Bool` above, `Unit` below), showing that `IsStrongSemilattice`,
`IsYBESolution`, `IsReflection`, `IsLambdaCentralizing`, `IsRhoInvariant`, and `(S)` are
simultaneously satisfied on a non-trivial carrier. -/
theorem strongSemilattice_nonempty_witness :
    let instY : SemilatticeInf Bool := @SemilatticeInf.mk' Bool ⟨(· && ·)⟩
      Bool.and_comm Bool.and_assoc Bool.and_self
    let X : Bool → Type := fun b ↦ if b then Bool else Unit
    let r : ∀ α : Bool, X α × X α → X α × X α := fun _ ↦ Prod.swap
    let φ : ∀ {α β : Bool}, @LE.le Bool instY.toLE β α → X α → X β :=
      fun {α β} h x ↦ match α, β, h, x with
        | false, false, _, x => x
        | false, true, h, _ => False.elim (by
          change (false && true) = true at h
          exact Bool.noConfusion h)
        | true, false, _, _ => ()
        | true, true, _, x => x
    let κ : ∀ α : Bool, X α → X α := fun α ↦ match α with
      | true => not
      | false => id
    @IsStrongSemilattice Bool instY X r φ ∧
      (∀ α : Bool, IsYBESolution (r α)) ∧
      (∀ α : Bool, IsReflection (r α) (κ α)) ∧
      (∀ α : Bool, IsLambdaCentralizing (r α) (κ α)) ∧
      (∀ α : Bool, IsRhoInvariant (r α) (κ α)) ∧
      (∀ {α β : Bool} (h : @LE.le Bool instY.toLE α β) (x : X β),
        φ h (κ β x) = κ α (φ h x)) ∧
      @IsYBESolution (Σ α : Bool, X α) (@strongSemilatticeSol Bool instY X r φ) ∧
      @IsReflection (Σ α : Bool, X α) (@strongSemilatticeSol Bool instY X r φ)
        (Sigma.map id κ) ∧
      @IsLambdaCentralizing (Σ α : Bool, X α)
        (@strongSemilatticeSol Bool instY X r φ) (Sigma.map id κ) ∧
      @IsRhoInvariant (Σ α : Bool, X α) (@strongSemilatticeSol Bool instY X r φ)
        (Sigma.map id κ) := by
  intro instY X r φ κ
  have hft : ¬ @LE.le Bool instY.toLE true false := by
    change ¬ ((false && true) = true)
    decide
  have hs : @IsStrongSemilattice Bool instY X r φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro α x
      cases α <;> rfl
    · intro α β γ h1 h2 x
      cases α <;> cases β <;> cases γ <;>
        first
        | rfl
        | exact False.elim (hft h1)
    · intro α β h ⟨x, y⟩
      cases α <;> cases β <;> rfl
  have hr : ∀ α : Bool, IsYBESolution (r α) := fun _ ↦ isYBESolution_swap
  have hκ : ∀ α : Bool, IsReflection (r α) (κ α) := fun α ↦ by
    rw [isReflection_iff_forall]
    intro _ _
    rfl
  have hlam : ∀ α : Bool, IsLambdaCentralizing (r α) (κ α) := fun α _ _ ↦ rfl
  have hrho : ∀ α : Bool, IsRhoInvariant (r α) (κ α) := fun α _ _ ↦ rfl
  have hS : ∀ {α β : Bool} (h : @LE.le Bool instY.toLE α β) (x : X β),
      φ h (κ β x) = κ α (φ h x) := by
    intro α β h x
    cases α <;> cases β <;>
      first
      | rfl
      | exact False.elim (hft h)
  exact ⟨hs, hr, hκ, hlam, hrho, hS,
    @isYBESolution_strongSemilatticeSol Bool instY X r φ hs hr,
    @isReflection_strongSemilatticeSol Bool instY X r φ hs κ hκ hS,
    @isLambdaCentralizing_strongSemilatticeSol Bool instY X r φ κ hlam hS,
    @isRhoInvariant_strongSemilatticeSol Bool instY X r φ κ hrho hS⟩

end SemilatticeTheorems

end StrongSemilattices

end Papers.arxiv_2405_19105

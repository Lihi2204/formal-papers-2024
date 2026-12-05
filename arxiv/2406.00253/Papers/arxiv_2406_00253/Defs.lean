module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Existence
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.ProjectiveCover.Simple

/-!
# Core Definitions: Syzygies, Finitistic Dimensions, and Derived Delooping Level

This module establishes the foundational definitions and basic API for right modules over an Artin
algebra `A` (represented as modules over `Aᵐᵒᵖ`) used throughout the formalization of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`).

## Main declarations

* `IsDirectSummand`, `IsStableDirectSummand`: split-monomorphism direct summand relations `M ⊕| N`
  in the module category and in the projectively stable module category `mod̲ A` (up to a
  finitely generated projective summand).
* `projCoverMod`, `projCoverMap`, `syzygy1`, `syzygy`: canonical projective covers and iterated
  syzygies `Ωⁿ M` over a semiprimary ring `S` via `TauCeti.exists_isProjectiveCover`, with
  Schanuel uniqueness, direct-summand preservation, and finite-generation preservation.
* `findimRight`, `FindimRight`, `findimLeft`, `FindimLeft`, `gldimRight`, `gldimLeft`: little and
  big finitistic dimensions and global dimensions of an Artin algebra `A` (with right `A`-modules
  modeled over `Aᵐᵒᵖ`), valued in `WithBot ℕ∞`.
* `kdellMod`, `dellMod`, `IsInfinitelyDeloopable`, `ExactResolutionChain`, `ddellMod`,
  `kdellAlg`, `dellAlg`, `ddellAlg`: the `k`-delooping level, delooping level, infinite
  deloopability, and derived delooping level of modules and algebras (Definition 2.1).

## Source correspondence

* `Submission_v3.tex` (`arXiv:2406.00253v2`):
  * Section 2 (preliminary homological dimensions `findim`, `Findim`, `pd`, `id`, `gldim`):
    `findimRight`, `FindimRight`, `findimLeft`, `FindimLeft`, `gldimRight`, `gldimLeft`.
  * Definition `\label{def: dell, kdell, ddell}` (1)–(3) and algebra invariants:
    `dellMod`, `kdellMod`, `IsInfinitelyDeloopable`, `ExactResolutionChain`, `ddellMod`,
    `dellAlg`, `kdellAlg`, `ddellAlg`.
-/

open CategoryTheory MulOpposite TauCeti

universe u v w t

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

/-! ### 1. Finite-Module Canonical Model in Ring Universe -/

section FiniteModel

/-- Every finitely generated `S`-module `M : Type v` is `S`-linearly equivalent to a quotient of
a finite free module in the ring universe `Type u`. -/
theorem exists_finite_model_linearEquiv (S : Type u) [Ring S]
    (M : Type v) [AddCommGroup M] [Module S M] [Module.Finite S M] :
    ∃ (M₀ : Type u) (_ : AddCommGroup M₀) (_ : Module S M₀) (_ : Module.Finite S M₀),
      Nonempty (M ≃ₗ[S] M₀) := by
  obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' S M
  refine ⟨(Fin d → S) ⧸ LinearMap.ker f, inferInstance, inferInstance, inferInstance,
    ⟨(f.quotKerEquivOfSurjective hf).symm⟩⟩

end FiniteModel

section SimpleHelpers

/-- Every simple module is finitely generated (cyclic). -/
theorem moduleFinite_of_isSimpleModule (S : Type u) [Ring S] (M : Type v)
    [AddCommGroup M] [Module S M] [hM : IsSimpleModule S M] :
    Module.Finite S M := by
  have _ : Nontrivial M := hM.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hne : Submodule.span S ({x} : Set M) ≠ ⊥ := by
    intro hbot
    have hx_mem : x ∈ (⊥ : Submodule S M) := hbot ▸ Submodule.subset_span (Set.mem_singleton x)
    exact hx ((Submodule.mem_bot S).mp hx_mem)
  have htop : Submodule.span S ({x} : Set M) = ⊤ :=
    (hM.eq_bot_or_eq_top _).resolve_left hne
  exact ⟨{x}, by simpa using htop⟩

/-- The quotient of a ring by a maximal left ideal is a simple left module. -/
lemma isSimpleModule_quotient_of_isMaximal (S : Type u) [Ring S] (M₀ : Ideal S)
    (hM₀ : M₀.IsMaximal) : IsSimpleModule S (S ⧸ M₀) where
  exists_pair_ne := ⟨⊥, ⊤, fun hbot ↦ hM₀.ne_top (Ideal.eq_top_of_isUnit_mem M₀ (by
    have h1 : (Submodule.Quotient.mk (1 : S) : S ⧸ M₀) ∈ (⊥ : Submodule S (S ⧸ M₀)) :=
      hbot ▸ trivial
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h1
    exact h1) isUnit_one)⟩
  eq_bot_or_eq_top N := by
    let I : Ideal S := Submodule.comap (Submodule.mkQ M₀) N
    have hM₀_le : M₀ ≤ I := fun x hx ↦ by
      change Submodule.Quotient.mk x ∈ N
      rw [(Submodule.Quotient.mk_eq_zero M₀).mpr hx]
      exact N.zero_mem
    by_cases hI : I = ⊤
    · right
      exact Submodule.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M₀ y
        have hx : x ∈ I := hI ▸ trivial
        exact hx⟩
    · left
      have hI_eq : I = M₀ := (hM₀.eq_of_le hI hM₀_le).symm
      exact Submodule.ext fun y ↦ ⟨fun hy ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M₀ y
        have hx : x ∈ M₀ := hI_eq ▸ hy
        rw [Submodule.mem_bot, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M₀).mpr hx],
        fun hy ↦ ((Submodule.mem_bot S).mp hy) ▸ N.zero_mem⟩

/-- Transport `IsSimpleModule` along an `S`-linear equivalence. -/
theorem isSimpleModule_of_linearEquiv {S : Type u} [Ring S] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [hM : IsSimpleModule S M] (e : M ≃ₗ[S] N) : IsSimpleModule S N := by
  let iso := Submodule.orderIsoMapComap e
  exact
    { exists_pair_ne :=
        let ⟨a, b, hab⟩ := hM.exists_pair_ne
        ⟨iso a, iso b, fun h ↦ hab (iso.injective h)⟩
      eq_bot_or_eq_top := fun K ↦ by
        rcases hM.eq_bot_or_eq_top (iso.symm K) with hbot | htop
        · left
          simpa using congr_arg iso hbot
        · right
          simpa using congr_arg iso htop }

end SimpleHelpers

/-! ### 2. Direct Summand Relations (Module and Stable Module Categories) -/

section DirectSummand

/-- `IsDirectSummand S M N` (`M ⊕| N`) holds when `M` embeds into `N` as a split `S`-linear
direct summand. -/
def IsDirectSummand (S : Type u) [Ring S] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] : Prop :=
  ∃ (s : M →ₗ[S] N) (r : N →ₗ[S] M), r.comp s = LinearMap.id

/-- `IsStableDirectSummand S M N` holds when `M` is a direct summand of `N` in the projectively
stable module category `mod̲ S`, i.e., `M` is a direct summand of `N × P` for some finitely
generated projective `S`-module `P : Type u`. -/
def IsStableDirectSummand (S : Type u) [Ring S] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] : Prop :=
  ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module S P)
    (_ : Module.Finite S P) (_ : Module.Projective S P),
    IsDirectSummand S M (N × P)

theorem isDirectSummand_iff (S : Type u) [Ring S] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] :
    IsDirectSummand S M N ↔ ∃ (s : M →ₗ[S] N) (r : N →ₗ[S] M), r.comp s = LinearMap.id :=
  Iff.rfl

theorem IsDirectSummand.refl (S : Type u) [Ring S] (M : Type v)
    [AddCommGroup M] [Module S M] : IsDirectSummand S M M :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.comp_id _⟩

theorem IsDirectSummand.trans {S : Type u} [Ring S] {M : Type v} {N : Type w} {P : Type t}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P]
    (h1 : IsDirectSummand S M N) (h2 : IsDirectSummand S N P) :
    IsDirectSummand S M P := by
  rcases h1 with ⟨s1, r1, h1⟩
  rcases h2 with ⟨s2, r2, h2⟩
  refine ⟨s2.comp s1, r1.comp r2, ?_⟩
  ext m
  have hh2 : r2 (s2 (s1 m)) = s1 m := LinearMap.congr_fun h2 (s1 m)
  have hh1 : r1 (s1 m) = m := LinearMap.congr_fun h1 m
  change r1 (r2 (s2 (s1 m))) = m
  rw [hh2, hh1]

theorem IsDirectSummand.of_linearEquiv_left {S : Type u} [Ring S]
    {M : Type v} {M' : Type t} {N : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    [AddCommGroup N] [Module S N]
    (e : M ≃ₗ[S] M') (h : IsDirectSummand S M' N) : IsDirectSummand S M N :=
  IsDirectSummand.trans ⟨e.toLinearMap, e.symm.toLinearMap, e.symm_comp⟩ h

theorem IsDirectSummand.of_linearEquiv_right {S : Type u} [Ring S]
    {M : Type v} {N : Type w} {N' : Type t}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N']
    (h : IsDirectSummand S M N) (e : N ≃ₗ[S] N') : IsDirectSummand S M N' :=
  h.trans ⟨e.toLinearMap, e.symm.toLinearMap, e.symm_comp⟩

theorem IsDirectSummand.of_subsingleton (S : Type u) [Ring S]
    (M : Type v) (N : Type w) [AddCommGroup M] [Module S M] [Subsingleton M]
    [AddCommGroup N] [Module S N] : IsDirectSummand S M N :=
  ⟨0, 0, Subsingleton.elim _ _⟩

theorem IsDirectSummand.inl_prod (S : Type u) [Ring S] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] :
    IsDirectSummand S M (M × N) :=
  ⟨LinearMap.inl S M N, LinearMap.fst S M N, rfl⟩

theorem IsDirectSummand.inr_prod (S : Type u) [Ring S] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] :
    IsDirectSummand S N (M × N) :=
  ⟨LinearMap.inr S M N, LinearMap.snd S M N, rfl⟩

theorem IsDirectSummand.prodMap {S : Type u} [Ring S]
    {M : Type v} {M' : Type t} {N : Type w} {N' : Type*}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    (h1 : IsDirectSummand S M M') (h2 : IsDirectSummand S N N') :
    IsDirectSummand S (M × N) (M' × N') := by
  rcases h1 with ⟨s1, r1, hr1⟩
  rcases h2 with ⟨s2, r2, hr2⟩
  refine ⟨s1.prodMap s2, r1.prodMap r2, ?_⟩
  ext x
  · exact LinearMap.congr_fun hr1 x
  · simp
  · simp
  · exact LinearMap.congr_fun hr2 x

theorem IsDirectSummand.isStableDirectSummand {S : Type u} [Ring S]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsDirectSummand S M N) :
    IsStableDirectSummand S M N :=
  ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance,
    h.trans (IsDirectSummand.inl_prod S N PUnit.{u + 1})⟩

theorem IsStableDirectSummand.of_projective (S : Type u) [Ring S]
    (M : Type v) (N : Type w) [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Module.Projective S M]
    [AddCommGroup N] [Module S N] :
    IsStableDirectSummand S M N := by
  rcases exists_finite_model_linearEquiv S M with ⟨P, _, _, _, ⟨e⟩⟩
  have : Module.Projective S P := Module.Projective.of_equiv e
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    (IsDirectSummand.inr_prod S N P).of_linearEquiv_left e⟩

theorem IsStableDirectSummand.of_linearEquiv_left {S : Type u} [Ring S]
    {M : Type v} {M' : Type t} {N : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    [AddCommGroup N] [Module S N]
    (e : M ≃ₗ[S] M') (h : IsStableDirectSummand S M' N) :
    IsStableDirectSummand S M N := by
  rcases h with ⟨P, hGrp, hMod, hFin, hProj, hsum⟩
  exact ⟨P, hGrp, hMod, hFin, hProj, hsum.of_linearEquiv_left e⟩

theorem IsStableDirectSummand.of_linearEquiv_right {S : Type u} [Ring S]
    {M : Type v} {N : Type w} {N' : Type t}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N']
    (h : IsStableDirectSummand S M N) (e : N ≃ₗ[S] N') :
    IsStableDirectSummand S M N' := by
  rcases h with ⟨P, hGrp, hMod, hFin, hProj, hsum⟩
  exact ⟨P, hGrp, hMod, hFin, hProj,
    hsum.of_linearEquiv_right (e.prodCongr (LinearEquiv.refl S P))⟩

theorem IsStableDirectSummand.trans {S : Type u} [Ring S]
    {M : Type v} {N : Type w} {K : Type t}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup K] [Module S K]
    (h1 : IsStableDirectSummand S M N) (h2 : IsStableDirectSummand S N K) :
    IsStableDirectSummand S M K := by
  rcases h1 with ⟨P₁, _, _, _, _, hsum1⟩
  rcases h2 with ⟨P₂, _, _, _, _, hsum2⟩
  refine ⟨P₂ × P₁, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hstep : IsDirectSummand S M ((K × P₂) × P₁) :=
    hsum1.trans (hsum2.prodMap (IsDirectSummand.refl S P₁))
  exact hstep.of_linearEquiv_right (LinearEquiv.prodAssoc S K P₂ P₁)

theorem IsDirectSummand.exists_prod_linearEquiv {S : Type u} [Ring S]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsDirectSummand S M N) :
    ∃ K : Submodule S N, Nonempty (N ≃ₗ[S] M × K) := by
  rcases h with ⟨s, r, hsr⟩
  let φ : N →ₗ[S] M × LinearMap.ker r :=
    r.prod ((LinearMap.id - s.comp r).codRestrict (LinearMap.ker r) fun y ↦ by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub]
      have := LinearMap.congr_fun hsr (r y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self])
  refine ⟨LinearMap.ker r, ⟨LinearEquiv.ofBijective φ ⟨fun y₁ y₂ h_eq ↦ ?_, fun ⟨m, k⟩ ↦ ?_⟩⟩⟩
  · have h1 : r y₁ = r y₂ := congr_arg Prod.fst h_eq
    have h2 : y₁ - s (r y₁) = y₂ - s (r y₂) :=
      congr_arg (fun p : M × LinearMap.ker r ↦ (p.2 : N)) h_eq
    calc y₁ = s (r y₁) + (y₁ - s (r y₁)) := (add_sub_cancel _ _).symm
      _ = s (r y₂) + (y₂ - s (r y₂)) := congr_arg₂ (· + ·) (congr_arg s h1) h2
      _ = y₂ := add_sub_cancel _ _
  · have hrm : r (s m) = m := LinearMap.congr_fun hsr m
    have hrk : r k.1 = 0 := LinearMap.mem_ker.mp k.2
    refine ⟨s m + k.1, Prod.ext ?_ (Subtype.ext ?_)⟩
    · change r (s m + k.1) = m
      rw [map_add, hrm, hrk, add_zero]
    · change (s m + k.1) - s (r (s m + k.1)) = k.1
      rw [map_add, hrm, hrk, add_zero]
      abel

end DirectSummand

/-! ### 3. Projective Covers and Iterated Syzygies -/

section Syzygy

/-- Bundled `S`-module carrier with its algebraic instances so that iterated syzygies retain
definitional instance agreement at successor steps. -/
structure ModulePack (S : Type u) [Ring S] : Type (max (u + 1) (w + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type w
  /-- Additive group structure. -/
  addCommGroup : AddCommGroup carrier
  /-- `S`-module structure. -/
  module : Module S carrier

private theorem isProjectiveCover_prodMap {S P Q M N : Type*} [Ring S]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    {f : P →ₗ[S] M} {g : Q →ₗ[S] N}
    (hf : TauCeti.IsProjectiveCover f) (hg : TauCeti.IsProjectiveCover g) :
    TauCeti.IsProjectiveCover (f.prodMap g) where
  projective :=
    have := hf.projective
    have := hg.projective
    inferInstance
  surjective y := by
    obtain ⟨p, hp⟩ := hf.surjective y.1
    obtain ⟨q, hq⟩ := hg.surjective y.2
    exact ⟨(p, q), Prod.ext hp hq⟩
  isSuperfluous_ker := by
    have hsup : TauCeti.IsSuperfluous
        (Submodule.map (LinearMap.inl S P Q) (LinearMap.ker f) ⊔
          Submodule.map (LinearMap.inr S P Q) (LinearMap.ker g)) :=
      (hf.isSuperfluous_ker.map (LinearMap.inl S P Q)).sup
        (hg.isSuperfluous_ker.map (LinearMap.inr S P Q))
    refine hsup.mono fun ⟨p, q⟩ hker ↦ ?_
    simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hker
    have hp : (p, (0 : Q)) ∈ Submodule.map (LinearMap.inl S P Q) (LinearMap.ker f) :=
      ⟨p, hker.1, rfl⟩
    have hq : ((0 : P), q) ∈ Submodule.map (LinearMap.inr S P Q) (LinearMap.ker g) :=
      ⟨q, hker.2, rfl⟩
    have hsum : (p, (0 : Q)) + ((0 : P), q) = (p, q) := Prod.ext (add_zero p) (zero_add q)
    rw [← hsum]
    exact Submodule.add_mem_sup hp hq

private theorem isProjectiveCover_comp_linearEquiv {S P M N : Type*} [Ring S]
    [AddCommGroup P] [Module S P] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N]
    {f : P →ₗ[S] M} (hf : TauCeti.IsProjectiveCover f) (e : M ≃ₗ[S] N) :
    TauCeti.IsProjectiveCover (e.toLinearMap ∘ₗ f) := by
  have := hf.projective
  have hsurj : Function.Surjective (e.toLinearMap ∘ₗ f) := e.surjective.comp hf.surjective
  refine (TauCeti.isProjectiveCover_iff_forall_surjective hsurj).mpr fun {P'} _ _ h hcomp ↦ ?_
  have hcomp' : Function.Surjective (f ∘ₗ h) := by
    intro m
    obtain ⟨p', hp'⟩ := hcomp (e m)
    exact ⟨p', e.injective (by simpa [LinearMap.comp_apply] using hp')⟩
  exact (TauCeti.isProjectiveCover_iff_forall_surjective hf.surjective).mp hf h hcomp'

end Syzygy
end Papers.arxiv_2406_00253
end
end

public section
noncomputable section
namespace Papers.arxiv_2406_00253
section Syzygy

variable (S : Type u) [Ring S] [IsSemiprimaryRing S]

/-- Chosen projective cover submodule of `M →₀ S` over a semiprimary ring `S`. -/
def projCoverSubmodule (M : Type v) [AddCommGroup M] [Module S M] : Submodule S (M →₀ S) :=
  (TauCeti.exists_isProjectiveCover S M).choose

/-- Canonical projective cover module `P(M)` of `M` over a semiprimary ring `S`. -/
structure projCoverMod (M : Type v) [AddCommGroup M] [Module S M] : Type (max u v) where
  /-- Construct from an element of `projCoverSubmodule S M`. -/
  ofSub ::
  /-- Underlying element of `projCoverSubmodule S M`. -/
  toSub : ↥(projCoverSubmodule S M)

instance instAddCommGroupProjCoverMod (M : Type v) [AddCommGroup M] [Module S M] :
    AddCommGroup (projCoverMod S M) :=
  let instZero : Zero (projCoverMod S M) := ⟨⟨⟨0, (projCoverSubmodule S M).zero_mem⟩⟩⟩
  let instAdd : Add (projCoverMod S M) :=
    ⟨fun x y ↦ ⟨⟨x.toSub.1 + y.toSub.1, (projCoverSubmodule S M).add_mem x.toSub.2 y.toSub.2⟩⟩⟩
  let instNeg : Neg (projCoverMod S M) :=
    ⟨fun x ↦ ⟨⟨-x.toSub.1, (projCoverSubmodule S M).neg_mem x.toSub.2⟩⟩⟩
  { add := instAdd.add
    zero := instZero.zero
    neg := instNeg.neg
    sub x y := ⟨⟨x.toSub.1 - y.toSub.1, (projCoverSubmodule S M).sub_mem x.toSub.2 y.toSub.2⟩⟩
    add_assoc x y z :=
      congr_arg projCoverMod.ofSub (Subtype.ext (add_assoc x.toSub.1 y.toSub.1 z.toSub.1))
    zero_add x := congr_arg projCoverMod.ofSub (Subtype.ext (zero_add x.toSub.1))
    add_zero x := congr_arg projCoverMod.ofSub (Subtype.ext (add_zero x.toSub.1))
    nsmul := @nsmulRec _ instZero instAdd
    nsmul_zero _ := rfl
    nsmul_succ _ _ := rfl
    zsmul := @zsmulRec _ instZero instAdd instNeg (@nsmulRec _ instZero instAdd)
    zsmul_zero' _ := rfl
    zsmul_succ' _ _ := rfl
    zsmul_neg' _ _ := rfl
    sub_eq_add_neg x y :=
      congr_arg projCoverMod.ofSub (Subtype.ext (sub_eq_add_neg x.toSub.1 y.toSub.1))
    neg_add_cancel x := congr_arg projCoverMod.ofSub (Subtype.ext (neg_add_cancel x.toSub.1))
    add_comm x y := congr_arg projCoverMod.ofSub (Subtype.ext (add_comm x.toSub.1 y.toSub.1)) }

instance instModuleProjCoverMod (M : Type v) [AddCommGroup M] [Module S M] :
    Module S (projCoverMod S M) where
  smul r x := ⟨⟨r • x.toSub.1, (projCoverSubmodule S M).smul_mem r x.toSub.2⟩⟩
  one_smul x := congr_arg projCoverMod.ofSub (Subtype.ext (one_smul S x.toSub.1))
  mul_smul r₁ r₂ x := congr_arg projCoverMod.ofSub (Subtype.ext (mul_smul r₁ r₂ x.toSub.1))
  smul_zero r := congr_arg projCoverMod.ofSub (Subtype.ext (smul_zero r))
  smul_add r x y := congr_arg projCoverMod.ofSub (Subtype.ext (smul_add r x.toSub.1 y.toSub.1))
  add_smul r₁ r₂ x := congr_arg projCoverMod.ofSub (Subtype.ext (add_smul r₁ r₂ x.toSub.1))
  zero_smul x := congr_arg projCoverMod.ofSub (Subtype.ext (zero_smul S x.toSub.1))

/-- Canonical projective cover surjection `P(M) ↠ M`. -/
def projCoverMap (M : Type v) [AddCommGroup M] [Module S M] :
    projCoverMod S M →ₗ[S] M where
  toFun x := Finsupp.linearCombination S id x.toSub.1
  map_add' x y := map_add (Finsupp.linearCombination S id) x.toSub.1 y.toSub.1
  map_smul' r x := map_smul (Finsupp.linearCombination S id) r x.toSub.1

theorem isProjectiveCover_projCoverMap (M : Type v) [AddCommGroup M] [Module S M] :
    TauCeti.IsProjectiveCover (projCoverMap S M) := by
  let P := projCoverSubmodule S M
  let f₀ : ↥P →ₗ[S] M := Finsupp.linearCombination S id ∘ₗ P.subtype
  have hf₀ : TauCeti.IsProjectiveCover f₀ := (TauCeti.exists_isProjectiveCover S M).choose_spec
  let e : ↥P ≃ₗ[S] projCoverMod S M :=
    { toFun := projCoverMod.ofSub
      invFun := projCoverMod.toSub
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine
    { projective :=
        have := hf₀.projective
        Module.Projective.of_equiv e
      surjective := fun m ↦ by
        obtain ⟨x, hx⟩ := hf₀.surjective m
        exact ⟨e x, hx⟩
      isSuperfluous_ker := (TauCeti.isSuperfluous_iff).mpr fun K hK ↦ ?_ }
  have hsup : LinearMap.ker f₀ ⊔ K.map e.symm.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ LinearMap.ker (projCoverMap S M) ⊔ K := hK ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨k₁, hk₁, k₂, hk₂, hk_eq⟩
    refine Submodule.mem_sup.mpr ⟨e.symm k₁, hk₁, e.symm k₂, ⟨k₂, hk₂, rfl⟩, ?_⟩
    rw [← map_add, hk_eq, e.symm_apply_apply]
  have hmap_top : K.map e.symm.toLinearMap = ⊤ :=
    hf₀.isSuperfluous_ker.eq_top_of_sup_eq_top hsup
  rw [eq_top_iff]
  intro y _
  have hy : e.symm y ∈ K.map e.symm.toLinearMap := hmap_top ▸ Submodule.mem_top
  rcases hy with ⟨z, hz, hzy⟩
  exact e.symm.injective hzy ▸ hz

instance instModuleProjectiveProjCoverMod (M : Type v) [AddCommGroup M] [Module S M] :
    Module.Projective S (projCoverMod S M) :=
  (isProjectiveCover_projCoverMap S M).projective

instance instModuleFiniteProjCoverMod (M : Type v) [AddCommGroup M] [Module S M]
    [Module.Finite S M] : Module.Finite S (projCoverMod S M) :=
  (isProjectiveCover_projCoverMap S M).finite

end Syzygy
end Papers.arxiv_2406_00253
end
end

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_00253
section Syzygy

variable (S : Type u) [Ring S] [IsSemiprimaryRing S]

/-- The first syzygy `Ω¹ M = ker(P(M) ↠ M)`. -/
def syzygy1 (M : Type v) [AddCommGroup M] [Module S M] : Type (max u v) :=
  ↥(LinearMap.ker (projCoverMap S M))

instance instAddCommGroupSyzygy1 (M : Type v) [AddCommGroup M] [Module S M] :
    AddCommGroup (syzygy1 S M) :=
  inferInstanceAs <| AddCommGroup ↥(LinearMap.ker (projCoverMap S M))

instance instModuleSyzygy1 (M : Type v) [AddCommGroup M] [Module S M] :
    Module S (syzygy1 S M) :=
  inferInstanceAs <| Module S ↥(LinearMap.ker (projCoverMap S M))

/-- Inclusion of `Ω¹ M` into `P(M)`. -/
def syzygy1Subtype (M : Type v) [AddCommGroup M] [Module S M] :
    syzygy1 S M →ₗ[S] projCoverMod S M :=
  (LinearMap.ker (projCoverMap S M)).subtype

theorem syzygy1_exact (M : Type v) [AddCommGroup M] [Module S M] :
    Function.Exact (syzygy1Subtype S M) (projCoverMap S M) :=
  LinearMap.exact_subtype_ker_map _

/-- One-step syzygy on `ModulePack`. -/
def syzygy1Pack (P : ModulePack.{u, w} S) : ModulePack.{u, max u w} S :=
  let _ := P.addCommGroup
  let _ := P.module
  ⟨syzygy1 S P.carrier, inferInstance, inferInstance⟩

/-- Iterated syzygy bundle `Ωⁿ` on `ModulePack`. -/
def syzygyPack : ℕ → ModulePack.{u, max u v} S → ModulePack.{u, max u v} S
  | 0, P => P
  | n + 1, P => syzygy1Pack S (syzygyPack n P)

/-- The `n`-th syzygy `Ωⁿ M` of an `S`-module `M`, defined by `Ω⁰ M = ULift M` and
`Ωⁿ⁺¹ M = Ω¹(Ωⁿ M)`. -/
def syzygy (n : ℕ) (M : Type v) [AddCommGroup M] [Module S M] : Type (max u v) :=
  (syzygyPack S n ⟨ULift.{u} M, inferInstance, inferInstance⟩).carrier

instance instAddCommGroupSyzygy (n : ℕ) (M : Type v) [AddCommGroup M] [Module S M] :
    AddCommGroup (syzygy S n M) :=
  (syzygyPack S n ⟨ULift.{u} M, inferInstance, inferInstance⟩).addCommGroup

instance instModuleSyzygy (n : ℕ) (M : Type v) [AddCommGroup M] [Module S M] :
    Module S (syzygy S n M) :=
  (syzygyPack S n ⟨ULift.{u} M, inferInstance, inferInstance⟩).module

/-- `Ω⁰ M ≃ₗ[S] M`. -/
def syzygyZeroEquiv (M : Type v) [AddCommGroup M] [Module S M] :
    syzygy S 0 M ≃ₗ[S] M :=
  ULift.moduleEquiv

/-- `Ωⁿ⁺¹ M ≃ₗ[S] Ω¹(Ωⁿ M)`. -/
def syzygySuccEquiv (n : ℕ) (M : Type v) [AddCommGroup M] [Module S M] :
    syzygy S (n + 1) M ≃ₗ[S] syzygy1 S (syzygy S n M) :=
  LinearEquiv.refl S _

/-- Transport equivalence along an index equality `n = m`. -/
def syzygyEquivOfEq {n m : ℕ} (h : n = m) (M : Type v) [AddCommGroup M] [Module S M] :
    syzygy S n M ≃ₗ[S] syzygy S m M := by
  subst h
  exact LinearEquiv.refl S _

attribute [irreducible] syzygy

theorem syzygy1_nonempty_linearEquiv_of_isProjectiveCover
    {M : Type v} {P : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup P] [Module S P] {f : P →ₗ[S] M} (hf : TauCeti.IsProjectiveCover f) :
    Nonempty (syzygy1 S M ≃ₗ[S] LinearMap.ker f) :=
  (isProjectiveCover_projCoverMap S M).nonempty_linearEquiv_ker hf

theorem syzygy1_nonempty_linearEquiv_of_linearEquiv
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (e : M ≃ₗ[S] N) :
    Nonempty (syzygy1 S M ≃ₗ[S] syzygy1 S N) := by
  have hcov : TauCeti.IsProjectiveCover (e.toLinearMap ∘ₗ projCoverMap S M) :=
    isProjectiveCover_comp_linearEquiv (isProjectiveCover_projCoverMap S M) e
  obtain ⟨φ⟩ := hcov.nonempty_linearEquiv_ker (isProjectiveCover_projCoverMap S N)
  have hker : LinearMap.ker (e.toLinearMap ∘ₗ projCoverMap S M) =
      LinearMap.ker (projCoverMap S M) := by
    ext x
    simp
  exact ⟨(LinearEquiv.ofEq _ _ hker).symm.trans φ⟩

theorem syzygy_nonempty_linearEquiv_of_linearEquiv :
    ∀ (n : ℕ) {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
      [AddCommGroup N] [Module S N],
      (M ≃ₗ[S] N) → Nonempty (syzygy S n M ≃ₗ[S] syzygy S n N)
  | 0, _, _, _, _, _, _, e => ⟨(syzygyZeroEquiv S _).trans (e.trans (syzygyZeroEquiv S _).symm)⟩
  | n + 1, _, _, _, _, _, _, e => by
    obtain ⟨φ⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv n e
    obtain ⟨ψ⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S φ
    exact ⟨(syzygySuccEquiv S n _).trans (ψ.trans (syzygySuccEquiv S n _).symm)⟩

theorem syzygy_add_nonempty_linearEquiv :
    ∀ (m n : ℕ) (M : Type v) [AddCommGroup M] [Module S M],
      Nonempty (syzygy S (m + n) M ≃ₗ[S] syzygy S m (syzygy S n M))
  | 0, n, M, _, _ => ⟨
      (syzygyEquivOfEq S (Nat.zero_add n) M).trans (syzygyZeroEquiv S (syzygy S n M)).symm⟩
  | m + 1, n, M, _, _ => by
    obtain ⟨ih⟩ := syzygy_add_nonempty_linearEquiv m n M
    obtain ⟨hstep⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S ih
    exact ⟨(syzygyEquivOfEq S (Nat.succ_add m n) M).trans
      ((syzygySuccEquiv S (m + n) M).trans
        (hstep.trans (syzygySuccEquiv S m (syzygy S n M)).symm))⟩

theorem syzygy1_subsingleton_of_projective
    {M : Type v} [AddCommGroup M] [Module S M] [Module.Projective S M] :
    Subsingleton (syzygy1 S M) := by
  obtain ⟨e⟩ := syzygy1_nonempty_linearEquiv_of_isProjectiveCover S
    (TauCeti.isProjectiveCover_id (R := S) (M := M))
  have : Subsingleton (LinearMap.ker (LinearMap.id : M →ₗ[S] M)) := by
    rw [LinearMap.ker_id]
    infer_instance
  exact e.toEquiv.subsingleton

theorem syzygy_subsingleton_of_projective (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module S M] [Module.Projective S M] :
    Subsingleton (syzygy S (n + 1) M) := by
  induction n with
  | zero =>
    have : Module.Projective S (syzygy S 0 M) :=
      Module.Projective.of_equiv (syzygyZeroEquiv S M).symm
    exact (syzygySuccEquiv S 0 M).toEquiv.subsingleton_congr.mpr
      (syzygy1_subsingleton_of_projective S)
  | succ n ih =>
    have : Subsingleton (syzygy S (n + 1) M) := ih
    have : Module.Projective S (syzygy S (n + 1) M) :=
      Module.Projective.of_equiv
        (LinearEquiv.ofSubsingleton (PUnit.{max u v + 1}) (syzygy S (n + 1) M))
    exact (syzygySuccEquiv S (n + 1) M).toEquiv.subsingleton_congr.mpr
      (syzygy1_subsingleton_of_projective S)

theorem syzygy_isDirectSummand_of_subsingleton (n : ℕ)
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M] [Subsingleton M]
    [AddCommGroup N] [Module S N] :
    IsDirectSummand S (syzygy S (n + 1) M) N := by
  have : Module.Projective S M :=
    Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (PUnit.{v + 1}) M)
  have : Subsingleton (syzygy S (n + 1) M) := syzygy_subsingleton_of_projective S n
  exact IsDirectSummand.of_subsingleton S _ _

theorem syzygy1_prod_nonempty_linearEquiv
    (M : Type v) (N : Type w) [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] :
    Nonempty (syzygy1 S (M × N) ≃ₗ[S] syzygy1 S M × syzygy1 S N) := by
  have hcov : TauCeti.IsProjectiveCover
      ((projCoverMap S M).prodMap (projCoverMap S N)) :=
    isProjectiveCover_prodMap (isProjectiveCover_projCoverMap S M)
      (isProjectiveCover_projCoverMap S N)
  obtain ⟨e⟩ := syzygy1_nonempty_linearEquiv_of_isProjectiveCover S hcov
  let ψ : LinearMap.ker ((projCoverMap S M).prodMap (projCoverMap S N)) →ₗ[S]
      syzygy1 S M × syzygy1 S N :=
    (((LinearMap.fst S (projCoverMod S M) (projCoverMod S N)).comp
        (LinearMap.ker ((projCoverMap S M).prodMap (projCoverMap S N))).subtype).codRestrict
      (LinearMap.ker (projCoverMap S M)) fun x ↦ by
        have hx := LinearMap.mem_ker.mp x.2
        simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero] at hx
        exact hx.1).prod
    (((LinearMap.snd S (projCoverMod S M) (projCoverMod S N)).comp
        (LinearMap.ker ((projCoverMap S M).prodMap (projCoverMap S N))).subtype).codRestrict
      (LinearMap.ker (projCoverMap S N)) fun x ↦ by
        have hx := LinearMap.mem_ker.mp x.2
        simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero] at hx
        exact hx.2)
  refine ⟨e.trans (LinearEquiv.ofBijective ψ ⟨fun x y hxy ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩)⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congr_arg (fun p : syzygy1 S M × syzygy1 S N ↦ p.1.1) hxy
    · exact congr_arg (fun p : syzygy1 S M × syzygy1 S N ↦ p.2.1) hxy
  · refine ⟨⟨(a.1, b.1), ?_⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
    have ha : projCoverMap S M a.1 = 0 := LinearMap.mem_ker.mp a.2
    have hb : projCoverMap S N b.1 = 0 := LinearMap.mem_ker.mp b.2
    rw [LinearMap.mem_ker, LinearMap.prodMap_apply, ha, hb, Prod.mk_eq_zero]
    exact ⟨rfl, rfl⟩

theorem syzygy_prod_nonempty_linearEquiv :
    ∀ (n : ℕ) (M : Type v) (N : Type w) [AddCommGroup M] [Module S M]
      [AddCommGroup N] [Module S N],
      Nonempty (syzygy S n (M × N) ≃ₗ[S] syzygy S n M × syzygy S n N)
  | 0, M, N, _, _, _, _ => ⟨
      (syzygyZeroEquiv S (M × N)).trans
        ((syzygyZeroEquiv S M).symm.prodCongr (syzygyZeroEquiv S N).symm)⟩
  | n + 1, M, N, _, _, _, _ => by
    obtain ⟨ih⟩ := syzygy_prod_nonempty_linearEquiv n M N
    obtain ⟨h1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S ih
    obtain ⟨h2⟩ := syzygy1_prod_nonempty_linearEquiv S (syzygy S n M) (syzygy S n N)
    exact ⟨(syzygySuccEquiv S n (M × N)).trans
      (h1.trans (h2.trans ((syzygySuccEquiv S n M).symm.prodCongr (syzygySuccEquiv S n N).symm)))⟩

theorem syzygy_isDirectSummand_of_isDirectSummand (n : ℕ)
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsDirectSummand S M N) :
    IsDirectSummand S (syzygy S n M) (syzygy S n N) := by
  rcases h.exists_prod_linearEquiv with ⟨K, ⟨e⟩⟩
  obtain ⟨e1⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv S n e
  obtain ⟨e2⟩ := syzygy_prod_nonempty_linearEquiv S n M K
  exact (IsDirectSummand.inl_prod S (syzygy S n M) (syzygy S n K)).of_linearEquiv_right
    (e2.symm.trans e1.symm)

theorem syzygy_isStableDirectSummand_of_isStableDirectSummand (n : ℕ)
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsStableDirectSummand S M N) :
    IsStableDirectSummand S (syzygy S n M) (syzygy S n N) := by
  cases n with
  | zero =>
    exact (h.of_linearEquiv_left (syzygyZeroEquiv S M)).of_linearEquiv_right
      (syzygyZeroEquiv S N).symm
  | succ n =>
    rcases h with ⟨P, _, _, _, hProj, hsum⟩
    have h1 := syzygy_isDirectSummand_of_isDirectSummand S (n + 1) hsum
    obtain ⟨e⟩ := syzygy_prod_nonempty_linearEquiv S (n + 1) N P
    have hsub : Subsingleton (syzygy S (n + 1) P) := syzygy_subsingleton_of_projective S n
    have h2 : IsDirectSummand S (syzygy S (n + 1) N × syzygy S (n + 1) P)
        (syzygy S (n + 1) N) :=
      ⟨LinearMap.fst S _ _, LinearMap.inl S _ _, by
        ext p <;> simp [hsub.elim _ (0 : syzygy S (n + 1) P)]⟩
    exact ((h1.of_linearEquiv_right e).trans h2).isStableDirectSummand

theorem moduleFinite_syzygy [IsNoetherianRing S] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module S M] [Module.Finite S M],
      Module.Finite S (syzygy S n M)
  | 0, M, _, _, hM => Module.Finite.equiv (syzygyZeroEquiv S M).symm
  | n + 1, M, _, _, hM => by
    have : Module.Finite S (syzygy S n M) := moduleFinite_syzygy n M
    have : Module.Finite S (projCoverMod S (syzygy S n M)) :=
      instModuleFiniteProjCoverMod S (syzygy S n M)
    have hfin1 : Module.Finite S (syzygy1 S (syzygy S n M)) :=
      Module.Finite.of_injective (syzygy1Subtype S (syzygy S n M)) Subtype.val_injective
    exact Module.Finite.equiv (syzygySuccEquiv S n M).symm

/-- Schanuel's comparison for a projective surjection `π : P ↠ M`: `Ω¹ M` is a direct summand of
`ker π`. -/
theorem syzygy1_isDirectSummand_ker_of_projective_surjective
    {M : Type v} {P : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup P] [Module S P] [Module.Projective S P]
    {π : P →ₗ[S] M} (hπ : Function.Surjective π) :
    IsDirectSummand S (syzygy1 S M) (LinearMap.ker π) := by
  have hcov := isProjectiveCover_projCoverMap S M
  obtain ⟨h, hcomp, hsurj⟩ := hcov.exists_surjective hπ
  have heq : LinearMap.ker π ≃ₗ[S]
      LinearMap.ker ((projCoverMap S M) ∘ₗ h) :=
    LinearEquiv.ofEq _ _ (by rw [hcomp])
  have : Module.Projective S (projCoverMod S M) := hcov.projective
  obtain ⟨s_h, hs_h⟩ := Module.projective_lifting_property h LinearMap.id hsurj
  have hsub : IsDirectSummand S (syzygy1 S M)
      (LinearMap.ker ((projCoverMap S M) ∘ₗ h)) := by
    refine ⟨?_, ?_, ?_⟩
    · refine (s_h.comp (syzygy1Subtype S M)).codRestrict _ fun x ↦ ?_
      have hx : (projCoverMap S M) x.1 = 0 := LinearMap.mem_ker.mp x.2
      have hhs : h (s_h x.1) = x.1 := LinearMap.congr_fun hs_h x.1
      change (projCoverMap S M) (h (s_h x.1)) = 0
      rw [hhs, hx]
    · refine (h.comp (LinearMap.ker _).subtype).codRestrict _ fun y ↦ ?_
      exact LinearMap.mem_ker.mp y.2
    · ext x
      apply Subtype.ext
      exact LinearMap.congr_fun hs_h x.1
  exact hsub.of_linearEquiv_right heq.symm

end Syzygy

/-! ### 4. Finitistic and Global Dimensions of Artin Algebras -/

section Dimensions

/-- Little right finitistic dimension `findim A`: supremum of projective dimensions of finitely
generated right `A`-modules in `ModuleCat.{v} Aᵐᵒᵖ` of finite projective dimension. -/
noncomputable def findimRight (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{v} Aᵐᵒᵖ) (_ : Module.Finite Aᵐᵒᵖ M)
    (_ : CategoryTheory.projectiveDimension M ≠ ⊤), CategoryTheory.projectiveDimension M

/-- Definitional unfolding of `findimRight`. -/
lemma findimRight_def (A : Type u) [Ring A] :
    findimRight.{u, v} A =
      ⨆ (M : ModuleCat.{v} Aᵐᵒᵖ) (_ : Module.Finite Aᵐᵒᵖ M)
        (_ : CategoryTheory.projectiveDimension M ≠ ⊤), CategoryTheory.projectiveDimension M :=
  rfl

/-- Big right finitistic dimension `Findim A`: supremum of projective dimensions of all right
`A`-modules in `ModuleCat.{v} Aᵐᵒᵖ` of finite projective dimension. -/
noncomputable def FindimRight (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{v} Aᵐᵒᵖ) (_ : CategoryTheory.projectiveDimension M ≠ ⊤),
    CategoryTheory.projectiveDimension M

/-- Definitional unfolding of `FindimRight`. -/
lemma FindimRight_def (A : Type u) [Ring A] :
    FindimRight.{u, v} A =
      ⨆ (M : ModuleCat.{v} Aᵐᵒᵖ) (_ : CategoryTheory.projectiveDimension M ≠ ⊤),
        CategoryTheory.projectiveDimension M :=
  rfl

/-- Little left finitistic dimension `findim Aᵒᵖ`. -/
noncomputable def findimLeft (A : Type u) [Ring A] : WithBot ℕ∞ :=
  findimRight.{u, v} Aᵐᵒᵖ

/-- Definitional unfolding of `findimLeft`. -/
lemma findimLeft_def (A : Type u) [Ring A] :
    findimLeft.{u, v} A = findimRight.{u, v} Aᵐᵒᵖ :=
  rfl

/-- Big left finitistic dimension `Findim Aᵒᵖ`. -/
noncomputable def FindimLeft (A : Type u) [Ring A] : WithBot ℕ∞ :=
  FindimRight.{u, v} Aᵐᵒᵖ

/-- Definitional unfolding of `FindimLeft`. -/
lemma FindimLeft_def (A : Type u) [Ring A] :
    FindimLeft.{u, v} A = FindimRight.{u, v} Aᵐᵒᵖ :=
  rfl

/-- Right global dimension `gldim A` (for right `A`-modules). -/
noncomputable def gldimRight (A : Type u) [Ring A] : WithBot ℕ∞ :=
  TauCeti.globalDimension.{v} Aᵐᵒᵖ

/-- Definitional unfolding of `gldimRight`. -/
lemma gldimRight_def (A : Type u) [Ring A] :
    gldimRight.{u, v} A = TauCeti.globalDimension.{v} Aᵐᵒᵖ :=
  rfl

/-- Left global dimension `gldim Aᵒᵖ` (for left `A`-modules). -/
noncomputable def gldimLeft (A : Type u) [Ring A] : WithBot ℕ∞ :=
  TauCeti.globalDimension.{v} A

/-- Definitional unfolding of `gldimLeft`. -/
lemma gldimLeft_def (A : Type u) [Ring A] :
    gldimLeft.{u, v} A = TauCeti.globalDimension.{v} A :=
  rfl

theorem findimRight_le_FindimRight (A : Type u) [Ring A] :
    findimRight.{u, v} A ≤ FindimRight.{u, v} A :=
  iSup₂_le fun M _ ↦ iSup_le fun hfin ↦ le_iSup₂ (f := fun (N : ModuleCat.{v} Aᵐᵒᵖ)
    (_ : CategoryTheory.projectiveDimension N ≠ ⊤) ↦ CategoryTheory.projectiveDimension N) M hfin

theorem FindimRight_le_gldimRight (A : Type u) [Ring A] :
    FindimRight.{u, v} A ≤ gldimRight.{u, v} A :=
  iSup₂_le fun M _ ↦ ModuleCat.projectiveDimension_le_globalDimension M

theorem FindimRight_eq_gldimRight_of_ne_top (A : Type u) [Ring A]
    (h : gldimRight.{u, v} A ≠ ⊤) :
    FindimRight.{u, v} A = gldimRight.{u, v} A := by
  refine le_antisymm (FindimRight_le_gldimRight A) ?_
  rw [gldimRight, TauCeti.globalDimension_le_iff]
  intro M
  have hM : CategoryTheory.projectiveDimension M ≠ ⊤ := fun htop ↦
    h (top_unique (htop ▸ ModuleCat.projectiveDimension_le_globalDimension M))
  exact le_iSup₂ (f := fun (N : ModuleCat.{v} Aᵐᵒᵖ)
    (_ : CategoryTheory.projectiveDimension N ≠ ⊤) ↦ CategoryTheory.projectiveDimension N) M hM

end Dimensions

/-! ### 5. Delooping Level, `k`-Delooping Level, and Derived Delooping Level -/

section Delooping

/-- Bundled finitely generated right `A`-module in the ring universe `Type u`. -/
structure FiniteRightModule (A : Type u) [Ring A] : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Additive group structure. -/
  addCommGroup : AddCommGroup carrier
  /-- Right `A`-module structure. -/
  module : Module Aᵐᵒᵖ carrier
  /-- Finite generation over `Aᵐᵒᵖ`. -/
  finite : Module.Finite Aᵐᵒᵖ carrier

/-- An exact sequence `0 → C_n → C_{n-1} → ⋯ → C_0 → M → 0` of finitely generated right
`A`-modules in the ring universe `Type u`. -/
inductive ExactResolutionChain (A : Type u) [Ring A] :
    ∀ (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M], ℕ → Type (u + 1)
  | zero {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
      (C₀ : Type u) [AddCommGroup C₀] [Module Aᵐᵒᵖ C₀] [Module.Finite Aᵐᵒᵖ C₀]
      (e : C₀ ≃ₗ[Aᵐᵒᵖ] M) :
      ExactResolutionChain A M 0
  | succ {n : ℕ} {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
      (C₀ : Type u) [AddCommGroup C₀] [Module Aᵐᵒᵖ C₀] [Module.Finite Aᵐᵒᵖ C₀]
      (π : C₀ →ₗ[Aᵐᵒᵖ] M) (hπ : Function.Surjective π)
      (tail : ExactResolutionChain A (LinearMap.ker π) n) :
      ExactResolutionChain A M (n + 1)

/-- Bundled `i`-th term `C_i` (`0 ≤ i ≤ n`) of an `ExactResolutionChain A M n`. -/
def ExactResolutionChain.termPack {A : Type u} [Ring A] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) (i : ℕ) (hi : i ≤ n) : FiniteRightModule A :=
  ExactResolutionChain.rec
    (motive := fun M _ _ n _ => (i : ℕ) → i ≤ n → FiniteRightModule A)
    (fun C₀ _ _ _ _ _ _ => ⟨C₀, ‹_›, ‹_›, ‹_›⟩)
    (fun C₀ _ _ _ _ _ _ ih i hi => match i with
      | 0 => ⟨C₀, ‹_›, ‹_›, ‹_›⟩
      | j + 1 => ih j (Nat.succ_le_succ_iff.mp hi))
    ch i hi

/-- The `i`-th term `C_i` (`0 ≤ i ≤ n`) of an `ExactResolutionChain A M n`. -/
def ExactResolutionChain.term {A : Type u} [Ring A] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) (i : ℕ) (hi : i ≤ n) : Type u :=
  (ch.termPack i hi).carrier

@[simp]
lemma ExactResolutionChain.term_zero_chain {A : Type u} [Ring A] {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (C₀ : Type u) [AddCommGroup C₀] [Module Aᵐᵒᵖ C₀] [Module.Finite Aᵐᵒᵖ C₀]
    (e : C₀ ≃ₗ[Aᵐᵒᵖ] M) (hi : 0 ≤ 0) :
    (ExactResolutionChain.zero C₀ e).term 0 hi = C₀ :=
  rfl

@[simp]
lemma ExactResolutionChain.term_succ_zero {A : Type u} [Ring A] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (C₀ : Type u) [AddCommGroup C₀] [Module Aᵐᵒᵖ C₀] [Module.Finite Aᵐᵒᵖ C₀]
    (π : C₀ →ₗ[Aᵐᵒᵖ] M) (hπ : Function.Surjective π)
    (tail : ExactResolutionChain A (LinearMap.ker π) n) (hi : 0 ≤ n + 1) :
    (ExactResolutionChain.succ C₀ π hπ tail).term 0 hi = C₀ :=
  rfl

instance ExactResolutionChain.instAddCommGroupTerm {A : Type u} [Ring A] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) (i : ℕ) (hi : i ≤ n) :
    AddCommGroup (ch.term i hi) :=
  (ch.termPack i hi).addCommGroup

instance ExactResolutionChain.instModuleTerm {A : Type u} [Ring A] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) (i : ℕ) (hi : i ≤ n) :
    Module Aᵐᵒᵖ (ch.term i hi) :=
  (ch.termPack i hi).module

instance ExactResolutionChain.instModuleFiniteTerm {A : Type u} [Ring A] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) (i : ℕ) (hi : i ≤ n) :
    Module.Finite Aᵐᵒᵖ (ch.term i hi) :=
  (ch.termPack i hi).finite

/-- Transport an `ExactResolutionChain` along an `Sᵐᵒᵖ`-linear equivalence `M₁ ≃ₗ[Sᵐᵒᵖ] M₂`
while preserving every `termPack i hi` definitionally. -/
noncomputable def exactResolutionChainCongr {S : Type u} [Ring S]
    {n : ℕ} {M₁ M₂ : Type u} [AddCommGroup M₁] [Module Sᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module Sᵐᵒᵖ M₂]
    (e : M₁ ≃ₗ[Sᵐᵒᵖ] M₂) (ch : ExactResolutionChain S M₁ n) : ExactResolutionChain S M₂ n := by
  induction ch generalizing M₂ with
  | zero C₀ e₀ => exact .zero C₀ (e₀.trans e)
  | succ C₀ π hπ tail ih =>
    let π' : C₀ →ₗ[Sᵐᵒᵖ] M₂ := e.toLinearMap ∘ₗ π
    have hπ' : Function.Surjective π' := e.surjective.comp hπ
    let eKer : LinearMap.ker π ≃ₗ[Sᵐᵒᵖ] LinearMap.ker π' :=
      { toFun := fun x ↦ ⟨x.1, LinearMap.mem_ker.mpr (by
          change e (π x.1) = 0
          rw [LinearMap.mem_ker.mp x.2, map_zero])⟩
        invFun := fun x ↦ ⟨x.1, LinearMap.mem_ker.mpr (e.injective (by
          have h0 : π' x.1 = 0 := LinearMap.mem_ker.mp x.2
          exact h0.trans (map_zero e).symm))⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact .succ C₀ π' hπ' (ih eKer)

/-- Transporting an `ExactResolutionChain` preserves every `termPack i hi` definitionally. -/
lemma exactResolutionChainCongr_termPack {S : Type u} [Ring S]
    {n : ℕ} {M₁ M₂ : Type u} [AddCommGroup M₁] [Module Sᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module Sᵐᵒᵖ M₂]
    (e : M₁ ≃ₗ[Sᵐᵒᵖ] M₂) (ch : ExactResolutionChain S M₁ n) (i : ℕ) (hi : i ≤ n) :
    (exactResolutionChainCongr e ch).termPack i hi = ch.termPack i hi := by
  induction ch generalizing M₂ i with
  | zero C₀ e₀ =>
    cases i with
    | zero => rfl
    | succ j => exact absurd hi (Nat.not_succ_le_zero j)
  | succ C₀ π hπ tail ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih _ j (Nat.succ_le_succ_iff.mp hi)

/-- Any module admitting an `ExactResolutionChain` is finitely generated. -/
lemma exactResolutionChainHeadFinite {S : Type u} [Ring S]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module Sᵐᵒᵖ M]
    (ch : ExactResolutionChain S M n) : Module.Finite Sᵐᵒᵖ M := by
  cases ch with
  | zero C₀ e₀ => exact Module.Finite.equiv e₀
  | succ C₀ π hπ _ => exact Module.Finite.of_surjective π hπ

/-- Definition 2.1(2): the `k`-delooping level `k-dell M` of a right `A`-module `M`, defined as
`inf {n ∈ ℕ | ∃ N ∈ mod A, Ωⁿ M ⊕| Ωⁿ⁺ᵏ N in mod̲ A}` in `ℕ∞`. -/
noncomputable def kdellMod (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] : ℕ∞ :=
  sInf { (x : ℕ∞) | ∃ (n : ℕ) (_ : x = (n : ℕ∞))
    (N : Type u) (_ : AddCommGroup N) (_ : Module Aᵐᵒᵖ N) (_ : Module.Finite Aᵐᵒᵖ N),
    IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) (syzygy Aᵐᵒᵖ (n + k) N) }

/-- Definitional unfolding of `kdellMod`. -/
lemma kdellMod_def (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    kdellMod A k M =
      sInf { (x : ℕ∞) | ∃ (n : ℕ) (_ : x = (n : ℕ∞))
        (N : Type u) (_ : AddCommGroup N) (_ : Module Aᵐᵒᵖ N) (_ : Module.Finite Aᵐᵒᵖ N),
        IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) (syzygy Aᵐᵒᵖ (n + k) N) } :=
  rfl

/-- Definition 2.1(1): the delooping level `dell M = 1-dell M`. -/
noncomputable def dellMod (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] : ℕ∞ :=
  kdellMod A 1 M

/-- Definitional unfolding of `dellMod`. -/
lemma dellMod_def (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    dellMod A M = kdellMod A 1 M :=
  rfl

/-- Definition 2.1(2): `M` is **infinitely deloopable** when `k-dell M = 0` for all `k ≥ 1`. -/
def IsInfinitelyDeloopable (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop :=
  ∀ k : ℕ, 1 ≤ k → kdellMod A k M = 0

/-- Definition 2.1(3): the derived delooping level `ddell M` of a right `A`-module `M`. -/
noncomputable def ddellMod (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] : ℕ∞ :=
  sInf { (x : ℕ∞) | ∃ (m n : ℕ) (_ : x = (m : ℕ∞)) (_ : n ≤ m)
    (M₀ : Type u) (_ : AddCommGroup M₀) (_ : Module Aᵐᵒᵖ M₀)
    (_ : M₀ ≃ₗ[Aᵐᵒᵖ] M) (ch : ExactResolutionChain A M₀ n),
    ∀ (i : ℕ) (hi : i ≤ n),
      kdellMod A (i + 1) (ch.term i hi) ≤ ((m - i : ℕ) : ℕ∞) }

/-- Definitional unfolding of `ddellMod`. -/
lemma ddellMod_def (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    ddellMod A M =
      sInf { (x : ℕ∞) | ∃ (m n : ℕ) (_ : x = (m : ℕ∞)) (_ : n ≤ m)
        (M₀ : Type u) (_ : AddCommGroup M₀) (_ : Module Aᵐᵒᵖ M₀)
        (_ : M₀ ≃ₗ[Aᵐᵒᵖ] M) (ch : ExactResolutionChain A M₀ n),
        ∀ (i : ℕ) (hi : i ≤ n),
          kdellMod A (i + 1) (ch.term i hi) ≤ ((m - i : ℕ) : ℕ∞) } :=
  rfl

/-- The `k`-delooping level `k-dell A` of an Artin algebra `A`, defined as the supremum of
`k-dell S` over all simple right `A`-modules `S`. -/
noncomputable def kdellAlg (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ) : WithBot ℕ∞ :=
  ⨆ (S : Type u) (_ : AddCommGroup S) (_ : Module Aᵐᵒᵖ S) (_ : IsSimpleModule Aᵐᵒᵖ S),
    (kdellMod A k S : WithBot ℕ∞)

/-- The delooping level `dell A` of an Artin algebra `A`. -/
noncomputable def dellAlg (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] : WithBot ℕ∞ :=
  kdellAlg A 1

/-- The derived delooping level `ddell A` of an Artin algebra `A`. -/
noncomputable def ddellAlg (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] : WithBot ℕ∞ :=
  ⨆ (S : Type u) (_ : AddCommGroup S) (_ : Module Aᵐᵒᵖ S) (_ : IsSimpleModule Aᵐᵒᵖ S),
    (ddellMod A S : WithBot ℕ∞)

theorem dellMod_eq_kdellMod_one (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    dellMod A M = kdellMod A 1 M :=
  rfl

theorem dellAlg_eq_kdellAlg_one (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] :
    dellAlg A = kdellAlg A 1 :=
  rfl

theorem kdellMod_le_of_exists (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    {k n : ℕ} {M : Type v} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module.Finite Aᵐᵒᵖ N]
    (h : IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) (syzygy Aᵐᵒᵖ (n + k) N)) :
    kdellMod A k M ≤ n :=
  sInf_le ⟨n, rfl, N, ‹_›, ‹_›, ‹_›, h⟩

theorem kdellMod_le_of_exists_general (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    {k n : ℕ} {M : Type v} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (N : Type w) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module.Finite Aᵐᵒᵖ N]
    (h : IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M) (syzygy Aᵐᵒᵖ (n + k) N)) :
    kdellMod A k M ≤ n := by
  rcases exists_finite_model_linearEquiv Aᵐᵒᵖ N with ⟨N₀, _, _, _, ⟨e⟩⟩
  obtain ⟨esyz⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (n + k) e
  exact kdellMod_le_of_exists A N₀ (h.of_linearEquiv_right esyz)

theorem kdellMod_le_of_le (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] [IsNoetherianRing Aᵐᵒᵖ]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    kdellMod A k₁ M ≤ kdellMod A k₂ M := by
  refine le_sInf ?_
  rintro x ⟨n, rfl, N, hGrp, hMod, hFin, hsum⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hshift : n + (k₁ + d) = (n + k₁) + d := (Nat.add_assoc n k₁ d).symm
  obtain ⟨e1⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ (n + k₁) d N
  have hsum' : IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n M)
      (syzygy Aᵐᵒᵖ (n + k₁) (syzygy Aᵐᵒᵖ d N)) :=
    (hsum.of_linearEquiv_right (syzygyEquivOfEq Aᵐᵒᵖ hshift N)).of_linearEquiv_right e1
  have : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ d N) := moduleFinite_syzygy Aᵐᵒᵖ d N
  rcases exists_finite_model_linearEquiv Aᵐᵒᵖ (syzygy Aᵐᵒᵖ d N) with ⟨N₀, _, _, _, ⟨e0⟩⟩
  obtain ⟨esyz⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (n + k₁) e0
  exact kdellMod_le_of_exists A N₀ (hsum'.of_linearEquiv_right esyz)

theorem dellMod_le_kdellMod (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] [IsNoetherianRing Aᵐᵒᵖ]
    {k : ℕ} (hk : 1 ≤ k) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    dellMod A M ≤ kdellMod A k M :=
  kdellMod_le_of_le A hk M

private theorem kdellMod_le_of_linearEquiv (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ) {X : Type v} {Y : Type w} [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y] (φ : X ≃ₗ[Aᵐᵒᵖ] Y) :
    kdellMod A k X ≤ kdellMod A k Y := by
  refine le_sInf ?_
  rintro x ⟨n, rfl, Z, hGrp, hMod, hFin, hsum⟩
  obtain ⟨es⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ n φ
  exact kdellMod_le_of_exists A Z (hsum.of_linearEquiv_left es)

theorem kdellMod_eq_of_linearEquiv (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ) {M : Type v} {N : Type w} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module Aᵐᵒᵖ N] (e : M ≃ₗ[Aᵐᵒᵖ] N) :
    kdellMod A k M = kdellMod A k N :=
  le_antisymm (kdellMod_le_of_linearEquiv A k e) (kdellMod_le_of_linearEquiv A k e.symm)

theorem ddellMod_le_dellMod (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M] :
    ddellMod A M ≤ dellMod A M := by
  refine le_sInf ?_
  rintro x ⟨m, rfl, N, hGrp, hMod, hFin, hsum⟩
  rcases exists_finite_model_linearEquiv Aᵐᵒᵖ M with ⟨M₀, _, _, _, ⟨e0⟩⟩
  refine sInf_le ⟨m, 0, rfl, Nat.zero_le m, M₀, inferInstance, inferInstance, e0.symm,
    .zero M₀ (LinearEquiv.refl Aᵐᵒᵖ M₀), fun i hi ↦ ?_⟩
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
  subst hi0
  simp only [Nat.sub_zero, Nat.zero_add, ExactResolutionChain.instAddCommGroupTerm,
    ExactResolutionChain.instModuleTerm, ExactResolutionChain.term,
    ExactResolutionChain.termPack]
  rw [← kdellMod_eq_of_linearEquiv A 1 e0]
  exact kdellMod_le_of_exists A N hsum

theorem kdellMod_eq_zero_of_projective (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M] :
    kdellMod A k M = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine kdellMod_le_of_exists A (PUnit.{u + 1}) ?_
  have : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 M) := Module.Finite.equiv (syzygyZeroEquiv Aᵐᵒᵖ M).symm
  have : Module.Projective Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 M) :=
    Module.Projective.of_equiv (syzygyZeroEquiv Aᵐᵒᵖ M).symm
  exact IsStableDirectSummand.of_projective Aᵐᵒᵖ _ _

end Delooping

end Papers.arxiv_2406_00253

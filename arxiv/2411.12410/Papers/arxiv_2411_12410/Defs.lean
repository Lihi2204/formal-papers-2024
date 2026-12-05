module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasief Khlaif, Mohammad Saleh, "Further
   Notes on Tightness", arXiv:2411.12410, https://arxiv.org/abs/2411.12410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Core Definitions and API for Tight, Essentially Tight, Quasi Tight, and Minimally Tight Modules

Defines the module-theoretic classes studied in Nasief Khlaif and Mohammad Saleh,
*Further Notes on Tightness* (`arXiv:2411.12410`): weakly `N`-injective, weakly injective,
`N`-tight, tight, essentially `N`-tight, essentially tight, quasi `N`-tight, quasi tight,
minimally `N`-tight (both literally and restricted to nonzero quotients), minimally tight,
direct-sum-of-indecomposables injective envelopes, and q.f.d. rings.

All definitions are formulated universe-polymorphically on canonical `Mathlib` and `TauCeti`
carriers (`TauCeti.IsInjectiveEnvelope`, `TauCeti.IsEssential`, `TauCeti.IsIndecomposableModule`,
`TauCeti.socle`) without imposing universe smallness assumptions. Right `R`-modules are realized
as left `Rᵐᵒᵖ`-modules `[Module Rᵐᵒᵖ M]`, matching the paper's convention that all rings are
associative with unity and all modules are right and unital.

## Main declarations

* `IsEssentialEmbedding`: injective `R`-linear map with essential range.
* `IsWeaklyRelInjective`, `IsWeaklyInjective`: weakly `N`-injective and weakly injective modules.
* `IsRelTight`, `IsTight`: `N`-tight and tight modules.
* `IsRelEssentiallyTight`, `IsEssentiallyTight`: essentially `N`-tight and essentially tight
  modules.
* `IsRelQuasiTight`, `IsQuasiTight`: quasi `N`-tight and quasi tight modules (Section 4.1).
* `IsRelMinimallyTight`, `IsMinimallyTight`, `IsRelNonzeroMinimallyTight`,
  `IsNonzeroMinimallyTight`: literal and nonzero-quotient minimally tight modules (Section 4.2).
* `IsDirectSumOfIndecomposables`, `HasIndecomposableEnvelope`, `IsFiniteDirectSumOfIndecomposables`,
  `HasFiniteIndecomposableEnvelope`, `IsLeftQfd`, `IsRightQfd`.
* Envelope-independence characterizations (`*_iff_of_isInjectiveEnvelope`) and arbitrary-universe
  transfer lemmas for finitely generated modules.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Section 2 (lines 74, 96): `IsWeaklyRelInjective`, `IsWeaklyInjective`, `IsRelTight`,
    `IsTight`, `IsRelEssentiallyTight`, `IsEssentiallyTight`, `IsRightQfd`.
  * Section 4.1, Definitions 4.1–4.2 (lines 231–237): `IsRelQuasiTight`, `IsQuasiTight`.
  * Section 4.2, Definitions 4.14–4.15 (lines 356–362): `IsRelMinimallyTight`, `IsMinimallyTight`,
    `IsRelNonzeroMinimallyTight`, `IsNonzeroMinimallyTight`.

## Formalization Notes

* Under literal Definition 4.14 (`IsRelMinimallyTight`, allowing `K = ⊤` so `N ⧸ K = 0`), every
  nontrivial module fails minimal tightness (proved in `BasicProperties.lean`);
  `IsRelNonzeroMinimallyTight` restricts to proper submodules `K ≠ ⊤`.
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w w'

/-! ### Essential Embeddings and Universe-Free Injective Envelopes -/

/-- An `R`-linear map `f : A →ₗ[R] B` is an **essential embedding** if it is injective and its
range is an essential submodule of `B`. -/
def IsEssentialEmbedding {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) : Prop :=
  Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f)

theorem isEssentialEmbedding_def {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) :
    IsEssentialEmbedding f = (Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f)) := by
  rfl

@[simp]
theorem isEssentialEmbedding_iff {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) :
    IsEssentialEmbedding f ↔ Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  rfl

/-- Every linear equivalence is an essential embedding. -/
theorem isEssentialEmbedding_of_linearEquiv {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) :
    IsEssentialEmbedding e.toLinearMap :=
  ⟨e.injective, by rw [LinearEquiv.range]; exact TauCeti.isEssential_top⟩

/-- Composition of two essential embeddings is an essential embedding. -/
theorem IsEssentialEmbedding.comp {R : Type u} {A : Type v} {B : Type w} {C : Type w'} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {g : B →ₗ[R] C} {f : A →ₗ[R] B} (hg : IsEssentialEmbedding g) (hf : IsEssentialEmbedding f) :
    IsEssentialEmbedding (g ∘ₗ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  rw [LinearMap.range_comp]
  exact hf.2.map hg.1 hg.2

/-- Post-composition with a linear equivalence preserves and reflects essential embeddings. -/
theorem isEssentialEmbedding_comp_linearEquiv_left_iff {R : Type u} {A : Type v} {B : Type w}
    {C : Type w'} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (e : B ≃ₗ[R] C) (f : A →ₗ[R] B) :
    IsEssentialEmbedding (e.toLinearMap ∘ₗ f) ↔ IsEssentialEmbedding f := by
  constructor
  · intro h
    have h1 := (isEssentialEmbedding_of_linearEquiv e.symm).comp h
    have heq : e.symm.toLinearMap ∘ₗ (e.toLinearMap ∘ₗ f) = f := by ext x; simp
    rwa [heq] at h1
  · intro h
    exact (isEssentialEmbedding_of_linearEquiv e).comp h

/-- Pre-composition with a linear equivalence preserves and reflects essential embeddings. -/
theorem isEssentialEmbedding_comp_linearEquiv_right_iff {R : Type u} {A : Type v} {B : Type w}
    {C : Type w'} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : B →ₗ[R] C) (e : A ≃ₗ[R] B) :
    IsEssentialEmbedding (f ∘ₗ e.toLinearMap) ↔ IsEssentialEmbedding f := by
  constructor
  · intro h
    have h1 := h.comp (isEssentialEmbedding_of_linearEquiv e.symm)
    have heq : (f ∘ₗ e.toLinearMap) ∘ₗ e.symm.toLinearMap = f := by ext x; simp
    rwa [heq] at h1
  · intro h
    exact h.comp (isEssentialEmbedding_of_linearEquiv e)

/-- Every module `M : Type v` over a ring `R : Type u` admits an injective envelope in
`Type (max u v)`, with no universe smallness assumption. -/
theorem exists_isInjectiveEnvelope_max (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] :
    ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module R E) (ε : M →ₗ[R] E),
      TauCeti.IsInjectiveEnvelope ε := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  obtain ⟨Q, hAdd, hMod, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope R (ULift.{u} M)
  let e : M ≃ₗ[R] ULift.{u} M := (ULift.moduleEquiv (R := R) (M := M)).symm
  refine ⟨Q, hAdd, hMod, i ∘ₗ e.toLinearMap, ?_⟩
  exact hi.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)

/-- Every finitely generated `R`-module in any universe is isomorphic to a quotient of a finite
free module `Fin n → R` in `Type u`. -/
theorem exists_linearEquiv_quotient_fin_pi {R : Type u} {N : Type w} [Ring R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    ∃ (n : ℕ) (K : Submodule R (Fin n → R)), Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] N) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := N)
  let e : s ≃ Fin s.card := s.equivFin
  let φ : (Fin s.card → R) →ₗ[R] N :=
    Fintype.linearCombination R (fun i : Fin s.card ↦ (e.symm i).1)
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    have hset : Set.range (fun i : Fin s.card ↦ (e.symm i).1) = (s : Set N) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    rw [hset, hs]
  exact ⟨s.card, LinearMap.ker φ, ⟨LinearMap.quotKerEquivOfSurjective φ hsurj⟩⟩

/-! ### Weakly Injective, Tight, Essentially Tight, Quasi Tight, and Minimally Tight Modules -/

/-- A module `M` is **weakly `N`-injective** if for every injective envelope `ε : M →ₗ[R] E` and
every `σ : N →ₗ[R] E`, there is a submodule `X ≤ E` with `range σ ≤ X` and `X ≃ₗ[R] M`. -/
def IsWeaklyRelInjective (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε →
      ∀ σ : N →ₗ[R] E, ∃ X : Submodule R E, LinearMap.range σ ≤ X ∧ Nonempty (X ≃ₗ[R] M)

theorem isWeaklyRelInjective_def (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsWeaklyRelInjective R M N =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ σ : N →ₗ[R] E, ∃ X : Submodule R E, LinearMap.range σ ≤ X ∧ Nonempty (X ≃ₗ[R] M) := by
  rfl

/-- A module `M` is **weakly injective** if it is weakly `N`-injective for every finitely generated
module `N`. -/
def IsWeaklyInjective (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsWeaklyRelInjective R M N

theorem isWeaklyInjective_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsWeaklyInjective R M =
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
        IsWeaklyRelInjective R M N := by
  rfl

/-- A module `M` is **`N`-tight** if for every submodule `K ≤ N`, whenever `N ⧸ K` embeds into
`E(M)`, `N ⧸ K` embeds into `M`. -/
def IsRelTight (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε →
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, Function.Injective g

theorem isRelTight_def (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsRelTight R M N =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ K : Submodule R N,
            (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
              ∃ g : (N ⧸ K) →ₗ[R] M, Function.Injective g := by
  rfl

/-- A module `M` is **tight** if it is `N`-tight for every finitely generated module `N`. -/
def IsTight (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsRelTight R M N

theorem isTight_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsTight R M =
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsRelTight R M N := by
  rfl

/-- A module `M` is **essentially `N`-tight** if for every submodule `K ≤ N`, whenever `N ⧸ K`
embeds essentially into `E(M)`, `N ⧸ K` embeds essentially into `M`. -/
def IsRelEssentiallyTight (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε →
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, IsEssentialEmbedding f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g

theorem isRelEssentiallyTight_def (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsRelEssentiallyTight R M N =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ K : Submodule R N,
            (∃ f : (N ⧸ K) →ₗ[R] E, IsEssentialEmbedding f) →
              ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g := by
  rfl

/-- A module `M` is **essentially tight** if it is essentially `N`-tight for every finitely
generated module `N`. -/
def IsEssentiallyTight (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsRelEssentiallyTight R M N

theorem isEssentiallyTight_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsEssentiallyTight R M =
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
        IsRelEssentiallyTight R M N := by
  rfl

/-- A module `M` is **quasi `N`-tight** if for every submodule `K ≤ N`, whenever `N ⧸ K` embeds
essentially into `E(M)`, `N ⧸ K` embeds into `M`. -/
def IsRelQuasiTight (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε →
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, IsEssentialEmbedding f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, Function.Injective g

theorem isRelQuasiTight_def (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsRelQuasiTight R M N =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ K : Submodule R N,
            (∃ f : (N ⧸ K) →ₗ[R] E, IsEssentialEmbedding f) →
              ∃ g : (N ⧸ K) →ₗ[R] M, Function.Injective g := by
  rfl

/-- A module `M` is **quasi tight** if it is quasi `N`-tight for every finitely generated module
`N`. -/
def IsQuasiTight (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsRelQuasiTight R M N

theorem isQuasiTight_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsQuasiTight R M =
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsRelQuasiTight R M N := by
  rfl

/-- Literal minimal relative tightness (allowing `K = ⊤`): `M` is **minimally `N`-tight** if for
every submodule `K ≤ N`, whenever `N ⧸ K` embeds into `E(M)`, `N ⧸ K` embeds essentially into
`M`. -/
def IsRelMinimallyTight (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε →
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g

theorem isRelMinimallyTight_def (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsRelMinimallyTight R M N =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ K : Submodule R N,
            (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
              ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g := by
  rfl

/-- Literal minimal tightness: `M` is **minimally tight** if it is minimally `N`-tight for every
finitely generated module `N`. -/
def IsMinimallyTight (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsRelMinimallyTight R M N

theorem isMinimallyTight_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    IsMinimallyTight R M =
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
        IsRelMinimallyTight R M N := by
  rfl

/-- Nonzero-quotient minimal relative tightness: `M` is **nonzero-minimally `N`-tight** if for
every proper submodule `K ≠ ⊤` of `N`, whenever `N ⧸ K` embeds into `E(M)`, `N ⧸ K` embeds
essentially into `M`. -/
def IsRelNonzeroMinimallyTight (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε →
      ∀ K : Submodule R N, K ≠ ⊤ →
        (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g

theorem isRelNonzeroMinimallyTight_def (R : Type u) (M : Type v) (N : Type w) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsRelNonzeroMinimallyTight R M N =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ K : Submodule R N, K ≠ ⊤ →
            (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
              ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g := by
  rfl

/-- Nonzero-quotient minimal tightness: `M` is **nonzero-minimally tight** if it is
nonzero-minimally `N`-tight for every finitely generated module `N`. -/
def IsNonzeroMinimallyTight (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
    IsRelNonzeroMinimallyTight R M N

theorem isNonzeroMinimallyTight_def (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] :
    IsNonzeroMinimallyTight R M =
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
        IsRelNonzeroMinimallyTight R M N := by
  rfl

/-! ### Direct Sums of Indecomposables and q.f.d. Rings -/

/-- A module `E` is an internal **direct sum of indecomposable submodules**. -/
def IsDirectSumOfIndecomposables (R : Type u) (E : Type v) [Ring R]
    [AddCommGroup E] [Module R E] : Prop :=
  ∃ (ι : Type v) (F : ι → Submodule R E),
    iSupIndep F ∧ (⨆ i, F i) = ⊤ ∧ ∀ i, TauCeti.IsIndecomposableModule R (F i)

theorem isDirectSumOfIndecomposables_def (R : Type u) (E : Type v) [Ring R]
    [AddCommGroup E] [Module R E] :
    IsDirectSumOfIndecomposables R E =
      ∃ (ι : Type v) (F : ι → Submodule R E),
        iSupIndep F ∧ (⨆ i, F i) = ⊤ ∧ ∀ i, TauCeti.IsIndecomposableModule R (F i) := by
  rfl

/-- A module `M` has an injective envelope decomposing as a direct sum of indecomposables. -/
def HasIndecomposableEnvelope (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε → IsDirectSumOfIndecomposables R E

theorem hasIndecomposableEnvelope_def (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] :
    HasIndecomposableEnvelope R M =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε → IsDirectSumOfIndecomposables R E := by
  rfl

/-- A module `E` is an internal **finite direct sum of indecomposable submodules**. -/
def IsFiniteDirectSumOfIndecomposables (R : Type u) (E : Type v) [Ring R]
    [AddCommGroup E] [Module R E] : Prop :=
  ∃ (n : ℕ) (F : Fin n → Submodule R E),
    iSupIndep F ∧ (⨆ i, F i) = ⊤ ∧ ∀ i, TauCeti.IsIndecomposableModule R (F i)

theorem isFiniteDirectSumOfIndecomposables_def (R : Type u) (E : Type v) [Ring R]
    [AddCommGroup E] [Module R E] :
    IsFiniteDirectSumOfIndecomposables R E =
      ∃ (n : ℕ) (F : Fin n → Submodule R E),
        iSupIndep F ∧ (⨆ i, F i) = ⊤ ∧ ∀ i, TauCeti.IsIndecomposableModule R (F i) := by
  rfl

/-- A module `M` has an injective envelope decomposing as a finite direct sum of indecomposables. -/
def HasFiniteIndecomposableEnvelope (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
    TauCeti.IsInjectiveEnvelope ε → IsFiniteDirectSumOfIndecomposables R E

theorem hasFiniteIndecomposableEnvelope_def (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] :
    HasFiniteIndecomposableEnvelope R M =
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε → IsFiniteDirectSumOfIndecomposables R E := by
  rfl

/-- A ring `R` is **left q.f.d.** (quotient finite dimensional) if every cyclic left `R`-module has
finitely generated socle. -/
def IsLeftQfd (R : Type u) [Ring R] : Prop :=
  ∀ I : Ideal R, (TauCeti.socle R (R ⧸ I)).FG

theorem isLeftQfd_def (R : Type u) [Ring R] :
    IsLeftQfd R = ∀ I : Ideal R, (TauCeti.socle R (R ⧸ I)).FG := by
  rfl

@[simp]
theorem isLeftQfd_iff (R : Type u) [Ring R] :
    IsLeftQfd R ↔ ∀ I : Ideal R, (TauCeti.socle R (R ⧸ I)).FG := by
  rfl

/-- A ring `R` is **right q.f.d.** if its opposite ring `Rᵐᵒᵖ` is left q.f.d., i.e., every cyclic
right `R`-module has finitely generated socle. -/
def IsRightQfd (R : Type u) [Ring R] : Prop :=
  IsLeftQfd Rᵐᵒᵖ

theorem isRightQfd_def (R : Type u) [Ring R] :
    IsRightQfd R = IsLeftQfd Rᵐᵒᵖ := by
  rfl

@[simp]
theorem isRightQfd_iff_isLeftQfd_mulOpposite (R : Type u) [Ring R] :
    IsRightQfd R ↔ IsLeftQfd Rᵐᵒᵖ := by
  rfl

/-! ### Independence of the Choice of Injective Envelope -/

private lemma exists_linearEquiv_of_isInjectiveEnvelope {R : Type u} {M : Type v}
    {E₁ : Type w} {E₂ : Type w'} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    [Small.{w} R] [Small.{w'} R]
    {ε₁ : M →ₗ[R] E₁} {ε₂ : M →ₗ[R] E₂}
    (h₁ : TauCeti.IsInjectiveEnvelope ε₁) (h₂ : TauCeti.IsInjectiveEnvelope ε₂) :
    Nonempty (E₁ ≃ₗ[R] E₂) :=
  let ⟨e, _⟩ := h₁.exists_linearEquiv h₂
  ⟨e⟩

/-- Checking weak `N`-injectivity against any single injective envelope `ε : M →ₗ[R] E` (in any
universe with `[Small.{w'} R]`) is equivalent to `IsWeaklyRelInjective R M N`. -/
theorem isWeaklyRelInjective_iff_of_isInjectiveEnvelope {R : Type u} {M : Type v} {N : Type w}
    {E : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [Small.{w'} R]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) :
    IsWeaklyRelInjective R M N ↔
      ∀ σ : N →ₗ[R] E, ∃ X : Submodule R E, LinearMap.range σ ≤ X ∧ Nonempty (X ≃ₗ[R] M) := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  constructor
  · intro h σ
    obtain ⟨E₀, _, _, ε₀, hε₀⟩ := exists_isInjectiveEnvelope_max R M
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε hε₀
    obtain ⟨X₀, hX₀, ⟨eX⟩⟩ := h hε₀ (e.toLinearMap ∘ₗ σ)
    refine ⟨X₀.map e.symm.toLinearMap, ?_, ⟨(e.symm.submoduleMap X₀).symm.trans eX⟩⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨e (σ x), hX₀ ⟨x, rfl⟩, by simp⟩
  · intro h E₀ _ _ ε₀ hε₀ σ
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε₀ hε
    obtain ⟨X, hX, ⟨eX⟩⟩ := h (e.toLinearMap ∘ₗ σ)
    refine ⟨X.map e.symm.toLinearMap, ?_, ⟨(e.symm.submoduleMap X).symm.trans eX⟩⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨e (σ x), hX ⟨x, rfl⟩, by simp⟩

/-- Checking `N`-tightness against any single injective envelope `ε : M →ₗ[R] E`. -/
theorem isRelTight_iff_of_isInjectiveEnvelope {R : Type u} {M : Type v} {N : Type w}
    {E : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [Small.{w'} R]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) :
    IsRelTight R M N ↔
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, Function.Injective g := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  constructor
  · intro h K ⟨f, hf⟩
    obtain ⟨E₀, _, _, ε₀, hε₀⟩ := exists_isInjectiveEnvelope_max R M
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε hε₀
    exact h hε₀ K ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩
  · intro h E₀ _ _ ε₀ hε₀ K ⟨f, hf⟩
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε₀ hε
    exact h K ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩

/-- Checking essential `N`-tightness against any single injective envelope `ε : M →ₗ[R] E`. -/
theorem isRelEssentiallyTight_iff_of_isInjectiveEnvelope {R : Type u} {M : Type v} {N : Type w}
    {E : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [Small.{w'} R]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) :
    IsRelEssentiallyTight R M N ↔
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, IsEssentialEmbedding f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  constructor
  · intro h K ⟨f, hf⟩
    obtain ⟨E₀, _, _, ε₀, hε₀⟩ := exists_isInjectiveEnvelope_max R M
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε hε₀
    exact h hε₀ K ⟨e.toLinearMap ∘ₗ f, (isEssentialEmbedding_of_linearEquiv e).comp hf⟩
  · intro h E₀ _ _ ε₀ hε₀ K ⟨f, hf⟩
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε₀ hε
    exact h K ⟨e.toLinearMap ∘ₗ f, (isEssentialEmbedding_of_linearEquiv e).comp hf⟩

/-- Checking quasi `N`-tightness against any single injective envelope `ε : M →ₗ[R] E`. -/
theorem isRelQuasiTight_iff_of_isInjectiveEnvelope {R : Type u} {M : Type v} {N : Type w}
    {E : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [Small.{w'} R]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) :
    IsRelQuasiTight R M N ↔
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, IsEssentialEmbedding f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, Function.Injective g := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  constructor
  · intro h K ⟨f, hf⟩
    obtain ⟨E₀, _, _, ε₀, hε₀⟩ := exists_isInjectiveEnvelope_max R M
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε hε₀
    exact h hε₀ K ⟨e.toLinearMap ∘ₗ f, (isEssentialEmbedding_of_linearEquiv e).comp hf⟩
  · intro h E₀ _ _ ε₀ hε₀ K ⟨f, hf⟩
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε₀ hε
    exact h K ⟨e.toLinearMap ∘ₗ f, (isEssentialEmbedding_of_linearEquiv e).comp hf⟩

/-- Checking literal minimal `N`-tightness against any single injective envelope. -/
theorem isRelMinimallyTight_iff_of_isInjectiveEnvelope {R : Type u} {M : Type v} {N : Type w}
    {E : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [Small.{w'} R]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) :
    IsRelMinimallyTight R M N ↔
      ∀ K : Submodule R N,
        (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  constructor
  · intro h K ⟨f, hf⟩
    obtain ⟨E₀, _, _, ε₀, hε₀⟩ := exists_isInjectiveEnvelope_max R M
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε hε₀
    exact h hε₀ K ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩
  · intro h E₀ _ _ ε₀ hε₀ K ⟨f, hf⟩
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε₀ hε
    exact h K ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩

/-- Checking nonzero-quotient minimal `N`-tightness against any single injective envelope. -/
theorem isRelNonzeroMinimallyTight_iff_of_isInjectiveEnvelope {R : Type u} {M : Type v}
    {N : Type w} {E : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup E] [Module R E] [Small.{w'} R]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) :
    IsRelNonzeroMinimallyTight R M N ↔
      ∀ K : Submodule R N, K ≠ ⊤ →
        (∃ f : (N ⧸ K) →ₗ[R] E, Function.Injective f) →
          ∃ g : (N ⧸ K) →ₗ[R] M, IsEssentialEmbedding g := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  constructor
  · intro h K hK ⟨f, hf⟩
    obtain ⟨E₀, _, _, ε₀, hε₀⟩ := exists_isInjectiveEnvelope_max R M
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε hε₀
    exact h hε₀ K hK ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩
  · intro h E₀ _ _ ε₀ hε₀ K hK ⟨f, hf⟩
    obtain ⟨e⟩ := exists_linearEquiv_of_isInjectiveEnvelope hε₀ hε
    exact h K hK ⟨e.toLinearMap ∘ₗ f, e.injective.comp hf⟩

/-! ### Transfer Along Linear Equivalences and Across Universes -/

/-- `IsWeaklyRelInjective` is invariant under linear equivalences in the second argument `N`. -/
theorem isWeaklyRelInjective_of_linearEquiv_right {R : Type u} {M : Type v} {N₁ : Type w}
    {N₂ : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsWeaklyRelInjective R M N₁) :
    IsWeaklyRelInjective R M N₂ := by
  intro E _ _ ε hε σ
  obtain ⟨X, hX, hXM⟩ := h hε (σ ∘ₗ e.toLinearMap)
  refine ⟨X, ?_, hXM⟩
  rintro _ ⟨x, rfl⟩
  exact hX ⟨e.symm x, by simp⟩

/-- `IsRelTight` is invariant under linear equivalences in `N`. -/
theorem isRelTight_of_linearEquiv_right {R : Type u} {M : Type v} {N₁ : Type w} {N₂ : Type w'}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsRelTight R M N₁) :
    IsRelTight R M N₂ := by
  intro E _ _ ε hε K ⟨f, hf⟩
  let K₁ : Submodule R N₁ := K.comap e.toLinearMap
  have hmap : K₁.map e.toLinearMap = K := by
    ext x; simp [K₁]
  let q : (N₁ ⧸ K₁) ≃ₗ[R] (N₂ ⧸ K) := Submodule.Quotient.equiv K₁ K e hmap
  obtain ⟨g, hg⟩ := h hε K₁ ⟨f ∘ₗ q.toLinearMap, hf.comp q.injective⟩
  exact ⟨g ∘ₗ q.symm.toLinearMap, hg.comp q.symm.injective⟩

/-- `IsRelEssentiallyTight` is invariant under linear equivalences in `N`. -/
theorem isRelEssentiallyTight_of_linearEquiv_right {R : Type u} {M : Type v} {N₁ : Type w}
    {N₂ : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsRelEssentiallyTight R M N₁) :
    IsRelEssentiallyTight R M N₂ := by
  intro E _ _ ε hε K ⟨f, hf⟩
  let K₁ : Submodule R N₁ := K.comap e.toLinearMap
  have hmap : K₁.map e.toLinearMap = K := by ext x; simp [K₁]
  let q : (N₁ ⧸ K₁) ≃ₗ[R] (N₂ ⧸ K) := Submodule.Quotient.equiv K₁ K e hmap
  obtain ⟨g, hg⟩ := h hε K₁ ⟨f ∘ₗ q.toLinearMap, hf.comp (isEssentialEmbedding_of_linearEquiv q)⟩
  exact ⟨g ∘ₗ q.symm.toLinearMap, hg.comp (isEssentialEmbedding_of_linearEquiv q.symm)⟩

/-- `IsRelQuasiTight` is invariant under linear equivalences in `N`. -/
theorem isRelQuasiTight_of_linearEquiv_right {R : Type u} {M : Type v} {N₁ : Type w}
    {N₂ : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsRelQuasiTight R M N₁) :
    IsRelQuasiTight R M N₂ := by
  intro E _ _ ε hε K ⟨f, hf⟩
  let K₁ : Submodule R N₁ := K.comap e.toLinearMap
  have hmap : K₁.map e.toLinearMap = K := by ext x; simp [K₁]
  let q : (N₁ ⧸ K₁) ≃ₗ[R] (N₂ ⧸ K) := Submodule.Quotient.equiv K₁ K e hmap
  obtain ⟨g, hg⟩ := h hε K₁ ⟨f ∘ₗ q.toLinearMap, hf.comp (isEssentialEmbedding_of_linearEquiv q)⟩
  exact ⟨g ∘ₗ q.symm.toLinearMap, hg.comp q.symm.injective⟩

/-- `IsRelMinimallyTight` is invariant under linear equivalences in `N`. -/
theorem isRelMinimallyTight_of_linearEquiv_right {R : Type u} {M : Type v} {N₁ : Type w}
    {N₂ : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsRelMinimallyTight R M N₁) :
    IsRelMinimallyTight R M N₂ := by
  intro E _ _ ε hε K ⟨f, hf⟩
  let K₁ : Submodule R N₁ := K.comap e.toLinearMap
  have hmap : K₁.map e.toLinearMap = K := by ext x; simp [K₁]
  let q : (N₁ ⧸ K₁) ≃ₗ[R] (N₂ ⧸ K) := Submodule.Quotient.equiv K₁ K e hmap
  obtain ⟨g, hg⟩ := h hε K₁ ⟨f ∘ₗ q.toLinearMap, hf.comp q.injective⟩
  exact ⟨g ∘ₗ q.symm.toLinearMap, hg.comp (isEssentialEmbedding_of_linearEquiv q.symm)⟩

/-- `IsRelNonzeroMinimallyTight` is invariant under linear equivalences in `N`. -/
theorem isRelNonzeroMinimallyTight_of_linearEquiv_right {R : Type u} {M : Type v} {N₁ : Type w}
    {N₂ : Type w'} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂) (h : IsRelNonzeroMinimallyTight R M N₁) :
    IsRelNonzeroMinimallyTight R M N₂ := by
  intro E _ _ ε hε K hK ⟨f, hf⟩
  let K₁ : Submodule R N₁ := K.comap e.toLinearMap
  have hmap : K₁.map e.toLinearMap = K := by ext x; simp [K₁]
  have hK₁ : K₁ ≠ ⊤ := fun htop ↦ hK (by rw [← hmap, htop, Submodule.map_top, LinearEquiv.range])
  let q : (N₁ ⧸ K₁) ≃ₗ[R] (N₂ ⧸ K) := Submodule.Quotient.equiv K₁ K e hmap
  obtain ⟨g, hg⟩ := h hε K₁ hK₁ ⟨f ∘ₗ q.toLinearMap, hf.comp q.injective⟩
  exact ⟨g ∘ₗ q.symm.toLinearMap, hg.comp (isEssentialEmbedding_of_linearEquiv q.symm)⟩

/-- A weakly injective module is weakly `N`-injective for every finitely generated module `N` in
any universe. -/
theorem IsWeaklyInjective.rel {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsWeaklyInjective R M) : IsWeaklyRelInjective R M N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact isWeaklyRelInjective_of_linearEquiv_right e (h ((Fin n → R) ⧸ K))

/-- A tight module is `N`-tight for every finitely generated module `N` in any universe. -/
theorem IsTight.rel {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsTight R M) : IsRelTight R M N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact isRelTight_of_linearEquiv_right e (h ((Fin n → R) ⧸ K))

/-- An essentially tight module is essentially `N`-tight for every finitely generated `N` in any
universe. -/
theorem IsEssentiallyTight.rel {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsEssentiallyTight R M) : IsRelEssentiallyTight R M N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact isRelEssentiallyTight_of_linearEquiv_right e (h ((Fin n → R) ⧸ K))

/-- A quasi tight module is quasi `N`-tight for every finitely generated `N` in any universe. -/
theorem IsQuasiTight.rel {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsQuasiTight R M) : IsRelQuasiTight R M N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact isRelQuasiTight_of_linearEquiv_right e (h ((Fin n → R) ⧸ K))

/-- A minimally tight module is minimally `N`-tight for every finitely generated `N` in any
universe. -/
theorem IsMinimallyTight.rel {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsMinimallyTight R M) : IsRelMinimallyTight R M N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact isRelMinimallyTight_of_linearEquiv_right e (h ((Fin n → R) ⧸ K))

/-- A nonzero-minimally tight module is nonzero-minimally `N`-tight for every finitely generated
`N` in any universe. -/
theorem IsNonzeroMinimallyTight.rel {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsNonzeroMinimallyTight R M) : IsRelNonzeroMinimallyTight R M N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact isRelNonzeroMinimallyTight_of_linearEquiv_right e (h ((Fin n → R) ⧸ K))

end Papers.arxiv_2411_12410

end

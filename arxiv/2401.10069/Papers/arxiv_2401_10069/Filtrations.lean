module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, Luis Fernando
   Tzec Poot, "A second note on homological systems", arXiv:2401.10069,
   https://arxiv.org/abs/2401.10069. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2401_10069.HomologicalSystems

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Module.Submodule.Quotient

/-!
# Extended $\Delta$-Filtered Modules and Slim Filtrations

Formalization of extended $\Delta$-filtered modules $\widetilde{\mathcal{F}}(\Delta)$, slim
$\widetilde{\Delta}$-filtrations, filtration cardinalities $\ell_\omega(F)$, and Remark
`\ref{obvio_pero_necesario}` from Section 2 of *A second note on homological systems*
(`arXiv:2401.10069v1`).

## Main declarations

* `Papers.«arxiv-2401.10069».ExtendedDeltaFiltration`: finite strictly increasing submodule chains
  `0 = M₀ < M₁ < ... < Mₛ = M` whose consecutive quotients are isomorphic to finite-support sums
  `⨁ ω : Ωᵢ, (I ω →₀ Δ ω)` with `Ωᵢ : Finset Ω` finite.
* `Papers.«arxiv-2401.10069».SlimExtendedDeltaFiltration`: finite strictly increasing submodule
  chains `0 = H₀ < H₁ < ... < Hₜ = M` whose consecutive quotients are isomorphic to
  `(I j →₀ Δ (ω j))`.
* `Papers.«arxiv-2401.10069».IsExtendedDeltaFiltered`: membership predicate for
  $\widetilde{\mathcal{F}}(\Delta)$.
* `Papers.«arxiv-2401.10069».ExtendedDeltaFiltration.cardinality`,
  `Papers.«arxiv-2401.10069».SlimExtendedDeltaFiltration.cardinality`: filtration multiplicities
  `ℓ_ω(F)` valued in `Cardinal`.
* `Papers.«arxiv-2401.10069».ExtendedDeltaFiltration.exists_slim`: refinement of every
  `ExtendedDeltaFiltration` to a `SlimExtendedDeltaFiltration` preserving `ℓ_ω` (Remark
  `\ref{obvio_pero_necesario}`).
* `Papers.«arxiv-2401.10069».isExtendedDeltaFiltered_zero`,
  `Papers.«arxiv-2401.10069».isExtendedDeltaFiltered_of_linearEquiv`,
  `Papers.«arxiv-2401.10069».isExtendedDeltaFiltered_of_shortExact`: closure of
  $\widetilde{\mathcal{F}}(\Delta)$ under zero modules, isomorphisms, and extensions.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Definition ($\widetilde{\mathcal{F}}(\Delta)$, slim $\widetilde{\Delta}$-filtration,
    $\ell_\omega$): `ExtendedDeltaFiltration`, `SlimExtendedDeltaFiltration`,
    `IsExtendedDeltaFiltered`, `ExtendedDeltaFiltration.cardinality`,
    `SlimExtendedDeltaFiltration.cardinality`.
  - Remark `\ref{obvio_pero_necesario}`: `isExtendedDeltaFiltered_zero`,
    `isExtendedDeltaFiltered_of_linearEquiv`, `isExtendedDeltaFiltered_of_shortExact`,
    `ExtendedDeltaFiltration.exists_slim`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10069

open CategoryTheory DirectSum

universe u v w

section Filtrations

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)

/-- Helper type for a single step `⨁ ω : s, (I ω →₀ H.Δ ω)` of a `widetilde{Δ}`-filtration,
where `s : Finset Ω` and each `I ω : Type v`. -/
abbrev BlockDirectSum (s : Finset Ω) (I : Ω → Type v) : Type (max v w) :=
  ⨁ ω : s, (I ω →₀ H.Δ ω.1)

/-- A `widetilde{Δ}`-filtration of an `R`-module `M : Type v` is a finite strictly increasing chain
`0 = M₀ < M₁ < ⋯ < M_length = M` of submodules such that each subquotient `M_{i+1} / M_i` is
isomorphic to `⨁ ω ∈ Ω_i, Δ_ω^{(I_i ω)}` for some finite subset `Ω_i : Finset Ω` and index sets
`I_i ω : Type v`. -/
structure ExtendedDeltaFiltration (M : Type v) [AddCommGroup M] [Module R M] where
  /-- Number of filtration steps `s`. -/
  length : ℕ
  /-- Chain of submodules `M₀, M₁, ..., M_length`. -/
  submod : Fin (length + 1) → Submodule R M
  /-- `M₀ = ⊥`. -/
  submod_zero : submod 0 = ⊥
  /-- `M_length = ⊤`. -/
  submod_last : submod (Fin.last length) = ⊤
  /-- Strictly increasing chain `M_i < M_{i+1}`. -/
  strictMono : ∀ i : Fin length, submod i.castSucc < submod i.succ
  /-- Finite subset `Ω_i ⊆ Ω` appearing at step `i`. -/
  support : Fin length → Finset Ω
  /-- Multiplicity index set `I_i ω : Type v` at step `i` and label `ω`. -/
  indexType : Fin length → Ω → Type v
  /-- Witness that each quotient `(M_{i+1}) / (M_i inside M_{i+1})` is isomorphic to
  `⨁ ω : support i, (indexType i ω →₀ Δ ω)`. -/
  stepIso : ∀ i : Fin length,
    Nonempty
      ((↥(submod i.succ) ⧸ Submodule.comap (submod i.succ).subtype (submod i.castSucc)) ≃ₗ[R]
        let _ : DecidableEq Ω := Classical.decEq Ω
        ⨁ ω : support i, (indexType i ω →₀ H.Δ ω.1))

/-- A slim `widetilde{Δ}`-filtration of `M` is a finite strictly increasing chain
`0 = H₀ < H₁ < ⋯ < H_length = M` such that each step `H_{j+1} / H_j` is isomorphic to a single
isotypic direct sum `Δ_{ω_j}^{(I_j)}`. -/
structure SlimExtendedDeltaFiltration (M : Type v) [AddCommGroup M] [Module R M] where
  /-- Number of filtration steps `t`. -/
  length : ℕ
  /-- Chain of submodules `H₀, H₁, ..., H_length`. -/
  submod : Fin (length + 1) → Submodule R M
  /-- `H₀ = ⊥`. -/
  submod_zero : submod 0 = ⊥
  /-- `H_length = ⊤`. -/
  submod_last : submod (Fin.last length) = ⊤
  /-- Strictly increasing chain `H_j < H_{j+1}`. -/
  strictMono : ∀ j : Fin length, submod j.castSucc < submod j.succ
  /-- Index label `ω_j ∈ Ω` for step `j`. -/
  label : Fin length → Ω
  /-- Multiplicity index set `I_j : Type v` for step `j`. -/
  indexType : Fin length → Type v
  /-- Witness that `(H_{j+1}) / (H_j inside H_{j+1})` is isomorphic to
  `(indexType j →₀ Δ (label j))`. -/
  stepIso : ∀ j : Fin length,
    Nonempty
      ((↥(submod j.succ) ⧸ Submodule.comap (submod j.succ).subtype (submod j.castSucc)) ≃ₗ[R]
        (indexType j →₀ H.Δ (label j)))

/-- A module `M` lies in `widetilde{ℱ}(Δ)` iff it admits an `ExtendedDeltaFiltration H M`. -/
def IsExtendedDeltaFiltered (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  Nonempty (ExtendedDeltaFiltration H M)

@[simp]
lemma isExtendedDeltaFiltered_iff (M : Type v) [AddCommGroup M] [Module R M] :
    IsExtendedDeltaFiltered H M ↔ Nonempty (ExtendedDeltaFiltration H M) :=
  Iff.rfl

/-- Convert a `SlimExtendedDeltaFiltration` into an `ExtendedDeltaFiltration` with singleton
supports `{ω_j}`. -/
noncomputable def SlimExtendedDeltaFiltration.toExtended {M : Type v} [AddCommGroup M] [Module R M]
    (S : SlimExtendedDeltaFiltration H M) : ExtendedDeltaFiltration H M where
  length := S.length
  submod := S.submod
  submod_zero := S.submod_zero
  submod_last := S.submod_last
  strictMono := S.strictMono
  support j := {S.label j}
  indexType j ω := by
    classical
    exact if ω = S.label j then S.indexType j else PEmpty.{v + 1}
  stepIso j := by
    classical
    obtain ⟨e⟩ := S.stepIso j
    let E (ω : ({S.label j} : Finset Ω)) :=
      (if ω.1 = S.label j then S.indexType j else PEmpty.{v + 1}) →₀ H.Δ ω.1
    let ω₀ : ({S.label j} : Finset Ω) := ⟨S.label j, Finset.mem_singleton_self _⟩
    let castF : (S.indexType j →₀ H.Δ (S.label j)) ≃ₗ[R] E ω₀ :=
      Finsupp.domLCongr (Equiv.cast (by simp [ω₀]))
    let eqv : (S.indexType j →₀ H.Δ (S.label j)) ≃ₗ[R] ⨁ ω : ({S.label j} : Finset Ω), E ω :=
      { toFun := fun f ↦ DirectSum.lof R _ E ω₀ (castF f)
        invFun := fun g ↦ castF.symm (DirectSum.component R _ E ω₀ g)
        left_inv := fun f ↦ by simp
        right_inv := fun g ↦ by
          ext ω x
          have hω : ω = ω₀ := Subtype.ext (Finset.mem_singleton.mp ω.2)
          subst hω
          simp only [DirectSum.lof_apply, LinearEquiv.apply_symm_apply]
          rfl
        map_add' := fun f₁ f₂ ↦ by simp
        map_smul' := fun r f ↦ by simp }
    exact ⟨e.trans eqv⟩

/-- The cardinality `ℓ_ω(F)` of factors isomorphic to `Δ ω` in an `ExtendedDeltaFiltration F`. -/
noncomputable def ExtendedDeltaFiltration.cardinality {M : Type v} [AddCommGroup M] [Module R M]
    (F : ExtendedDeltaFiltration H M) (ω : Ω) : Cardinal.{v} := by
  classical
  exact ∑ i : Fin F.length, if ω ∈ F.support i then Cardinal.mk (F.indexType i ω) else 0

/-- The cardinality `ℓ_ω(S)` of factors isomorphic to `Δ ω` in a `SlimExtendedDeltaFiltration S`. -/
noncomputable def SlimExtendedDeltaFiltration.cardinality {M : Type v} [AddCommGroup M]
    [Module R M] (S : SlimExtendedDeltaFiltration H M) (ω : Ω) : Cardinal.{v} := by
  classical
  exact ∑ j : Fin S.length, if S.label j = ω then Cardinal.mk (S.indexType j) else 0

lemma SlimExtendedDeltaFiltration.cardinality_def {M : Type v} [AddCommGroup M]
    [Module R M] (S : SlimExtendedDeltaFiltration H M) (ω : Ω) :
    S.cardinality H ω =
      ∑ j : Fin S.length,
        (let _ := Classical.propDecidable;
          if S.label j = ω then Cardinal.mk (S.indexType j) else 0) := by
  classical
  exact Fintype.sum_congr _ _ fun _ ↦ by congr 1

@[simp]
lemma SlimExtendedDeltaFiltration.toExtended_cardinality {M : Type v} [AddCommGroup M]
    [Module R M] (S : SlimExtendedDeltaFiltration H M) (ω : Ω) :
    (S.toExtended H).cardinality H ω = S.cardinality H ω := by
  classical
  simp only [ExtendedDeltaFiltration.cardinality, SlimExtendedDeltaFiltration.cardinality,
    SlimExtendedDeltaFiltration.toExtended]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ω = S.label j
  · subst hj
    simp
  · simp [hj, Ne.symm hj]

/-- Every zero (subsingleton) module admits the empty `SlimExtendedDeltaFiltration`, hence lies
in `widetilde{ℱ}(Δ)`. -/
def slimExtendedDeltaFiltrationOfSubsingleton (M : Type v) [AddCommGroup M] [Module R M]
    [Subsingleton M] : SlimExtendedDeltaFiltration H M where
  length := 0
  submod _ := ⊥
  submod_zero := rfl
  submod_last := (Submodule.eq_bot_of_subsingleton (p := (⊤ : Submodule R M))).symm
  strictMono i := Fin.elim0 i
  label i := Fin.elim0 i
  indexType i := Fin.elim0 i
  stepIso i := Fin.elim0 i

/-- Every subsingleton (zero) module belongs to `widetilde{ℱ}(Δ)`. -/
theorem isExtendedDeltaFiltered_zero (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsExtendedDeltaFiltered H M :=
  ⟨(slimExtendedDeltaFiltrationOfSubsingleton H M).toExtended H⟩

/-- Transport an `ExtendedDeltaFiltration` along a linear equivalence. -/
noncomputable def ExtendedDeltaFiltration.ofLinearEquiv {M N : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (F : ExtendedDeltaFiltration H M) : ExtendedDeltaFiltration H N where
  length := F.length
  submod i := (F.submod i).map e.toLinearMap
  submod_zero := by simp [F.submod_zero]
  submod_last := by
    rw [F.submod_last, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  strictMono i := Submodule.map_strictMono_of_injective e.injective (F.strictMono i)
  support := F.support
  indexType := F.indexType
  stepIso i := by
    obtain ⟨φ⟩ := F.stepIso i
    exact ⟨(LinearMap.mapSubquotientEquivOfInjective e.toLinearMap e.injective
      (F.submod i.castSucc) (F.submod i.succ)).trans φ⟩

/-- Transport a `SlimExtendedDeltaFiltration` along a linear equivalence. -/
noncomputable def SlimExtendedDeltaFiltration.ofLinearEquiv {M N : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (S : SlimExtendedDeltaFiltration H M) : SlimExtendedDeltaFiltration H N where
  length := S.length
  submod i := (S.submod i).map e.toLinearMap
  submod_zero := by simp [S.submod_zero]
  submod_last := by
    rw [S.submod_last, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  strictMono i := Submodule.map_strictMono_of_injective e.injective (S.strictMono i)
  label := S.label
  indexType := S.indexType
  stepIso i := by
    obtain ⟨φ⟩ := S.stepIso i
    exact ⟨(LinearMap.mapSubquotientEquivOfInjective e.toLinearMap e.injective
      (S.submod i.castSucc) (S.submod i.succ)).trans φ⟩

@[simp]
lemma ExtendedDeltaFiltration.ofLinearEquiv_cardinality {M N : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (F : ExtendedDeltaFiltration H M) (ω : Ω) :
    (F.ofLinearEquiv H e).cardinality H ω = F.cardinality H ω :=
  rfl

@[simp]
lemma SlimExtendedDeltaFiltration.ofLinearEquiv_cardinality {M N : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (S : SlimExtendedDeltaFiltration H M) (ω : Ω) :
    (S.ofLinearEquiv H e).cardinality H ω = S.cardinality H ω :=
  rfl

/-- `widetilde{ℱ}(Δ)` is closed under `R`-linear equivalences. -/
theorem isExtendedDeltaFiltered_of_linearEquiv {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (hM : IsExtendedDeltaFiltered H M) :
    IsExtendedDeltaFiltered H N :=
  let ⟨F⟩ := hM
  ⟨F.ofLinearEquiv H e⟩

end Filtrations

section ShortExactHelpers

variable {R : Type u} [Ring R]

/-- Helper chain for concatenating two filtrations along a short exact sequence. -/
def extSubmodOfShortExact {L M N : Type v} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) {nL nN : ℕ}
    (subL : Fin (nL + 1) → Submodule R L) (subN : Fin (nN + 1) → Submodule R N)
    (k : Fin (nL + nN + 1)) : Submodule R M :=
  if hk : (k : ℕ) ≤ nL then
    (subL ⟨k, Nat.lt_succ_of_le hk⟩).map f
  else
    (subN ⟨k - nL, by omega⟩).comap g

private lemma extSubmodOfShortExact_le {L M N : Type v} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) {nL nN : ℕ}
    (subL : Fin (nL + 1) → Submodule R L) (subN : Fin (nN + 1) → Submodule R N)
    {k : Fin (nL + nN + 1)} (hk : (k : ℕ) ≤ nL) :
    extSubmodOfShortExact f g subL subN k = (subL ⟨k, Nat.lt_succ_of_le hk⟩).map f := by
  simp only [extSubmodOfShortExact]
  split_ifs
  rfl

private lemma extSubmodOfShortExact_gt {L M N : Type v} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) {nL nN : ℕ}
    (subL : Fin (nL + 1) → Submodule R L) (subN : Fin (nN + 1) → Submodule R N)
    {k : Fin (nL + nN + 1)} (hk : ¬ (k : ℕ) ≤ nL) :
    extSubmodOfShortExact f g subL subN k = (subN ⟨k - nL, by omega⟩).comap g := by
  simp only [extSubmodOfShortExact]
  split_ifs
  rfl

/-- Helper labels for concatenating two slim filtrations along a short exact sequence. -/
def labelOfShortExact {Ω : Type w} {nL nN : ℕ} (lblL : Fin nL → Ω) (lblN : Fin nN → Ω)
    (k : Fin (nL + nN)) : Ω :=
  if hk : (k : ℕ) < nL then lblL ⟨k, hk⟩ else lblN ⟨k - nL, by omega⟩

/-- Helper multiplicity index types for concatenating two slim filtrations along a short exact
sequence. -/
def idxOfShortExact {nL nN : ℕ} (idxL : Fin nL → Type v) (idxN : Fin nN → Type v)
    (k : Fin (nL + nN)) : Type v :=
  if hk : (k : ℕ) < nL then idxL ⟨k, hk⟩ else idxN ⟨k - nL, by omega⟩

/-- Helper support sets for concatenating two filtrations along a short exact sequence. -/
def suppOfShortExact {Ω : Type w} {nL nN : ℕ} (suppL : Fin nL → Finset Ω)
    (suppN : Fin nN → Finset Ω) (k : Fin (nL + nN)) : Finset Ω :=
  if hk : (k : ℕ) < nL then suppL ⟨k, hk⟩ else suppN ⟨k - nL, by omega⟩

/-- Helper multiplicity index families for concatenating two filtrations along a short exact
sequence. -/
def extIdxOfShortExact {Ω : Type w} {nL nN : ℕ} (idxL : Fin nL → Ω → Type v)
    (idxN : Fin nN → Ω → Type v) (k : Fin (nL + nN)) : Ω → Type v :=
  if hk : (k : ℕ) < nL then idxL ⟨k, hk⟩ else idxN ⟨k - nL, by omega⟩

lemma strictMono_ofShortExact {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {nL nN : ℕ} (subL : Fin (nL + 1) → Submodule R L) (subN : Fin (nN + 1) → Submodule R N)
    (hL0 : subL 0 = ⊥) (hLlast : subL (Fin.last nL) = ⊤)
    (hLmono : ∀ i : Fin nL, subL i.castSucc < subL i.succ)
    (hN0 : subN 0 = ⊥) (hNlast : subN (Fin.last nN) = ⊤)
    (hNmono : ∀ j : Fin nN, subN j.castSucc < subN j.succ) :
    (extSubmodOfShortExact f g subL subN 0 = ⊥) ∧
    (extSubmodOfShortExact f g subL subN (Fin.last (nL + nN)) = ⊤) ∧
    (∀ k : Fin (nL + nN),
      extSubmodOfShortExact f g subL subN k.castSucc <
        extSubmodOfShortExact f g subL subN k.succ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [extSubmodOfShortExact_le f g subL subN (k := 0) (by simp)]
    simp [hL0]
  · by_cases hN : nN = 0
    · have hk : ((Fin.last (nL + nN) : Fin (nL + nN + 1)) : ℕ) ≤ nL := by simp [hN]
      rw [extSubmodOfShortExact_le f g subL subN hk]
      have hlastL : (⟨_, Nat.lt_succ_of_le hk⟩ : Fin (nL + 1)) = Fin.last nL := by
        ext; simp [hN]
      rw [hlastL, hLlast, Submodule.map_top]
      have htopN : (⊥ : Submodule R N) = ⊤ := by
        rw [← hN0, ← hNlast]
        congr 1; ext; simp [hN]
      rw [Submodule.eq_top_iff']
      intro m
      have hgm : g m = 0 := by
        have hm' : g m ∈ (⊥ : Submodule R N) := htopN.symm ▸ Submodule.mem_top
        simpa using hm'
      rw [← LinearMap.mem_ker, ← hfg] at hgm
      exact hgm
    · have hk : ¬ ((Fin.last (nL + nN) : Fin (nL + nN + 1)) : ℕ) ≤ nL := by simp; omega
      rw [extSubmodOfShortExact_gt f g subL subN hk]
      have hlastN : (⟨((Fin.last (nL + nN) : Fin (nL + nN + 1)) : ℕ) - nL, by
          simp⟩ : Fin (nN + 1)) = Fin.last nN := by
        ext; simp
      rw [hlastN, hNlast, Submodule.comap_top]
  · intro k
    by_cases hk1 : (k.succ : ℕ) ≤ nL
    · have hk0 : (k.castSucc : ℕ) ≤ nL := by
        simp only [Fin.val_castSucc, Fin.val_succ] at hk1 ⊢; omega
      rw [extSubmodOfShortExact_le f g subL subN hk0,
        extSubmodOfShortExact_le f g subL subN hk1]
      exact Submodule.map_strictMono_of_injective hf (hLmono ⟨k, by
        simp only [Fin.val_succ] at hk1; omega⟩)
    · by_cases hk0 : (k.castSucc : ℕ) ≤ nL
      · have hkeq : (k : ℕ) = nL := by
          simp only [Fin.val_castSucc, Fin.val_succ] at hk0 hk1; omega
        have hkpos : 0 < nN := by omega
        rw [extSubmodOfShortExact_le f g subL subN hk0,
          extSubmodOfShortExact_gt f g subL subN hk1]
        have hk0' : (⟨(k.castSucc : ℕ), Nat.lt_succ_of_le hk0⟩ : Fin (nL + 1)) =
            Fin.last nL := by
          ext; simp [hkeq]
        have hk1' : (⟨(k.succ : ℕ) - nL, by
            simp only [Fin.val_succ] at hk1 ⊢; omega⟩ : Fin (nN + 1)) =
            (⟨0, hkpos⟩ : Fin nN).succ := by
          ext; simp [hkeq]
        rw [hk0', hk1', hLlast, Submodule.map_top, hfg]
        have hltN : ⊥ < subN (⟨0, hkpos⟩ : Fin nN).succ := by
          simpa [hN0] using hNmono ⟨0, hkpos⟩
        simpa [Submodule.comap_bot] using Submodule.comap_strictMono_of_surjective hg hltN
      · rw [extSubmodOfShortExact_gt f g subL subN hk0,
          extSubmodOfShortExact_gt f g subL subN hk1]
        have hlt : subN (⟨(k : ℕ) - nL, by
            simp only [Fin.val_castSucc] at hk0; omega⟩ : Fin nN).castSucc <
          subN (⟨(k : ℕ) - nL, by
            simp only [Fin.val_castSucc] at hk0; omega⟩ : Fin nN).succ :=
          hNmono ⟨(k : ℕ) - nL, by simp only [Fin.val_castSucc] at hk0; omega⟩
        have heq0 : (⟨(k : ℕ) - nL, by
            simp only [Fin.val_castSucc] at hk0; omega⟩ : Fin nN).castSucc =
            ⟨(k.castSucc : ℕ) - nL, by
              simp only [Fin.val_castSucc] at hk0 ⊢; omega⟩ := rfl
        have heq1 : (⟨(k : ℕ) - nL, by
            simp only [Fin.val_castSucc] at hk0; omega⟩ : Fin nN).succ =
            ⟨(k.succ : ℕ) - nL, by
              simp only [Fin.val_castSucc, Fin.val_succ] at hk0 hk1 ⊢; omega⟩ := by
          ext
          simp only [Fin.val_succ]
          simp only [Fin.val_castSucc] at hk0
          omega
        rw [heq0, heq1] at hlt
        exact Submodule.comap_strictMono_of_surjective hg hlt

lemma stepEq_ofShortExact_left {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) {nL nN : ℕ}
    (subL : Fin (nL + 1) → Submodule R L) (subN : Fin (nN + 1) → Submodule R N)
    {k : Fin (nL + nN)} (hk : (k : ℕ) < nL) :
    extSubmodOfShortExact f g subL subN k.castSucc = (subL (Fin.castLT k hk).castSucc).map f ∧
      extSubmodOfShortExact f g subL subN k.succ = (subL (Fin.castLT k hk).succ).map f := by
  have hk0 : (k.castSucc : ℕ) ≤ nL := by simp; omega
  have hk1 : (k.succ : ℕ) ≤ nL := by simp; omega
  rw [extSubmodOfShortExact_le f g subL subN hk0, extSubmodOfShortExact_le f g subL subN hk1]
  exact ⟨rfl, rfl⟩

lemma stepEq_ofShortExact_right {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hfg : LinearMap.range f = LinearMap.ker g)
    {nL nN : ℕ} (subL : Fin (nL + 1) → Submodule R L) (subN : Fin (nN + 1) → Submodule R N)
    (hLlast : subL (Fin.last nL) = ⊤) (hN0 : subN 0 = ⊥)
    {k : Fin (nL + nN)} (hk : ¬ (k : ℕ) < nL) :
    let j : Fin nN := ⟨k - nL, by omega⟩
    extSubmodOfShortExact f g subL subN k.castSucc = (subN j.castSucc).comap g ∧
      extSubmodOfShortExact f g subL subN k.succ = (subN j.succ).comap g := by
  intro j
  have hk1 : ¬ (k.succ : ℕ) ≤ nL := by simp; omega
  constructor
  · by_cases hkeq : (k : ℕ) = nL
    · have hk0 : (k.castSucc : ℕ) ≤ nL := by simp [hkeq]
      rw [extSubmodOfShortExact_le f g subL subN hk0]
      have hlast : (⟨(k.castSucc : ℕ), Nat.lt_succ_of_le hk0⟩ : Fin (nL + 1)) =
          Fin.last nL := by
        ext; simp [hkeq]
      have hj0 : j.castSucc = 0 := by ext; simp [j, hkeq]
      rw [hlast, hLlast, Submodule.map_top, hfg, hj0, hN0, Submodule.comap_bot]
    · have hk0 : ¬ (k.castSucc : ℕ) ≤ nL := by simp; omega
      rw [extSubmodOfShortExact_gt f g subL subN hk0]
      rfl
  · rw [extSubmodOfShortExact_gt f g subL subN hk1]
    have hj1 : j.succ = ⟨(k.succ : ℕ) - nL, by
        simp only [Fin.val_succ] at hk1 ⊢; omega⟩ := by
      ext; simp [j]; omega
    rw [hj1]

end ShortExactHelpers

section FiltrationsRest

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)

/-- Concatenate filtrations along a short exact sequence `0 → L → M → N → 0` (given as injective
`f : L →ₗ[R] M`, surjective `g : M →ₗ[R] N`, and `LinearMap.range f = LinearMap.ker g`), summing
`cardinality` at every `ω : Ω`. -/
noncomputable def ExtendedDeltaFiltration.ofShortExact {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (FL : ExtendedDeltaFiltration H L) (FN : ExtendedDeltaFiltration H N) :
    ExtendedDeltaFiltration H M where
  length := FL.length + FN.length
  submod k := extSubmodOfShortExact f g FL.submod FN.submod k
  submod_zero := (strictMono_ofShortExact f g hf hg hfg FL.submod FN.submod
    FL.submod_zero FL.submod_last FL.strictMono FN.submod_zero FN.submod_last FN.strictMono).1
  submod_last := (strictMono_ofShortExact f g hf hg hfg FL.submod FN.submod
    FL.submod_zero FL.submod_last FL.strictMono FN.submod_zero FN.submod_last FN.strictMono).2.1
  strictMono := (strictMono_ofShortExact f g hf hg hfg FL.submod FN.submod
    FL.submod_zero FL.submod_last FL.strictMono FN.submod_zero FN.submod_last FN.strictMono).2.2
  support := suppOfShortExact FL.support FN.support
  indexType := extIdxOfShortExact FL.indexType FN.indexType
  stepIso k := by
    classical
    by_cases hk : (k : ℕ) < FL.length
    · obtain ⟨h0, h1⟩ := stepEq_ofShortExact_left f g FL.submod FN.submod hk
      let j : Fin FL.length := Fin.castLT k hk
      obtain ⟨φ⟩ := FL.stepIso j
      let eq1 := Submodule.subquotientEquivOfEq _ _ _ _ h0 h1
      let eq2 := LinearMap.mapSubquotientEquivOfInjective f hf
        (FL.submod j.castSucc) (FL.submod j.succ)
      let eBase := eq1.trans (eq2.trans φ)
      have hS : suppOfShortExact FL.support FN.support k = FL.support j := by
        simp [suppOfShortExact, hk, j, Fin.castLT]
      have hI : extIdxOfShortExact FL.indexType FN.indexType k = FL.indexType j := by
        simp [extIdxOfShortExact, hk, j, Fin.castLT]
      refine ⟨?_⟩
      rw [hS, hI]
      exact eBase
    · obtain ⟨h0, h1⟩ := stepEq_ofShortExact_right f g hfg FL.submod FN.submod
        FL.submod_last FN.submod_zero hk
      let j : Fin FN.length := ⟨k - FL.length, by omega⟩
      obtain ⟨φ⟩ := FN.stepIso j
      let eq1 := Submodule.subquotientEquivOfEq _ _ _ _ h0 h1
      let eq2 := LinearMap.comapSubquotientEquivOfSurjective g hg
        (FN.submod j.castSucc) (FN.submod j.succ)
      let eBase := eq1.trans (eq2.trans φ)
      have hS : suppOfShortExact FL.support FN.support k = FN.support j := by
        simp [suppOfShortExact, hk, j]
      have hI : extIdxOfShortExact FL.indexType FN.indexType k = FN.indexType j := by
        simp [extIdxOfShortExact, hk, j]
      refine ⟨?_⟩
      rw [hS, hI]
      exact eBase

@[simp]
lemma ExtendedDeltaFiltration.ofShortExact_cardinality {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (FL : ExtendedDeltaFiltration H L) (FN : ExtendedDeltaFiltration H N) (ω : Ω) :
    (FL.ofShortExact H f g hf hg hfg FN).cardinality H ω =
      FL.cardinality H ω + FN.cardinality H ω := by
  classical
  have h1 : (FL.ofShortExact H f g hf hg hfg FN).cardinality H ω =
      ∑ i : Fin (FL.length + FN.length),
        if ω ∈ suppOfShortExact FL.support FN.support i then
          Cardinal.mk (extIdxOfShortExact FL.indexType FN.indexType i ω) else 0 := rfl
  rw [h1]
  let e : Fin (FL.length + FN.length) ≃ Fin FL.length ⊕ Fin FN.length := finSumFinEquiv.symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : ((e.symm (Sum.inl i) : Fin (FL.length + FN.length)) : ℕ) < FL.length := by
      simp [e]
    have hS : suppOfShortExact FL.support FN.support (e.symm (Sum.inl i)) = FL.support i := by
      simp only [suppOfShortExact, hlt, ↓reduceDIte]
      rfl
    have hI : extIdxOfShortExact FL.indexType FN.indexType (e.symm (Sum.inl i)) =
        FL.indexType i := by
      simp only [extIdxOfShortExact, hlt, ↓reduceDIte]
      rfl
    rw [hS, hI]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : ¬ ((e.symm (Sum.inr j) : Fin (FL.length + FN.length)) : ℕ) < FL.length := by
      simp [e]
    have hidx : (⟨((e.symm (Sum.inr j) : Fin (FL.length + FN.length)) : ℕ) - FL.length,
        by simp [e]⟩ : Fin FN.length) = j := by
      ext; simp [e]
    have hS : suppOfShortExact FL.support FN.support (e.symm (Sum.inr j)) = FN.support j := by
      simp only [suppOfShortExact, hlt, ↓reduceDIte, hidx]
    have hI : extIdxOfShortExact FL.indexType FN.indexType (e.symm (Sum.inr j)) =
        FN.indexType j := by
      simp only [extIdxOfShortExact, hlt, ↓reduceDIte, hidx]
    rw [hS, hI]

/-- `widetilde{ℱ}(Δ)` is closed under short exact extensions. -/
theorem isExtendedDeltaFiltered_of_shortExact {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hL : IsExtendedDeltaFiltered H L) (hN : IsExtendedDeltaFiltered H N) :
    IsExtendedDeltaFiltered H M := by
  obtain ⟨FL⟩ := hL
  obtain ⟨FN⟩ := hN
  exact ⟨FL.ofShortExact H f g hf hg hfg FN⟩

/-- Concatenate two `SlimExtendedDeltaFiltration`s along a short exact sequence `0 → L → M → N → 0`,
summing `cardinality` at every `ω : Ω`. -/
noncomputable def SlimExtendedDeltaFiltration.ofShortExact {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (SL : SlimExtendedDeltaFiltration H L) (SN : SlimExtendedDeltaFiltration H N) :
    SlimExtendedDeltaFiltration H M where
  length := SL.length + SN.length
  submod k := extSubmodOfShortExact f g SL.submod SN.submod k
  submod_zero := (strictMono_ofShortExact f g hf hg hfg SL.submod SN.submod
    SL.submod_zero SL.submod_last SL.strictMono SN.submod_zero SN.submod_last SN.strictMono).1
  submod_last := (strictMono_ofShortExact f g hf hg hfg SL.submod SN.submod
    SL.submod_zero SL.submod_last SL.strictMono SN.submod_zero SN.submod_last SN.strictMono).2.1
  strictMono := (strictMono_ofShortExact f g hf hg hfg SL.submod SN.submod
    SL.submod_zero SL.submod_last SL.strictMono SN.submod_zero SN.submod_last SN.strictMono).2.2
  label := labelOfShortExact SL.label SN.label
  indexType := idxOfShortExact SL.indexType SN.indexType
  stepIso k := by
    by_cases hk : (k : ℕ) < SL.length
    · obtain ⟨h0, h1⟩ := stepEq_ofShortExact_left f g SL.submod SN.submod hk
      let j : Fin SL.length := Fin.castLT k hk
      obtain ⟨φ⟩ := SL.stepIso j
      let eq1 := Submodule.subquotientEquivOfEq _ _ _ _ h0 h1
      let eq2 := LinearMap.mapSubquotientEquivOfInjective f hf
        (SL.submod j.castSucc) (SL.submod j.succ)
      let eBase := eq1.trans (eq2.trans φ)
      have hS : labelOfShortExact SL.label SN.label k = SL.label j := by
        simp [labelOfShortExact, hk, j, Fin.castLT]
      have hI : idxOfShortExact SL.indexType SN.indexType k = SL.indexType j := by
        simp [idxOfShortExact, hk, j, Fin.castLT]
      refine ⟨?_⟩
      rw [hS, hI]
      exact eBase
    · obtain ⟨h0, h1⟩ := stepEq_ofShortExact_right f g hfg SL.submod SN.submod
        SL.submod_last SN.submod_zero hk
      let j : Fin SN.length := ⟨k - SL.length, by omega⟩
      obtain ⟨φ⟩ := SN.stepIso j
      let eq1 := Submodule.subquotientEquivOfEq _ _ _ _ h0 h1
      let eq2 := LinearMap.comapSubquotientEquivOfSurjective g hg
        (SN.submod j.castSucc) (SN.submod j.succ)
      let eBase := eq1.trans (eq2.trans φ)
      have hS : labelOfShortExact SL.label SN.label k = SN.label j := by
        simp [labelOfShortExact, hk, j]
      have hI : idxOfShortExact SL.indexType SN.indexType k = SN.indexType j := by
        simp [idxOfShortExact, hk, j]
      refine ⟨?_⟩
      rw [hS, hI]
      exact eBase

@[simp]
lemma SlimExtendedDeltaFiltration.ofShortExact_cardinality {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (SL : SlimExtendedDeltaFiltration H L) (SN : SlimExtendedDeltaFiltration H N) (ω : Ω) :
    (SL.ofShortExact H f g hf hg hfg SN).cardinality H ω =
      SL.cardinality H ω + SN.cardinality H ω := by
  classical
  have h1 : (SL.ofShortExact H f g hf hg hfg SN).cardinality H ω =
      ∑ k : Fin (SL.length + SN.length),
        if labelOfShortExact SL.label SN.label k = ω then
          Cardinal.mk (idxOfShortExact SL.indexType SN.indexType k) else 0 := rfl
  rw [h1]
  let e : Fin (SL.length + SN.length) ≃ Fin SL.length ⊕ Fin SN.length := finSumFinEquiv.symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : ((e.symm (Sum.inl i) : Fin (SL.length + SN.length)) : ℕ) < SL.length := by
      simp [e]
    have hS : labelOfShortExact SL.label SN.label (e.symm (Sum.inl i)) = SL.label i := by
      simp only [labelOfShortExact, hlt, ↓reduceDIte]
      rfl
    have hI : idxOfShortExact SL.indexType SN.indexType (e.symm (Sum.inl i)) = SL.indexType i := by
      simp only [idxOfShortExact, hlt, ↓reduceDIte]
      rfl
    rw [hS, hI]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : ¬ ((e.symm (Sum.inr j) : Fin (SL.length + SN.length)) : ℕ) < SL.length := by
      simp [e]
    have hidx : (⟨((e.symm (Sum.inr j) : Fin (SL.length + SN.length)) : ℕ) - SL.length,
        by simp [e]⟩ : Fin SN.length) = j := by
      ext; simp [e]
    have hS : labelOfShortExact SL.label SN.label (e.symm (Sum.inr j)) = SN.label j := by
      simp only [labelOfShortExact, hlt, ↓reduceDIte, hidx]
    have hI : idxOfShortExact SL.indexType SN.indexType (e.symm (Sum.inr j)) =
        SN.indexType j := by
      simp only [idxOfShortExact, hlt, ↓reduceDIte, hidx]
    rw [hS, hI]

private lemma nontrivial_delta (ω : Ω) : Nontrivial (H.Δ ω) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h10 : (1 : Module.End R (H.Δ ω)) = 0 := Subsingleton.elim _ _
  exact one_ne_zero h10

private lemma slimFiltrationOfBlock_exists [DecidableEq Ω] (s : Finset Ω) (I : Ω → Type v)
    (MBlock : Type v) [AddCommGroup MBlock] [Module R MBlock]
    (eBlock : (let _ : DecidableEq Ω := Classical.decEq Ω
      ⨁ ω : s, (I ω →₀ H.Δ ω.1)) ≃ₗ[R] MBlock) :
    ∃ S : SlimExtendedDeltaFiltration H MBlock,
      ∀ ω : Ω, S.cardinality H ω = if ω ∈ s then Cardinal.mk (I ω) else 0 := by
  classical
  let sNe : Finset s := Finset.univ.filter fun ω : s ↦ Nonempty (I ω.1)
  let n : ℕ := sNe.card
  let e : Fin n ≃ sNe := (Finset.equivFinOfCardEq (rfl : sNe.card = n)).symm
  let E : s → Type v := fun ω ↦ I ω.1 →₀ H.Δ ω.1
  let sub0 (k : Fin (n + 1)) : Submodule R (⨁ ω : s, E ω) :=
    ⨆ (j : Fin n) (_ : (j : ℕ) < (k : ℕ)), LinearMap.range (DirectSum.lof R s E (e j).1)
  have hsub_zero : sub0 0 = ⊥ := by
    simp [sub0]
  have hsub_last : sub0 (Fin.last n) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of ω f =>
      by_cases hI : Nonempty (I ω.1)
      · have hmem : ω ∈ sNe := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hI⟩
        let j : Fin n := e.symm ⟨ω, hmem⟩
        have hej : (e j).1 = ω := congrArg Subtype.val (e.apply_symm_apply ⟨ω, hmem⟩)
        refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem j.isLt ?_)
        rw [hej]
        exact ⟨f, DirectSum.lof_eq_of R _ E ω f⟩
      · have hemp : IsEmpty (I ω.1) := not_nonempty_iff.mp hI
        have hf0 : f = 0 := by ext i; exact hemp.elim i
        rw [hf0, map_zero]
        exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hstrict : ∀ k : Fin n, sub0 k.castSucc < sub0 k.succ := by
    intro k
    refine lt_of_le_of_ne (iSup₂_le fun j hj ↦
      le_iSup₂ (f := fun j _ ↦ LinearMap.range (DirectSum.lof R s E (e j).1))
        j (Nat.lt_succ_of_lt hj)) ?_
    intro heq
    have hmem : (e k).1 ∈ sNe := (e k).2
    obtain ⟨idx⟩ := (Finset.mem_filter.mp hmem).2
    have hnt : Nontrivial (H.Δ (e k).1.1) := nontrivial_delta H (e k).1.1
    obtain ⟨d, hd0⟩ := exists_ne (0 : H.Δ (e k).1.1)
    let x : ⨁ ω : s, E ω := DirectSum.lof R s E (e k).1 (Finsupp.single idx d)
    have hxk : x ∈ sub0 k.succ :=
      Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Nat.lt_succ_self _)
        ⟨Finsupp.single idx d, rfl⟩)
    rw [← heq] at hxk
    have hle : sub0 k.castSucc ≤ LinearMap.ker (DirectSum.component R s E (e k).1) := by
      refine iSup₂_le fun j hj ↦ ?_
      rw [LinearMap.range_le_ker_iff]
      ext1; ext f
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.component.of]
      have hne : (e j).1 ≠ (e k).1 := by
        intro h
        have hjk : j = k := e.injective (Subtype.ext h)
        have hj' : (j : ℕ) < (k : ℕ) := by simpa using hj
        omega
      simp [hne]
    have hcomp0 : DirectSum.component R s E (e k).1 x = 0 := hle hxk
    have hcomp : DirectSum.component R s E (e k).1 x = Finsupp.single idx d := by
      simp [x]
    rw [hcomp] at hcomp0
    exact hd0 (by simpa using Finsupp.ext_iff.mp hcomp0 idx)
  let S : SlimExtendedDeltaFiltration H MBlock :=
    { length := n
      submod := fun k ↦ (sub0 k).map eBlock.toLinearMap
      submod_zero := by simp [hsub_zero]
      submod_last := by
        rw [hsub_last, Submodule.map_top, LinearMap.range_eq_top]
        exact eBlock.surjective
      strictMono := fun k ↦
        Submodule.map_strictMono_of_injective eBlock.injective (hstrict k)
      label := fun k ↦ (e k).1.1
      indexType := fun k ↦ I (e k).1.1
      stepIso := fun k ↦ by
        have hsup_eq : sub0 k.castSucc ⊔
            LinearMap.range (DirectSum.lof R s E (e k).1) = sub0 k.succ := by
          refine le_antisymm (sup_le (iSup₂_le fun j hj ↦
            le_iSup₂ (f := fun j _ ↦ LinearMap.range (DirectSum.lof R s E (e j).1))
              j (Nat.lt_succ_of_lt hj))
            (le_iSup₂ (f := fun j _ ↦ LinearMap.range (DirectSum.lof R s E (e j).1))
              k (Nat.lt_succ_self _))) ?_
          refine iSup₂_le fun j hj ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact (le_iSup₂ (f := fun j _ ↦ LinearMap.range (DirectSum.lof R s E (e j).1))
              j hlt).trans le_sup_left
          · obtain rfl : j = k := Fin.ext heq
            exact le_sup_right
        have hdisj : Disjoint (sub0 k.castSucc)
            (LinearMap.range (DirectSum.lof R s E (e k).1)) := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          have hle : sub0 k.castSucc ≤ LinearMap.ker (DirectSum.component R s E (e k).1) := by
            refine iSup₂_le fun j hj ↦ ?_
            rw [LinearMap.range_le_ker_iff]
            ext1; ext f
            simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.component.of]
            have hne : (e j).1 ≠ (e k).1 := fun h ↦ by
              have hjk : j = k := e.injective (Subtype.ext h)
              have hj' : (j : ℕ) < (k : ℕ) := by simpa using hj
              omega
            simp [hne]
          obtain ⟨f, rfl⟩ := hx2
          have hf0 : f = 0 := by simpa using hle hx1
          rw [hf0, map_zero]
        let inc : E (e k).1 →ₗ[R] sub0 k.succ :=
          (DirectSum.lof R s E (e k).1).codRestrict (sub0 k.succ) fun f ↦
            Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Nat.lt_succ_self _) ⟨f, rfl⟩)
        let q : E (e k).1 →ₗ[R]
            ↥(sub0 k.succ) ⧸ Submodule.comap (sub0 k.succ).subtype (sub0 k.castSucc) :=
          (Submodule.comap (sub0 k.succ).subtype (sub0 k.castSucc)).mkQ.comp inc
        have hq_surj : Function.Surjective q := by
          rintro ⟨y, hy⟩
          have hy' : y ∈ sub0 k.castSucc ⊔ LinearMap.range (DirectSum.lof R s E (e k).1) :=
            hsup_eq ▸ hy
          obtain ⟨u, hu, v, ⟨f, rfl⟩, huv⟩ := Submodule.mem_sup.mp hy'
          refine ⟨f, ?_⟩
          simp only [q, LinearMap.comp_apply, Submodule.mkQ_apply, inc]
          have heq : (Submodule.Quotient.mk (inc f) :
              ↥(sub0 k.succ) ⧸ Submodule.comap (sub0 k.succ).subtype (sub0 k.castSucc)) =
              Submodule.Quotient.mk ⟨y, hy⟩ := by
            rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
              Submodule.coe_sub]
            have hsub_eq : DirectSum.lof R s E (e k).1 f - y = -u := by
              rw [← huv]
              abel
            change DirectSum.lof R s E (e k).1 f - y ∈ sub0 k.castSucc
            rw [hsub_eq]
            exact Submodule.neg_mem _ hu
          exact heq
        have hq_inj : Function.Injective q := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro f hf
          simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
            inc, LinearMap.codRestrict_apply] at hf
          have hmem : DirectSum.lof R s E (e k).1 f ∈
              sub0 k.castSucc ⊓ LinearMap.range (DirectSum.lof R s E (e k).1) :=
            ⟨hf, f, rfl⟩
          rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
          have h0 : DirectSum.component R s E (e k).1 (DirectSum.lof R s E (e k).1 f) = 0 := by
            rw [hmem, map_zero]
          simpa using h0
        let eq0 := (LinearEquiv.ofBijective q ⟨hq_inj, hq_surj⟩).symm
        let eq1 := LinearMap.mapSubquotientEquivOfInjective eBlock.toLinearMap eBlock.injective
          (sub0 k.castSucc) (sub0 k.succ)
        exact ⟨eq1.trans eq0⟩ }
  refine ⟨S, fun ω ↦ ?_⟩
  simp only [SlimExtendedDeltaFiltration.cardinality, S]
  by_cases hωs : ω ∈ s
  · by_cases hI : Nonempty (I ω)
    · have hmem : ⟨ω, hωs⟩ ∈ sNe := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
      let k₀ : Fin n := e.symm ⟨⟨ω, hωs⟩, hmem⟩
      have hk₀ : (e k₀).1.1 = ω :=
        congrArg (fun x : sNe ↦ x.1.1) (e.apply_symm_apply ⟨⟨ω, hωs⟩, hmem⟩)
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀, hωs]
      · intro j _ hjk
        have hne : (e j).1.1 ≠ ω := by
          intro h
          apply hjk
          apply e.injective
          exact Subtype.ext (Subtype.ext (h.trans hk₀.symm))
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_univ k₀)).elim
    · have hemp : IsEmpty (I ω) := not_nonempty_iff.mp hI
      have hcard0 : Cardinal.mk (I ω) = 0 := Cardinal.mk_eq_zero _
      simp only [hωs, ↓reduceIte, hcard0]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with heq
      · simp [heq]
      · rfl
  · simp only [hωs, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with heq
    · exfalso; apply hωs; rw [← heq]; exact (e j).1.2
    · rfl

private lemma exists_slim_aux (n : ℕ) : ∀ {M : Type v} [AddCommGroup M] [Module R M]
    (F : ExtendedDeltaFiltration H M), F.length = n →
    ∃ S : SlimExtendedDeltaFiltration H M, ∀ ω : Ω, S.cardinality H ω = F.cardinality H ω := by
  classical
  induction n with
  | zero =>
    intro M _ _ F hlen
    have hbot : (⊥ : Submodule R M) = ⊤ := by
      rw [← F.submod_zero, ← F.submod_last]
      congr 1; ext; simp [hlen]
    have hsub : Subsingleton M := by
      have htop : Subsingleton (⊤ : Submodule R M) := by
        rw [← hbot]
        infer_instance
      exact (Submodule.topEquiv (R := R) (M := M)).symm.subsingleton
    refine ⟨slimExtendedDeltaFiltrationOfSubsingleton H M, fun ω ↦ ?_⟩
    simp [SlimExtendedDeltaFiltration.cardinality, ExtendedDeltaFiltration.cardinality,
      slimExtendedDeltaFiltrationOfSubsingleton, hlen]
  | succ n ih =>
    intro M _ _ F hlen
    let k0 : Fin F.length := ⟨0, by omega⟩
    let M1 := ↥(F.submod k0.succ)
    let Q := M ⧸ F.submod k0.succ
    let f : M1 →ₗ[R] M := (F.submod k0.succ).subtype
    let g : M →ₗ[R] Q := (F.submod k0.succ).mkQ
    have hf : Function.Injective f := Submodule.subtype_injective _
    have hg : Function.Surjective g := Submodule.mkQ_surjective _
    have hfg : LinearMap.range f = LinearMap.ker g := by
      rw [Submodule.range_subtype, Submodule.ker_mkQ]
    let e0_sub : (↥(F.submod k0.succ) ⧸
        Submodule.comap (F.submod k0.succ).subtype (F.submod k0.castSucc)) ≃ₗ[R] M1 := by
      have hcomap : Submodule.comap (F.submod k0.succ).subtype (F.submod k0.castSucc) = ⊥ := by
        have hk0 : k0.castSucc = 0 := rfl
        rw [hk0, F.submod_zero, Submodule.comap_bot, Submodule.ker_subtype]
      exact (Submodule.quotEquivOfEq _ ⊥ hcomap).trans (Submodule.quotEquivOfEqBot _ rfl)
    obtain ⟨φ0⟩ := F.stepIso k0
    obtain ⟨S1, hS1_card⟩ := slimFiltrationOfBlock_exists H (F.support k0) (F.indexType k0) M1
      (φ0.symm.trans e0_sub)
    have hmono : Monotone F.submod := by
      intro a b hab
      induction b using Fin.inductionOn with
      | zero =>
        have : a = 0 := le_bot_iff.mp hab
        subst this; exact le_rfl
      | succ b ihb =>
        rcases hab.lt_or_eq with hlt | rfl
        · exact (ihb (Fin.le_castSucc_iff.mpr hlt)).trans (F.strictMono b).le
        · exact le_rfl
    let FQ : ExtendedDeltaFiltration H Q :=
      { length := n
        submod := fun j ↦ (F.submod ⟨j + 1, by omega⟩).map g
        submod_zero := by
          have h1 : (⟨(0 : Fin (n + 1)) + 1, by omega⟩ : Fin (F.length + 1)) = k0.succ := by
            ext; simp [k0]
          rw [h1, eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          rw [Submodule.mem_bot]
          exact (Submodule.Quotient.mk_eq_zero _).mpr hx
        submod_last := by
          have hlast : (⟨(Fin.last n : Fin (n + 1)) + 1, by omega⟩ : Fin (F.length + 1)) =
              Fin.last F.length := by
            ext; simp [hlen]
          rw [hlast, F.submod_last, Submodule.map_top]
          exact LinearMap.range_eq_top.mpr hg
        strictMono := fun j ↦ by
          have hle : LinearMap.ker g ≤ F.submod ⟨j.castSucc + 1, by omega⟩ := by
            rw [Submodule.ker_mkQ]
            exact hmono (by simp [k0])
          have hle2 : LinearMap.ker g ≤ F.submod ⟨j.succ + 1, by omega⟩ := by
            rw [Submodule.ker_mkQ]
            exact hmono (by simp [k0])
          have hlt : F.submod ⟨j.castSucc + 1, by omega⟩ <
              F.submod ⟨j.succ + 1, by omega⟩ := by
            have h := F.strictMono ⟨j + 1, by omega⟩
            convert h using 2 <;> ext <;> simp [Fin.val_castSucc, Fin.val_succ]
          refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
          have h1 := Submodule.comap_map_eq_self hle
          have h2 := Submodule.comap_map_eq_self hle2
          rw [← h1, heq, h2]
        support := fun j ↦ F.support ⟨j + 1, by omega⟩
        indexType := fun j ↦ F.indexType ⟨j + 1, by omega⟩
        stepIso := fun j ↦ by
          let j' : Fin F.length := ⟨j + 1, by omega⟩
          have hle0 : LinearMap.ker g ≤ F.submod j'.castSucc := by
            rw [Submodule.ker_mkQ]
            exact hmono (by simp [k0, j'])
          have hle1 : LinearMap.ker g ≤ F.submod j'.succ := by
            rw [Submodule.ker_mkQ]
            exact hmono (by simp [k0, j'])
          let A := (F.submod ⟨(j.castSucc : ℕ) + 1, by omega⟩).map g
          let B := (F.submod ⟨(j.succ : ℕ) + 1, by omega⟩).map g
          have hA : A.comap g = F.submod j'.castSucc := by
            have hc := Submodule.comap_map_eq_self hle0
            have hEq : (⟨(j.castSucc : ℕ) + 1, by omega⟩ : Fin (F.length + 1)) = j'.castSucc := by
              ext; simp [j', Fin.val_castSucc]
            dsimp only [A]
            rw [hEq]
            exact hc
          have hB : B.comap g = F.submod j'.succ := by
            have hc := Submodule.comap_map_eq_self hle1
            have hEq : (⟨(j.succ : ℕ) + 1, by omega⟩ : Fin (F.length + 1)) = j'.succ := by
              ext; simp [j', Fin.val_succ]
            dsimp only [B]
            rw [hEq]
            exact hc
          obtain ⟨φ⟩ := F.stepIso j'
          let eq1 := (LinearMap.comapSubquotientEquivOfSurjective g hg A B).symm
          let eq2 := Submodule.subquotientEquivOfEq (A.comap g) (B.comap g)
            (F.submod j'.castSucc) (F.submod j'.succ) hA hB
          exact ⟨eq1.trans (eq2.trans φ)⟩ }
    obtain ⟨SQ, hSQ⟩ := ih FQ rfl
    refine ⟨S1.ofShortExact H f g hf hg hfg SQ, fun ω ↦ ?_⟩
    rw [SlimExtendedDeltaFiltration.ofShortExact_cardinality, hS1_card, hSQ]
    have hFQ_card : FQ.cardinality H ω =
        ∑ j : Fin n, if ω ∈ F.support ⟨j + 1, by omega⟩ then
          Cardinal.mk (F.indexType ⟨j + 1, by omega⟩ ω) else 0 := rfl
    rw [hFQ_card, ExtendedDeltaFiltration.cardinality]
    rw [← Equiv.sum_comp (Fin.castOrderIso hlen.symm).toEquiv, Fin.sum_univ_succ]
    rfl

/-- Every `widetilde{Δ}`-filtration refines to a slim `widetilde{Δ}`-filtration with the exact
same cardinalities `ℓ_ω` for all `ω ∈ Ω`. -/
theorem ExtendedDeltaFiltration.exists_slim {M : Type v} [AddCommGroup M] [Module R M]
    (F : ExtendedDeltaFiltration H M) :
    ∃ S : SlimExtendedDeltaFiltration H M, ∀ ω : Ω, S.cardinality H ω = F.cardinality H ω :=
  exists_slim_aux H F.length F rfl

end FiltrationsRest

end Papers.arxiv_2401_10069

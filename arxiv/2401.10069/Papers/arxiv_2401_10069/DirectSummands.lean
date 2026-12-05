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

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2401_10069.Arrangement
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import PaperLib.RingTheory.KrullSchmidt.CrawleyJonssonWarfield
import PaperLib.RingTheory.KrullSchmidt.InfiniteDirectSum
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.LinearAlgebra.Projection
import TauCeti.RingTheory.Artinian.Subalgebra
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.KrullSchmidt.DirectSum
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Direct Summands of Extended $\Delta$-Filtered Modules

Formalization of the Crawley–Jónsson–Warfield / Azumaya direct-summand multiplicity lemma, trace
submodules and their additivity on direct sums, closure of $\widetilde{\mathcal{F}}(\Delta)$ under
direct summands, and a non-commutative, non-split, infinite-dimensional witness from Section 2 of
*A second note on homological systems* (`arXiv:2401.10069v1`).

## Main declarations

* `Papers.«arxiv-2401.10069».directSumMultiplicity`,
  `Papers.«arxiv-2401.10069».directSum_summand_decomposition`,
  `Papers.«arxiv-2401.10069».directSum_summand_multiplicity_eq_add`,
  `Papers.«arxiv-2401.10069».isCompl_blockDirectSum_split`: direct-summand decomposition and
  multiplicity additivity for direct sums of finitely generated modules with local endomorphism
  rings, together with the block-direct-sum specialization for $\widetilde{\Delta}$-filtrations.
* `Papers.«arxiv-2401.10069».traceSubmodule`,
  `Papers.«arxiv-2401.10069».traceSubmodule_eq_sup_of_isCompl`,
  `Papers.«arxiv-2401.10069».disjoint_traceSubmodule_of_isCompl`,
  `Papers.«arxiv-2401.10069».isCompl_traceSubmodule_of_isCompl`,
  `Papers.«arxiv-2401.10069».OrderedExtendedDeltaFiltration.firstStep_eq_traceSubmodule`: trace
  submodule, additivity under complementary decompositions, and bottom-slice trace identity for
  ordered $\widetilde{\Delta}$-filtrations.
* `Papers.«arxiv-2401.10069».isExtendedDeltaFiltered_of_isCompl`,
  `Papers.«arxiv-2401.10069».isExtendedDeltaFiltered_of_prod`,
  `Papers.«arxiv-2401.10069».isExtendedDeltaFiltered_of_split`,
  `Papers.«arxiv-2401.10069».IsExtendedDeltaFiltered.cardinality_of_isCompl`: closure of
  $\widetilde{\mathcal{F}}(\Delta)$ under direct summands and additivity of $\ell_\omega$ across
  direct-sum splittings.
* `Papers.«arxiv-2401.10069».Tri2Q`, `Papers.«arxiv-2401.10069».Tri2QSimple0`,
  `Papers.«arxiv-2401.10069».Tri2QSimple1`, `Papers.«arxiv-2401.10069».Tri2QProj1`,
  `Papers.«arxiv-2401.10069».tri2QHomologicalSystem`,
  `Papers.«arxiv-2401.10069».tri2QWitnessModule`,
  `Papers.«arxiv-2401.10069».tri2QWitness_closed_summands`: concrete non-commutative
  finite-dimensional $\mathbb{Q}$-algebra witness with nontrivial $\mathrm{Ext}^1(S_1, S_0)$ and
  an infinite-dimensional extended $\Delta$-filtered module splitting into its projective and
  infinitely generated summands.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Lemma `\ref{la_suma}`: `directSumMultiplicity`, `directSum_summand_decomposition`,
    `directSum_summand_multiplicity_eq_add`, `directSum_summand_multiplicity_eq_add_same_univ`,
    `isCompl_blockDirectSum_split`.
  - Trace definition (`{\rm tr}_L(N)`): `traceSubmodule`, `mem_traceSubmodule_iff`,
    `LinearMap.range_le_traceSubmodule`, `traceSubmodule_le_iff`.
  - Corollary `\ref{closed}`: `traceSubmodule_eq_sup_of_isCompl`,
    `disjoint_traceSubmodule_of_isCompl`, `isCompl_traceSubmodule_of_isCompl`,
    `OrderedExtendedDeltaFiltration.firstStep_eq_traceSubmodule`,
    `isExtendedDeltaFiltered_of_isCompl`, `isExtendedDeltaFiltered_of_prod`,
    `isExtendedDeltaFiltered_of_split`, `IsExtendedDeltaFiltered.cardinality_of_isCompl`.
-/

public section

namespace Papers.arxiv_2401_10069

open CategoryTheory CategoryTheory.Abelian DirectSum Cardinal

universe u v w w₁ w₂ y y₁ y₂ z

/-! ### 1. Direct-summand decompositions and multiplicity additivity -/

section DirectSumSummands

/-- The cardinal multiplicity `ℓ_X(G)` of indices `i : ι` with `G i ≃ₗ[R] X` in a direct sum
`⨁ i, G i`. -/
@[expose] noncomputable def directSumMultiplicity {R : Type u} [Ring R] {ι : Type w}
    (G : ι → Type y) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (X : Type z) [AddCommGroup X] [Module R X] : Cardinal.{w} :=
  Cardinal.mk {i : ι // Nonempty (G i ≃ₗ[R] X)}

lemma directSumMultiplicity_def {R : Type u} [Ring R] {ι : Type w}
    (G : ι → Type y) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (X : Type z) [AddCommGroup X] [Module R X] :
    directSumMultiplicity (R := R) G X = Cardinal.mk {i : ι // Nonempty (G i ≃ₗ[R] X)} :=
  rfl

@[simp]
lemma directSumMultiplicity_isEmpty {R : Type u} [Ring R] {ι : Type w} [IsEmpty ι]
    (G : ι → Type y) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (X : Type z) [AddCommGroup X] [Module R X] :
    directSumMultiplicity (R := R) G X = 0 :=
  Cardinal.mk_eq_zero _

lemma directSumMultiplicity_congr_target {R : Type u} [Ring R] {ι : Type w}
    (G : ι → Type y) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    {X Y : Type z} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) :
    directSumMultiplicity (R := R) G X = directSumMultiplicity (R := R) G Y :=
  Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨φ.trans e⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans e.symm⟩⟩)

private noncomputable def linearEquivOfEqIdx {R : Type u} [Ring R] {ι : Type*}
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    {i j : ι} (h : i = j) : G i ≃ₗ[R] G j :=
  h ▸ LinearEquiv.refl R (G i)

lemma directSumMultiplicity_comp_equiv {R : Type u} [Ring R] {ι κ : Type w}
    (G : ι → Type y) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (σ : κ ≃ ι) (X : Type z) [AddCommGroup X] [Module R X] :
    directSumMultiplicity (R := R) (fun k ↦ G (σ k)) X = directSumMultiplicity (R := R) G X :=
  Cardinal.mk_congr
    { toFun := fun k ↦ ⟨σ k.1, k.2⟩
      invFun := fun i ↦ ⟨σ.symm i.1,
        Nonempty.map (fun φ ↦ (linearEquivOfEqIdx G (σ.apply_symm_apply i.1)).trans φ) i.2⟩
      left_inv := fun k ↦ Subtype.ext (σ.symm_apply_apply k.1)
      right_inv := fun i ↦ Subtype.ext (σ.apply_symm_apply i.1) }

private noncomputable def directSumProdEquivSum {R : Type u} [Ring R]
    {ι' : Type w₁} {ι'' : Type w₂} {L' : ι' → Type y₁} {N' : ι'' → Type y₂}
    [∀ j, AddCommGroup (L' j)] [∀ j, Module R (L' j)]
    [∀ t, AddCommGroup (N' t)] [∀ t, Module R (N' t)]
    {S' : ι' ⊕ ι'' → Type (max y₁ y₂)} [∀ p, AddCommGroup (S' p)] [∀ p, Module R (S' p)]
    (eL : ∀ j, L' j ≃ₗ[R] S' (Sum.inl j)) (eR : ∀ t, N' t ≃ₗ[R] S' (Sum.inr t)) :
    ((⨁ j, L' j) × (⨁ t, N' t)) ≃ₗ[R] ⨁ p : ι' ⊕ ι'', S' p := by
  classical
  let toL : (⨁ j, L' j) →ₗ[R] ⨁ p, S' p := DirectSum.toModule R ι' (⨁ p, S' p) fun j ↦
    (DirectSum.lof R (ι' ⊕ ι'') S' (Sum.inl j)).comp (eL j).toLinearMap
  let toR : (⨁ t, N' t) →ₗ[R] ⨁ p, S' p := DirectSum.toModule R ι'' (⨁ p, S' p) fun t ↦
    (DirectSum.lof R (ι' ⊕ ι'') S' (Sum.inr t)).comp (eR t).toLinearMap
  let fromL : (⨁ p, S' p) →ₗ[R] ⨁ j, L' j := DirectSum.toModule R (ι' ⊕ ι'') (⨁ j, L' j) fun
    | Sum.inl j => (DirectSum.lof R ι' L' j).comp (eL j).symm.toLinearMap | Sum.inr _ => 0
  let fromR : (⨁ p, S' p) →ₗ[R] ⨁ t, N' t := DirectSum.toModule R (ι' ⊕ ι'') (⨁ t, N' t) fun
    | Sum.inl _ => 0 | Sum.inr t => (DirectSum.lof R ι'' N' t).comp (eR t).symm.toLinearMap
  refine
    { toFun := fun xy ↦ toL xy.1 + toR xy.2, invFun := fun z ↦ (fromL z, fromR z)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_, right_inv := fun z ↦ ?_
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]; rfl }
  · dsimp only; rw [map_add]
    have h1 : fromL (toL x) = x := by
      induction x using DirectSum.induction_on with
      | zero => simp | of _ _ => rw [← DirectSum.lof_eq_of (R := R)]; simp [toL, fromL]
      | add _ _ ha hb => simp [map_add, ha, hb]
    have h2 : fromL (toR y) = 0 := by
      induction y using DirectSum.induction_on with
      | zero => simp | of _ _ => rw [← DirectSum.lof_eq_of (R := R)]; simp [toR, fromL]
      | add _ _ ha hb => simp [map_add, ha, hb]
    rw [h1, h2, add_zero]
  · dsimp only; rw [map_add]
    have h1 : fromR (toL x) = 0 := by
      induction x using DirectSum.induction_on with
      | zero => simp | of _ _ => rw [← DirectSum.lof_eq_of (R := R)]; simp [toL, fromR]
      | add _ _ ha hb => simp [map_add, ha, hb]
    have h2 : fromR (toR y) = y := by
      induction y using DirectSum.induction_on with
      | zero => simp | of _ _ => rw [← DirectSum.lof_eq_of (R := R)]; simp [toR, fromR]
      | add _ _ ha hb => simp [map_add, ha, hb]
    rw [h1, h2, zero_add]
  · dsimp only
    induction z using DirectSum.induction_on with
    | zero => simp
    | of p _ => rw [← DirectSum.lof_eq_of (R := R)]; cases p <;> simp [toL, toR, fromL, fromR]
    | add _ _ ha hb => simp only [map_add] at ha hb ⊢; rw [add_add_add_comm, ha, hb]

/-- Any complementary direct-sum splitting `IsCompl L N` of `M ≃ₗ[R] ⨁ i : ι, G i`, where each
`G i` is finitely generated with a local endomorphism ring, decomposes `L` and `N` over a subset
`S : Set ι` and its complement `Sᶜ`, preserving all multiplicities `directSumMultiplicity G X`. -/
theorem directSum_summand_decomposition
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type w} {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (hGfin : ∀ i, Module.Finite R (G i))
    (hGloc : ∀ i, IsLocalRing (Module.End R (G i)))
    (eM : M ≃ₗ[R] ⨁ i, G i) {L N : Submodule R M} (hLN : IsCompl L N) :
    ∃ S : Set ι,
      Nonempty (L ≃ₗ[R] ⨁ j : S, G j.1) ∧
      Nonempty (N ≃ₗ[R] ⨁ t : (Sᶜ : Set ι), G t.1) ∧
      ∀ (X : Type z) [AddCommGroup X] [Module R X],
        directSumMultiplicity (R := R) G X =
          directSumMultiplicity (R := R) (fun j : S ↦ G j.1) X +
          directSumMultiplicity (R := R) (fun t : (Sᶜ : Set ι) ↦ G t.1) X := by
  classical
  obtain ⟨S, hL, hN⟩ := Module.crawleyJonssonWarfield_of_finite hGfin hGloc eM hLN
  refine ⟨S, hL, hN, fun X _ _ ↦ ?_⟩
  let eSplit : {i : ι // Nonempty (G i ≃ₗ[R] X)} ≃
      {j : S // Nonempty (G j.1 ≃ₗ[R] X)} ⊕ {t : (Sᶜ : Set ι) // Nonempty (G t.1 ≃ₗ[R] X)} :=
    { toFun := fun ⟨i, hi⟩ ↦ if h : i ∈ S then Sum.inl ⟨⟨i, h⟩, hi⟩ else Sum.inr ⟨⟨i, h⟩, hi⟩
      invFun := fun | Sum.inl j => ⟨j.1.1, j.2⟩ | Sum.inr t => ⟨t.1.1, t.2⟩
      left_inv := fun ⟨i, hi⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨⟨i, h⟩, hi⟩ => by simp [h]
        | Sum.inr ⟨⟨i, h⟩, hi⟩ => by have h' : i ∉ S := h; simp [h'] }
  simpa [directSumMultiplicity] using (Cardinal.mk_congr eSplit).trans (Cardinal.mk_sum _ _)

/-- **Azumaya multiplicity additivity** across arbitrary indecomposable direct-sum decompositions
of complementary summands `L` and `N` of `M ≃ₗ[R] ⨁ i, G i`. -/
theorem directSum_summand_multiplicity_eq_add_of_indecomposable
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type w} {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (hGloc : ∀ i, IsLocalRing (Module.End R (G i)))
    (eM : M ≃ₗ[R] ⨁ i, G i) {L N : Submodule R M} (hLN : IsCompl L N)
    {ι' : Type w₁} {L' : ι' → Type y₁} [∀ j, AddCommGroup (L' j)] [∀ j, Module R (L' j)]
    (hL'ind : ∀ j, TauCeti.IsIndecomposableModule R (L' j))
    (eL : L ≃ₗ[R] ⨁ j : ι', L' j)
    {ι'' : Type w₂} {N' : ι'' → Type y₂} [∀ t, AddCommGroup (N' t)] [∀ t, Module R (N' t)]
    (hN'ind : ∀ t, TauCeti.IsIndecomposableModule R (N' t))
    (eN : N ≃ₗ[R] ⨁ t : ι'', N' t)
    (X : Type z) [AddCommGroup X] [Module R X] :
    Cardinal.lift.{max w₁ w₂, w} (directSumMultiplicity (R := R) G X) =
      Cardinal.lift.{max w w₂, w₁} (directSumMultiplicity (R := R) L' X) +
      Cardinal.lift.{max w w₁, w₂} (directSumMultiplicity (R := R) N' X) := by
  let S' : ι' ⊕ ι'' → Type (max y₁ y₂) := fun
    | Sum.inl j => ULift.{y₂, y₁} (L' j)
    | Sum.inr t => ULift.{y₁, y₂} (N' t)
  let _ : ∀ p, AddCommGroup (S' p) := fun | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance
  let _ : ∀ p, Module R (S' p) := fun | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance
  let eSum : (⨁ i : ι, G i) ≃ₗ[R] ⨁ p : ι' ⊕ ι'', S' p :=
    eM.symm.trans ((Submodule.prodEquivOfIsCompl L N hLN).symm.trans
      ((eL.prodCongr eN).trans (directSumProdEquivSum
        (fun j ↦ (ULift.moduleEquiv : ULift.{y₂, y₁} (L' j) ≃ₗ[R] L' j).symm)
        (fun t ↦ (ULift.moduleEquiv : ULift.{y₁, y₂} (N' t) ≃ₗ[R] N' t).symm))))
  have hS'ind : ∀ p : ι' ⊕ ι'', TauCeti.IsIndecomposableModule R (S' p) := fun
    | Sum.inl j => (hL'ind j).of_linearEquiv (ULift.moduleEquiv.symm : L' j ≃ₗ[R] S' (Sum.inl j))
    | Sum.inr t => (hN'ind t).of_linearEquiv (ULift.moduleEquiv.symm : N' t ≃ₗ[R] S' (Sum.inr t))
  have hcard := Module.cardinal_lift_eq_of_infinite_directSum eSum hGloc hS'ind X
  let eFib : {p : ι' ⊕ ι'' // Nonempty (S' p ≃ₗ[R] X)} ≃
      {j : ι' // Nonempty (L' j ≃ₗ[R] X)} ⊕ {t : ι'' // Nonempty (N' t ≃ₗ[R] X)} :=
    { toFun := fun
        | ⟨Sum.inl j, h⟩ => Sum.inl ⟨j, ⟨ULift.moduleEquiv.symm.trans h.some⟩⟩
        | ⟨Sum.inr t, h⟩ => Sum.inr ⟨t, ⟨ULift.moduleEquiv.symm.trans h.some⟩⟩
      invFun := fun
        | Sum.inl ⟨j, h⟩ => ⟨Sum.inl j, ⟨ULift.moduleEquiv.trans h.some⟩⟩
        | Sum.inr ⟨t, h⟩ => ⟨Sum.inr t, ⟨ULift.moduleEquiv.trans h.some⟩⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  have hmk : Cardinal.mk {p : ι' ⊕ ι'' // Nonempty (S' p ≃ₗ[R] X)} =
      Cardinal.lift.{w₂, w₁} (directSumMultiplicity (R := R) L' X) +
      Cardinal.lift.{w₁, w₂} (directSumMultiplicity (R := R) N' X) := by
    simpa [directSumMultiplicity] using (Cardinal.mk_congr eFib).trans (Cardinal.mk_sum _ _)
  rw [directSumMultiplicity, hcard, hmk, Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_lift]

/-- **Azumaya multiplicity additivity** when complementary direct summands `L` and `N` of
`M ≃ₗ[R] ⨁ i, G i` admit direct-sum decompositions whose summands match terms of `G`. -/
theorem directSum_summand_multiplicity_eq_add
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type w} {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (hGloc : ∀ i, IsLocalRing (Module.End R (G i)))
    (eM : M ≃ₗ[R] ⨁ i, G i) {L N : Submodule R M} (hLN : IsCompl L N)
    {ι' : Type w₁} {L' : ι' → Type y₁} [∀ j, AddCommGroup (L' j)] [∀ j, Module R (L' j)]
    (eL : L ≃ₗ[R] ⨁ j : ι', L' j) (iL : ι' → ι) (hL : ∀ j, Nonempty (L' j ≃ₗ[R] G (iL j)))
    {ι'' : Type w₂} {N' : ι'' → Type y₂} [∀ t, AddCommGroup (N' t)] [∀ t, Module R (N' t)]
    (eN : N ≃ₗ[R] ⨁ t : ι'', N' t) (iN : ι'' → ι) (hN : ∀ t, Nonempty (N' t ≃ₗ[R] G (iN t)))
    (X : Type z) [AddCommGroup X] [Module R X] :
    Cardinal.lift.{max w₁ w₂, w} (directSumMultiplicity (R := R) G X) =
      Cardinal.lift.{max w w₂, w₁} (directSumMultiplicity (R := R) L' X) +
      Cardinal.lift.{max w w₁, w₂} (directSumMultiplicity (R := R) N' X) :=
  directSum_summand_multiplicity_eq_add_of_indecomposable hGloc eM hLN
    (fun j ↦ have := hGloc (iL j)
      TauCeti.isIndecomposableModule_of_isLocalRing_end.of_linearEquiv (hL j).some.symm)
    eL
    (fun t ↦ have := hGloc (iN t)
      TauCeti.isIndecomposableModule_of_isLocalRing_end.of_linearEquiv (hN t).some.symm)
    eN X

/-- Same-universe specialization of `directSum_summand_multiplicity_eq_add`. -/
theorem directSum_summand_multiplicity_eq_add_same_univ
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {ι ι' ι'' : Type w} {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (hGloc : ∀ i, IsLocalRing (Module.End R (G i)))
    (eM : M ≃ₗ[R] ⨁ i, G i) {L N : Submodule R M} (hLN : IsCompl L N)
    {L' : ι' → Type y₁} [∀ j, AddCommGroup (L' j)] [∀ j, Module R (L' j)]
    (eL : L ≃ₗ[R] ⨁ j : ι', L' j) (iL : ι' → ι) (hL : ∀ j, Nonempty (L' j ≃ₗ[R] G (iL j)))
    {N' : ι'' → Type y₂} [∀ t, AddCommGroup (N' t)] [∀ t, Module R (N' t)]
    (eN : N ≃ₗ[R] ⨁ t : ι'', N' t) (iN : ι'' → ι) (hN : ∀ t, Nonempty (N' t ≃ₗ[R] G (iN t)))
    (X : Type z) [AddCommGroup X] [Module R X] :
    directSumMultiplicity (R := R) G X =
      directSumMultiplicity (R := R) L' X + directSumMultiplicity (R := R) N' X := by
  simpa only [Cardinal.lift_id] using
    directSum_summand_multiplicity_eq_add hGloc eM hLN eL iL hL eN iN hN X

private lemma nontrivial_delta' {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω) (ω : Ω) : Nontrivial (H.Δ ω) :=
  have := H.localEnd ω
  TauCeti.nontrivial_of_nontrivial_end (R := R)

private lemma extendedFiltration_cardinality_eq_sum
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω) {M : Type v} [AddCommGroup M] [Module R M]
    (F : ExtendedDeltaFiltration H M) (ω : Ω) :
    F.cardinality H ω = ∑ k : Fin F.length,
      (let _ := Classical.propDecidable;
        if ω ∈ F.support k then Cardinal.mk (F.indexType k ω) else 0) := by
  classical
  change (∑ k : Fin F.length,
    if ω ∈ F.support k then Cardinal.mk (F.indexType k ω) else 0) = _
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ by congr 1

/-- Any module `U : Type v` linearly equivalent to a finite-support block direct sum
`⨁ ω : s, (J ω →₀ H.Δ ω.1)` lies in `widetilde{ℱ}(Δ)` (with a 0-step or 1-step filtration) and
has filtration multiplicities given by `J`. -/
theorem isExtendedDeltaFiltered_of_equiv_blockDirectSum
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {U : Type v} [AddCommGroup U] [Module R U] (s : Finset Ω) (J : Ω → Type v)
    (eU : U ≃ₗ[R] let _ : DecidableEq Ω := Classical.decEq Ω
      ⨁ ω : s, (J ω →₀ H.Δ ω.1)) :
    IsExtendedDeltaFiltered H U ∧
      ∀ (hU : IsExtendedDeltaFiltered H U) (ω : Ω),
        hU.cardinality H ω =
          (let _ := Classical.propDecidable; if ω ∈ s then Cardinal.mk (J ω) else 0) := by
  classical
  rcases subsingleton_or_nontrivial U with _ | _
  · refine ⟨isExtendedDeltaFiltered_zero H U, fun hU' ω ↦ ?_⟩
    rw [IsExtendedDeltaFiltered.cardinality_of_subsingleton]
    split_ifs with hω
    · refine (Cardinal.mk_eq_zero_iff.mpr ⟨fun j ↦ ?_⟩).symm
      have := nontrivial_delta' H ω
      obtain ⟨d, hd0⟩ := exists_ne (0 : H.Δ ω)
      let x : ⨁ ω' : s, (J ω'.1 →₀ H.Δ ω'.1) :=
        DirectSum.lof R s (fun ω' ↦ J ω'.1 →₀ H.Δ ω'.1) ⟨ω, hω⟩ (Finsupp.single j d)
      have hx0 : x = 0 := eU.symm.injective (Subsingleton.elim _ _)
      have hcomp := congrArg (DirectSum.component R s (fun ω' ↦ J ω'.1 →₀ H.Δ ω'.1) ⟨ω, hω⟩) hx0
      simp only [x, DirectSum.component.of, ↓reduceDIte, map_zero] at hcomp
      exact hd0 (by simpa using Finsupp.ext_iff.mp hcomp j)
    · rfl
  · have hcom : Submodule.comap (⊤ : Submodule R U).subtype (⊥ : Submodule R U) = ⊥ := by
      rw [Submodule.comap_bot, Submodule.ker_subtype]
    let eStep : (↥(⊤ : Submodule R U) ⧸
        Submodule.comap (⊤ : Submodule R U).subtype (⊥ : Submodule R U)) ≃ₗ[R]
        let _ : DecidableEq Ω := Classical.decEq Ω
        ⨁ ω : s, (J ω →₀ H.Δ ω.1) :=
      ((Submodule.quotEquivOfEq _ ⊥ hcom).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
        (Submodule.topEquiv.trans eU)
    let F : ExtendedDeltaFiltration H U :=
      { length := 1, submod := ![⊥, ⊤], submod_zero := rfl, submod_last := rfl,
        strictMono := fun k ↦ by fin_cases k; exact bot_lt_top,
        support := fun _ ↦ s, indexType := fun _ ↦ J,
        stepIso := fun k ↦ by fin_cases k; exact ⟨eStep⟩ }
    refine ⟨⟨F⟩, fun hU' ω ↦ ?_⟩
    rw [IsExtendedDeltaFiltered.cardinality_eq H hU' F ω, extendedFiltration_cardinality_eq_sum]
    simp [F]

private noncomputable def blockFlattenEquiv {R : Type u} [Ring R] {Ω : Type w}
    (Δ : Ω → Type v) [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    (s : Finset Ω) (I : Ω → Type v) :
    (⨁ ω : s, (I ω.1 →₀ Δ ω.1)) ≃ₗ[R]
      ⨁ p : (Σ a : Fin s.card, I ((Finset.equivFin s).symm a).1),
        Δ ((Finset.equivFin s).symm p.1).1 := by
  classical
  let eFin := Finset.equivFin s
  exact (DirectSum.lequivCongrLeft R eFin).trans <|
    (directSumCongrLinearEquiv fun a ↦
      finsuppLEquivDirectSum R (Δ (eFin.symm a).1) _).trans
      (DirectSum.sigmaLcurryEquiv R).symm

private noncomputable def blockSubsetDegroupEquiv {R : Type u} [Ring R] {Ω : Type w}
    [DecidableEq Ω] (Δ : Ω → Type v) [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    (s : Finset Ω) (I : Ω → Type v)
    (T : Set (Σ a : Fin s.card, I ((Finset.equivFin s).symm a).1)) :
    (⨁ p : T, Δ ((Finset.equivFin s).symm p.1.1).1) ≃ₗ[R]
      ⨁ ω : s, ({p : T // ((Finset.equivFin s).symm p.1.1).1 = ω.1} →₀ Δ ω.1) := by
  classical
  let eFin := Finset.equivFin s
  let J : Ω → Type v := fun ω ↦ {p : T // (eFin.symm p.1.1).1 = ω}
  let eT : T ≃ Σ ω : s, J ω.1 :=
    { toFun := fun p ↦ ⟨eFin.symm p.1.1, ⟨p, rfl⟩⟩
      invFun := fun q ↦ q.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨ω, p, hp⟩ ↦ by
        have hω : eFin.symm p.1.1 = ω := Subtype.ext hp; cases hω; rfl }
  let step1 : (⨁ p : T, Δ ((eFin.symm p.1.1).1)) ≃ₗ[R]
      ⨁ q : (Σ ω : s, J ω.1), Δ ((eFin.symm (eT.symm q).1.1).1) :=
    DirectSum.lequivCongrLeft R eT
  let step2 : (⨁ q : (Σ ω : s, J ω.1), Δ ((eFin.symm (eT.symm q).1.1).1)) ≃ₗ[R]
      ⨁ q : (Σ ω : s, J ω.1), Δ q.1.1 :=
    directSumCongrLinearEquiv fun q : (Σ ω : s, J ω.1) ↦
      linearEquivOfEqIdx (R := R) Δ (q.2.2 : (eFin.symm (eT.symm q).1.1).1 = q.1.1)
  let step3 : (⨁ q : (Σ ω : s, J ω.1), Δ q.1.1) ≃ₗ[R] ⨁ ω : s, ⨁ _ : J ω.1, Δ ω.1 :=
    DirectSum.sigmaLcurryEquiv R (δ := fun (ω : s) (_ : J ω.1) ↦ Δ ω.1)
  let step4 : (⨁ ω : s, ⨁ _ : J ω.1, Δ ω.1) ≃ₗ[R] ⨁ ω : s, (J ω.1 →₀ Δ ω.1) :=
    directSumCongrLinearEquiv fun ω ↦ (finsuppLEquivDirectSum R (Δ ω.1) (J ω.1)).symm
  exact step1.trans (step2.trans (step3.trans step4))

/-- Splitting a complementary pair `IsCompl L N` inside a block direct sum
`M ≃ₗ[R] ⨁ ω : s, (I ω →₀ H.Δ ω.1)`: both `L` and `N` are extended `Δ`-filtered and the
block multiplicities add. -/
theorem isCompl_blockDirectSum_split
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {M : Type v} [AddCommGroup M] [Module R M]
    (s : Finset Ω) (I : Ω → Type v)
    (eM : M ≃ₗ[R] let _ : DecidableEq Ω := Classical.decEq Ω
      ⨁ ω : s, (I ω →₀ H.Δ ω.1))
    {L N : Submodule R M} (hLN : IsCompl L N) :
    IsExtendedDeltaFiltered H L ∧ IsExtendedDeltaFiltered H N ∧
      ∀ (hL : IsExtendedDeltaFiltered H L) (hN : IsExtendedDeltaFiltered H N) (ω : Ω),
        (let _ := Classical.propDecidable; if ω ∈ s then Cardinal.mk (I ω) else 0) =
          hL.cardinality H ω + hN.cardinality H ω := by
  classical
  let eFin := Finset.equivFin s
  let ι : Type v := Σ a : Fin s.card, I (eFin.symm a).1
  let G : ι → Type v := fun p ↦ H.Δ (eFin.symm p.1).1
  let eFlat : M ≃ₗ[R] ⨁ p : ι, G p := eM.trans (blockFlattenEquiv H.Δ s I)
  have hGfin : ∀ p : ι, Module.Finite R (G p) := fun p ↦
    have := H.finitePresentation (eFin.symm p.1).1
    inferInstance
  have hGloc : ∀ p : ι, IsLocalRing (Module.End R (G p)) := fun p ↦ H.localEnd _
  obtain ⟨S, ⟨eL_S⟩, ⟨eN_Sc⟩, _⟩ :=
    directSum_summand_decomposition.{u, v, v, v, v} hGfin hGloc eFlat hLN
  let IL : Ω → Type v := fun ω ↦ {p : S // (eFin.symm p.1.1).1 = ω}
  let IN : Ω → Type v := fun ω ↦ {p : (Sᶜ : Set ι) // (eFin.symm p.1.1).1 = ω}
  obtain ⟨hL, _⟩ := isExtendedDeltaFiltered_of_equiv_blockDirectSum H s IL
    (eL_S.trans (blockSubsetDegroupEquiv H.Δ s I S))
  obtain ⟨hN, _⟩ := isExtendedDeltaFiltered_of_equiv_blockDirectSum H s IN
    (eN_Sc.trans (blockSubsetDegroupEquiv H.Δ s I Sᶜ))
  obtain ⟨hM, hM_card⟩ := isExtendedDeltaFiltered_of_equiv_blockDirectSum H s I eM
  refine ⟨hL, hN, fun hL' hN' ω ↦ ?_⟩
  rw [← hM_card hM ω]
  exact IsExtendedDeltaFiltered.cardinality_of_shortExact H L.subtype (N.projectionOnto L hLN.symm)
    L.injective_subtype (N.projectionOnto_surjective hLN.symm)
    (by rw [Submodule.range_subtype, Submodule.ker_projectionOnto]) hL' hM hN' ω

end DirectSumSummands

/-! ### 2. Trace submodules and bottom-slice trace identity -/

section TraceSubmodule

/-- The trace `tr_L(N)` of an `R`-module `L` in `N`: the supremum (sum) of all ranges of
`R`-linear maps `L →ₗ[R] N`. -/
@[expose] def traceSubmodule {R : Type u} [Ring R] (L : Type*) (N : Type*)
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] : Submodule R N :=
  ⨆ f : L →ₗ[R] N, LinearMap.range f

lemma traceSubmodule_def {R : Type u} [Ring R] (L : Type*) (N : Type*)
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] :
    traceSubmodule (R := R) L N = ⨆ f : L →ₗ[R] N, LinearMap.range f :=
  rfl

lemma LinearMap.range_le_traceSubmodule {R : Type u} [Ring R] {L N : Type*}
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] (f : L →ₗ[R] N) :
    LinearMap.range f ≤ traceSubmodule (R := R) L N :=
  le_iSup (fun g : L →ₗ[R] N ↦ LinearMap.range g) f

lemma LinearMap.apply_mem_traceSubmodule {R : Type u} [Ring R] {L N : Type*}
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] (f : L →ₗ[R] N) (x : L) :
    f x ∈ traceSubmodule (R := R) L N :=
  LinearMap.range_le_traceSubmodule f ⟨x, rfl⟩

lemma traceSubmodule_le_iff {R : Type u} [Ring R] {L N : Type*}
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] {P : Submodule R N} :
    traceSubmodule (R := R) L N ≤ P ↔ ∀ f : L →ₗ[R] N, LinearMap.range f ≤ P :=
  iSup_le_iff

/-- An element lies in `traceSubmodule L N` iff it is a finite sum of images under `R`-linear maps
`L →ₗ[R] N`. -/
theorem mem_traceSubmodule_iff {R : Type u} [Ring R] {L N : Type*}
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] (x : N) :
    x ∈ traceSubmodule (R := R) L N ↔
      ∃ (n : ℕ) (f : Fin n → (L →ₗ[R] N)) (v : Fin n → L), x = ∑ i, f i (v i) := by
  constructor
  · intro hx
    rw [traceSubmodule_def] at hx
    induction hx using Submodule.iSup_induction' with
    | mem f _ hy => obtain ⟨v, rfl⟩ := hy; exact ⟨1, fun _ ↦ f, fun _ ↦ v, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨n₁, f₁, v₁, rfl⟩ := ih₁
      obtain ⟨n₂, f₂, v₂, rfl⟩ := ih₂
      refine ⟨n₁ + n₂, Fin.append f₁ f₂, Fin.append v₁ v₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · simp [Fin.append_left]
      · simp [Fin.append_right]
  · rintro ⟨n, f, v, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ LinearMap.apply_mem_traceSubmodule (f i) (v i)

/-- Additivity of the trace submodule over complementary direct summands `IsCompl L N` of `M`. -/
theorem traceSubmodule_eq_sup_of_isCompl {R : Type u} [Ring R] {K M : Type*}
    [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
    {L N : Submodule R M} (hLN : IsCompl L N) :
    traceSubmodule (R := R) K M =
      (traceSubmodule (R := R) K L).map L.subtype ⊔
      (traceSubmodule (R := R) K N).map N.subtype := by
  refine le_antisymm ?_ ?_
  · rw [traceSubmodule_le_iff]
    rintro f _ ⟨x, rfl⟩
    let pL : M →ₗ[R] L := L.projectionOnto N hLN
    let pN : M →ₗ[R] N := N.projectionOnto L hLN.symm
    have hsum : L.subtype (pL (f x)) + N.subtype (pN (f x)) = f x :=
      LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hLN) (f x)
    rw [← hsum]
    exact Submodule.add_mem_sup
      ⟨pL (f x), LinearMap.apply_mem_traceSubmodule (pL.comp f) x, rfl⟩
      ⟨pN (f x), LinearMap.apply_mem_traceSubmodule (pN.comp f) x, rfl⟩
  · refine sup_le ?_ ?_ <;> rw [Submodule.map_le_iff_le_comap, traceSubmodule_le_iff]
    · rintro f _ ⟨x, rfl⟩; exact LinearMap.apply_mem_traceSubmodule (L.subtype.comp f) x
    · rintro f _ ⟨x, rfl⟩; exact LinearMap.apply_mem_traceSubmodule (N.subtype.comp f) x

/-- The trace images from complementary summands `L` and `N` are disjoint in `M`. -/
theorem disjoint_traceSubmodule_of_isCompl {R : Type u} [Ring R] {K M : Type*}
    [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
    {L N : Submodule R M} (hLN : IsCompl L N) :
    Disjoint ((traceSubmodule (R := R) K L).map L.subtype)
      ((traceSubmodule (R := R) K N).map N.subtype) :=
  hLN.disjoint.mono (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _)

/-- Complementary splitting of `traceSubmodule K M` induced by `IsCompl L N` inside `M`. -/
theorem isCompl_traceSubmodule_of_isCompl {R : Type u} [Ring R] {K M : Type*}
    [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
    {L N : Submodule R M} (hLN : IsCompl L N) :
    IsCompl
      (Submodule.comap (traceSubmodule (R := R) K M).subtype
        ((traceSubmodule (R := R) K L).map L.subtype))
      (Submodule.comap (traceSubmodule (R := R) K M).subtype
        ((traceSubmodule (R := R) K N).map N.subtype)) := by
  have hsup := traceSubmodule_eq_sup_of_isCompl (K := K) hLN
  have hdisj := disjoint_traceSubmodule_of_isCompl (K := K) hLN
  refine ⟨Submodule.disjoint_def.mpr fun z hzL hzN ↦
      Subtype.ext (Submodule.disjoint_def.mp hdisj z.1 hzL hzN),
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ ?_)⟩
  have hz : (z : M) ∈ (traceSubmodule (R := R) K L).map L.subtype ⊔
      (traceSubmodule (R := R) K N).map N.subtype := hsup ▸ z.2
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz
  have haM : a ∈ traceSubmodule (R := R) K M := hsup.symm ▸ Submodule.mem_sup_left ha
  have hbM : b ∈ traceSubmodule (R := R) K M := hsup.symm ▸ Submodule.mem_sup_right hb
  exact Submodule.mem_sup.mpr ⟨⟨a, haM⟩, ha, ⟨b, hbM⟩, hb, Subtype.ext hab⟩

/-- Quotient isomorphism `(M ⧸ (L₁.map L.subtype ⊔ N₁.map N.subtype)) ≃ₗ[R] (L ⧸ L₁) × (N ⧸ N₁)`
for submodules `L₁ ≤ L` and `N₁ ≤ N` of complementary summands `IsCompl L N` in `M`. -/
noncomputable def quotientEquivProdOfIsCompl {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] {L N : Submodule R M} (hLN : IsCompl L N)
    (L₁ : Submodule R L) (N₁ : Submodule R N) :
    (M ⧸ (L₁.map L.subtype ⊔ N₁.map N.subtype)) ≃ₗ[R] (L ⧸ L₁) × (N ⧸ N₁) := by
  let e : M ≃ₗ[R] L × N := (Submodule.prodEquivOfIsCompl L N hLN).symm
  let q : L × N →ₗ[R] (L ⧸ L₁) × (N ⧸ N₁) := L₁.mkQ.prodMap N₁.mkQ
  have hker : LinearMap.ker (q.comp e.toLinearMap) = L₁.map L.subtype ⊔ N₁.map N.subtype := by
    ext m; rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have hLNm : (L.subtype (e m).1 : M) + N.subtype (e m).2 = m := e.symm_apply_apply m
    constructor
    · intro hm
      have h1 : (e m).1 ∈ L₁ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hm)
      have h2 : (e m).2 ∈ N₁ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hm)
      rw [← hLNm]; exact Submodule.add_mem_sup ⟨(e m).1, h1, rfl⟩ ⟨(e m).2, h2, rfl⟩
    · intro hm
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := Submodule.mem_sup.mp hm
      have hdiff : ((a : M) - ((e m).1 : M)) = ((e m).2 : M) - (b : M) := by
        rw [sub_eq_sub_iff_add_eq_add]
        calc (a : M) + (b : M) = m := hab
          _ = ((e m).1 : M) + ((e m).2 : M) := hLNm.symm
          _ = ((e m).2 : M) + ((e m).1 : M) := add_comm _ _
      have ha0 : (a : M) - ((e m).1 : M) = 0 := Submodule.disjoint_def.mp hLN.disjoint _
        (L.sub_mem a.2 (e m).1.2) (hdiff ▸ N.sub_mem (e m).2.2 b.2)
      have he1 : (e m).1 = a := Subtype.ext (sub_eq_zero.mp ha0).symm
      have he2 : (e m).2 = b := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans ha0))
      change (L₁.mkQ (e m).1, N₁.mkQ (e m).2) = 0; rw [he1, he2]
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero L₁).mpr ha)
        ((Submodule.Quotient.mk_eq_zero N₁).mpr hb)
  have hsurj : Function.Surjective (q.comp e.toLinearMap) :=
    (L₁.mkQ_surjective.prodMap N₁.mkQ_surjective).comp e.surjective
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective _ hsurj)

/-- Bottom-slice trace identity: for any ordered `widetilde{Δ}`-filtration `W` of positive length,
`W.submod 1 = traceSubmodule (W.submod 1) M`. -/
theorem OrderedExtendedDeltaFiltration.firstStep_eq_traceSubmodule
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length) :
    W.submod ⟨1, by omega⟩ = traceSubmodule (R := R) ↥(W.submod ⟨1, by omega⟩) M := by
  let W₁ := W.submod ⟨1, by omega⟩
  refine le_antisymm ?_
    (traceSubmodule_le_iff.mpr fun f ↦ W.range_le_first_self H hr_lin hr_ext hW f)
  have h := LinearMap.range_le_traceSubmodule (R := R) W₁.subtype
  rwa [Submodule.range_subtype] at h

end TraceSubmodule

/-! ### 3. Closure under direct summands -/

section DirectSummandClosure

/-- Transport an `OrderedExtendedDeltaFiltration` along an `R`-linear equivalence. -/
@[expose] noncomputable def OrderedExtendedDeltaFiltration.ofLinearEquiv
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (W : OrderedExtendedDeltaFiltration H r M) :
    OrderedExtendedDeltaFiltration H r N where
  length := W.length
  submod k := (W.submod k).map e.toLinearMap
  submod_zero := by simp [W.submod_zero]
  submod_last := by
    rw [W.submod_last, Submodule.map_top]; exact LinearMap.range_eq_top.mpr e.surjective
  strictMono k := Submodule.map_strictMono_of_injective e.injective (W.strictMono k)
  classLabel := W.classLabel
  strictAntiClass := W.strictAntiClass
  support := W.support
  support_nonempty := W.support_nonempty
  support_class := W.support_class
  indexType := W.indexType
  indexType_nonempty := W.indexType_nonempty
  stepIso k := by
    obtain ⟨φ⟩ := W.stepIso k
    exact ⟨(LinearMap.mapSubquotientEquivOfInjective e.toLinearMap e.injective
      (W.submod k.castSucc) (W.submod k.succ)).trans φ⟩

private noncomputable def orderedQuotStepZero {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w}
    [Preorder Ω] (H : HomologicalSystem.{u, v, w} R Ω)
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length) :
    OrderedExtendedDeltaFiltration H r (M ⧸ W.submod ⟨1, by omega⟩) :=
  let K := W.submod ⟨1, by omega⟩
  { length := W.length - 1
    submod k := (W.submod ⟨(k : ℕ) + 1, by omega⟩).map K.mkQ
    submod_zero := by
      have h1 : (⟨((0 : Fin (W.length - 1 + 1)) : ℕ) + 1, by omega⟩ : Fin (W.length + 1)) =
          ⟨1, by omega⟩ := rfl
      rw [h1, eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
    submod_last := by
      have hlast : (⟨((Fin.last (W.length - 1) : Fin (W.length - 1 + 1)) : ℕ) + 1, by omega⟩ :
          Fin (W.length + 1)) = Fin.last W.length := by ext; simp; omega
      rw [hlast, W.submod_last, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr K.mkQ_surjective
    strictMono k := by
      have hle : ∀ i : Fin (W.length - 1 + 1),
          LinearMap.ker K.mkQ ≤ W.submod ⟨(i : ℕ) + 1, by omega⟩ := fun i ↦ by
        rw [Submodule.ker_mkQ]; exact W.monotone_submod (Fin.le_def.mpr (by simp))
      have hlt : W.submod ⟨(k.castSucc : ℕ) + 1, by omega⟩ <
          W.submod ⟨(k.succ : ℕ) + 1, by omega⟩ := by
        have h := W.strictMono ⟨(k : ℕ) + 1, by omega⟩
        convert h using 2 <;> ext <;> simp [Fin.val_castSucc, Fin.val_succ]
      refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
      rw [← Submodule.comap_map_eq_self (hle _), heq, Submodule.comap_map_eq_self (hle _)]
    classLabel k := W.classLabel ⟨(k : ℕ) + 1, by omega⟩
    strictAntiClass i j hij := W.strictAntiClass (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hij]))
    support k := W.support ⟨(k : ℕ) + 1, by omega⟩
    support_nonempty k := W.support_nonempty ⟨(k : ℕ) + 1, by omega⟩
    support_class k := W.support_class ⟨(k : ℕ) + 1, by omega⟩
    indexType k := W.indexType ⟨(k : ℕ) + 1, by omega⟩
    indexType_nonempty k := W.indexType_nonempty ⟨(k : ℕ) + 1, by omega⟩
    stepIso k := by
      let k' : Fin W.length := ⟨(k : ℕ) + 1, by omega⟩
      have hle : ∀ j : Fin (W.length + 1), (1 : ℕ) ≤ j → LinearMap.ker K.mkQ ≤ W.submod j :=
        fun j hj ↦ by rw [Submodule.ker_mkQ]; exact W.monotone_submod (Fin.le_def.mpr hj)
      let A := (W.submod ⟨(k.castSucc : ℕ) + 1, by omega⟩).map K.mkQ
      let B := (W.submod ⟨(k.succ : ℕ) + 1, by omega⟩).map K.mkQ
      have hA : A.comap K.mkQ = W.submod k'.castSucc := by
        have hEq : (⟨(k.castSucc : ℕ) + 1, by omega⟩ : Fin (W.length + 1)) = k'.castSucc := by
          ext; simp [k', Fin.val_castSucc]
        dsimp only [A]; rw [hEq]; exact Submodule.comap_map_eq_self (hle _ (by simp [k']))
      have hB : B.comap K.mkQ = W.submod k'.succ := by
        have hEq : (⟨(k.succ : ℕ) + 1, by omega⟩ : Fin (W.length + 1)) = k'.succ := by
          ext; simp [k', Fin.val_succ]
        dsimp only [B]; rw [hEq]; exact Submodule.comap_map_eq_self (hle _ (by simp [k']))
      obtain ⟨φ⟩ := W.stepIso k'
      exact ⟨((LinearMap.comapSubquotientEquivOfSurjective K.mkQ K.mkQ_surjective A B).symm.trans
        (Submodule.subquotientEquivOfEq _ _ _ _ hA hB)).trans φ⟩ }

private lemma isCompl_inl_inr {R : Type u} [Ring R] (A B : Type v)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    IsCompl (LinearMap.range (LinearMap.inl R A B)) (LinearMap.range (LinearMap.inr R A B)) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩
  · rintro ⟨x, y⟩ ⟨a, ha⟩ ⟨b, hb⟩
    exact Prod.ext (congrArg Prod.fst hb).symm (congrArg Prod.snd ha).symm
  · rintro ⟨x, y⟩
    simpa using Submodule.add_mem_sup
      (LinearMap.mem_range_self (LinearMap.inl R A B) x)
      (LinearMap.mem_range_self (LinearMap.inr R A B) y)

private lemma isExtendedDeltaFiltered_of_ordered_isCompl
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b) :
    ∀ (n : ℕ) {M : Type v} [AddCommGroup M] [Module R M]
      (W : OrderedExtendedDeltaFiltration H r M),
      W.length = n → ∀ {L N : Submodule R M}, IsCompl L N →
        IsExtendedDeltaFiltered H L ∧ IsExtendedDeltaFiltered H N
  | 0, M, _, _, W, hlen, L, N, _ => by
    have hbot : (⊥ : Submodule R M) = ⊤ := by
      rw [← W.submod_zero, ← W.submod_last]; congr 1; ext; simp [hlen]
    have : Subsingleton (⊤ : Submodule R M) := by rw [← hbot]; infer_instance
    have : Subsingleton M := (Submodule.topEquiv (R := R) (M := M)).symm.subsingleton
    have : Subsingleton L := L.injective_subtype.subsingleton
    have : Subsingleton N := N.injective_subtype.subsingleton
    exact ⟨isExtendedDeltaFiltered_zero H L, isExtendedDeltaFiltered_zero H N⟩
  | n + 1, M, _, _, W, hlen, L, N, hLN => by
    have hW : 0 < W.length := by omega
    let W₁ : Submodule R M := W.submod ⟨1, by omega⟩
    have hW₁_tr : W₁ = traceSubmodule (R := R) ↥W₁ M :=
      W.firstStep_eq_traceSubmodule H hr_lin hr_ext hW
    let L₁ : Submodule R L := traceSubmodule (R := R) ↥W₁ L
    let N₁ : Submodule R N := traceSubmodule (R := R) ↥W₁ N
    have hW₁_sup : W₁ = L₁.map L.subtype ⊔ N₁.map N.subtype :=
      hW₁_tr.trans (traceSubmodule_eq_sup_of_isCompl hLN)
    have hCompl_W₁ : IsCompl (Submodule.comap W₁.subtype (L₁.map L.subtype))
        (Submodule.comap W₁.subtype (N₁.map N.subtype)) :=
      hW₁_tr ▸ isCompl_traceSubmodule_of_isCompl (K := ↥W₁) hLN
    obtain ⟨eW₁⟩ := W.firstStep_equiv hW
    obtain ⟨hL₁_sub, hN₁_sub, _⟩ :=
      isCompl_blockDirectSum_split H (W.support ⟨0, hW⟩) (W.indexType ⟨0, hW⟩) eW₁ hCompl_W₁
    have hL₁_filt : IsExtendedDeltaFiltered H L₁ := isExtendedDeltaFiltered_of_linearEquiv H
      ((Submodule.comapSubtypeEquivOfLe (hW₁_sup ▸ le_sup_left : L₁.map L.subtype ≤ W₁)).trans
        (Submodule.equivMapOfInjective L.subtype L.injective_subtype L₁).symm) hL₁_sub
    have hN₁_filt : IsExtendedDeltaFiltered H N₁ := isExtendedDeltaFiltered_of_linearEquiv H
      ((Submodule.comapSubtypeEquivOfLe (hW₁_sup ▸ le_sup_right : N₁.map N.subtype ≤ W₁)).trans
        (Submodule.equivMapOfInjective N.subtype N.injective_subtype N₁).symm) hN₁_sub
    let eQ : (M ⧸ W₁) ≃ₗ[R] (L ⧸ L₁) × (N ⧸ N₁) :=
      (Submodule.quotEquivOfEq _ _ hW₁_sup).trans (quotientEquivProdOfIsCompl hLN L₁ N₁)
    obtain ⟨hQL_filt, hQN_filt⟩ := isExtendedDeltaFiltered_of_ordered_isCompl H hr_lin hr_ext n
      ((orderedQuotStepZero H W hW).ofLinearEquiv H eQ) (by change W.length - 1 = n; omega)
      (isCompl_inl_inr (L ⧸ L₁) (N ⧸ N₁))
    have hLQ_filt : IsExtendedDeltaFiltered H (L ⧸ L₁) := isExtendedDeltaFiltered_of_linearEquiv H
      (LinearEquiv.ofInjective (LinearMap.inl R (L ⧸ L₁) (N ⧸ N₁)) LinearMap.inl_injective).symm
      hQL_filt
    have hNQ_filt : IsExtendedDeltaFiltered H (N ⧸ N₁) := isExtendedDeltaFiltered_of_linearEquiv H
      (LinearEquiv.ofInjective (LinearMap.inr R (L ⧸ L₁) (N ⧸ N₁)) LinearMap.inr_injective).symm
      hQN_filt
    exact ⟨isExtendedDeltaFiltered_of_shortExact H L₁.subtype L₁.mkQ L₁.injective_subtype
        L₁.mkQ_surjective (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hL₁_filt hLQ_filt,
      isExtendedDeltaFiltered_of_shortExact H N₁.subtype N₁.mkQ N₁.injective_subtype
        N₁.mkQ_surjective (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hN₁_filt hNQ_filt⟩

/-- $\widetilde{\mathcal{F}}(\Delta)$ is closed under internal direct summands: if `M` lies in
$\widetilde{\mathcal{F}}(\Delta)$ and `IsCompl L N` in `M`, then both `L` and `N` lie in
$\widetilde{\mathcal{F}}(\Delta)$. -/
theorem isExtendedDeltaFiltered_of_isCompl
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsExtendedDeltaFiltered H M)
    {L N : Submodule R M} (hLN : IsCompl L N) :
    IsExtendedDeltaFiltered H L ∧ IsExtendedDeltaFiltered H N := by
  obtain ⟨r, hr_lin, hr_ext⟩ := exists_linearOrder_extension (C := Ω)
  obtain ⟨W⟩ := hM.exists_ordered H hr_lin hr_ext
  exact isExtendedDeltaFiltered_of_ordered_isCompl H hr_lin hr_ext W.length W rfl hLN

/-- $\widetilde{\mathcal{F}}(\Delta)$ is closed under binary product factors: if `L × N` lies
in $\widetilde{\mathcal{F}}(\Delta)$, then both `L` and `N` lie in
$\widetilde{\mathcal{F}}(\Delta)$. -/
theorem isExtendedDeltaFiltered_of_prod
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {L N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    (hLN : IsExtendedDeltaFiltered H (L × N)) :
    IsExtendedDeltaFiltered H L ∧ IsExtendedDeltaFiltered H N := by
  obtain ⟨hPL, hPN⟩ := isExtendedDeltaFiltered_of_isCompl H hLN (isCompl_inl_inr L N)
  exact ⟨isExtendedDeltaFiltered_of_linearEquiv H
      (LinearEquiv.ofInjective (LinearMap.inl R L N) LinearMap.inl_injective).symm hPL,
    isExtendedDeltaFiltered_of_linearEquiv H
      (LinearEquiv.ofInjective (LinearMap.inr R L N) LinearMap.inr_injective).symm hPN⟩

/-- $\widetilde{\mathcal{F}}(\Delta)$ is closed under split monomorphisms / retracts. -/
theorem isExtendedDeltaFiltered_of_split
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {M P : Type v} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (hM : IsExtendedDeltaFiltered H M) (f : P →ₗ[R] M) (g : M →ₗ[R] P)
    (hcomp : g.comp f = LinearMap.id) :
    IsExtendedDeltaFiltered H P := by
  have hfinj : Function.Injective f :=
    Function.HasLeftInverse.injective ⟨g, LinearMap.congr_fun hcomp⟩
  have hCompl : IsCompl (LinearMap.range f) (LinearMap.ker g) := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩
    · rintro _ ⟨p, rfl⟩ hm
      have hp : p = 0 := by
        have h := LinearMap.congr_fun hcomp p
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [← h, LinearMap.mem_ker.mp hm]
      rw [hp, map_zero]
    · intro m
      have hmker : m - f (g m) ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub]
        have h := LinearMap.congr_fun hcomp (g m)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [h, sub_self]
      simpa only [add_sub_cancel] using
        Submodule.add_mem_sup (LinearMap.mem_range_self f (g m)) hmker
  exact isExtendedDeltaFiltered_of_linearEquiv H
    (LinearEquiv.ofInjective f hfinj).symm (isExtendedDeltaFiltered_of_isCompl H hM hCompl).1

/-- Additivity of filtration multiplicities across a complementary splitting `IsCompl L N` of
`M`. -/
theorem IsExtendedDeltaFiltered.cardinality_of_isCompl
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {M : Type v} [AddCommGroup M] [Module R M] {L N : Submodule R M} (hLN : IsCompl L N)
    (hM : IsExtendedDeltaFiltered H M) (hL : IsExtendedDeltaFiltered H L)
    (hN : IsExtendedDeltaFiltered H N) (ω : Ω) :
    hM.cardinality H ω = hL.cardinality H ω + hN.cardinality H ω :=
  IsExtendedDeltaFiltered.cardinality_of_shortExact H L.subtype (N.projectionOnto L hLN.symm)
    L.injective_subtype (N.projectionOnto_surjective hLN.symm)
    (by rw [Submodule.range_subtype, Submodule.ker_projectionOnto]) hL hM hN ω

/-- Additivity of filtration multiplicities across binary products `L × N`. -/
theorem IsExtendedDeltaFiltered.cardinality_of_prod
    {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{u, v, w} R Ω)
    {L N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    (hLN : IsExtendedDeltaFiltered H (L × N)) (hL : IsExtendedDeltaFiltered H L)
    (hN : IsExtendedDeltaFiltered H N) (ω : Ω) :
    hLN.cardinality H ω = hL.cardinality H ω + hN.cardinality H ω :=
  IsExtendedDeltaFiltered.cardinality_of_shortExact H (LinearMap.inl R L N) (LinearMap.snd R L N)
    LinearMap.inl_injective LinearMap.snd_surjective
    (by ext ⟨x, y⟩; simp [LinearMap.mem_range, LinearMap.mem_ker, eq_comm]) hL hLN hN ω

end DirectSummandClosure

/-! ### 4. Concrete non-commutative infinite-dimensional witness -/

section Witness

/-- The 3-dimensional non-commutative $\mathbb{Q}$-algebra of upper-triangular `2 × 2` rational
matrices. -/
@[expose] def Tri2Q : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    rw [Set.mem_ofPred_eq] at hM hN ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  one_mem' := by simp
  add_mem' {M N} hM hN := by rw [Set.mem_ofPred_eq] at hM hN ⊢; simp [hM, hN]
  zero_mem' := by simp
  algebraMap_mem' q := by simp [Algebra.algebraMap_eq_smul_one]

private def mkTri2Q (a b d : ℚ) : Tri2Q := ⟨!![a, b; 0, d], rfl⟩

/-- `Tri2Q` is non-commutative. -/
theorem tri2Q_noncommutative : ∃ A B : Tri2Q, A * B ≠ B * A := by
  refine ⟨mkTri2Q 1 0 0, mkTri2Q 0 1 0, fun h ↦ ?_⟩
  have h01 := congrArg (fun M : Tri2Q ↦ M.1 0 1) h
  simp [mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma tri2Q_mul_diag (M N : Tri2Q) (k : Fin 2) :
    (M * N).1 k k = M.1 k k * N.1 k k := by
  have hM : M.1 1 0 = 0 := M.2
  have hN : N.1 1 0 = 0 := N.2
  change (M.1 * N.1) k k = _
  fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]

private lemma tri2Q_mul_01 (M N : Tri2Q) :
    (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
  change (M.1 * N.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]

private def tri2QE0 : Tri2Q := mkTri2Q 1 0 0
private def tri2QE1 : Tri2Q := mkTri2Q 0 0 1
private def tri2QE01 : Tri2Q := mkTri2Q 0 1 0

private lemma tri2QE0_idem : IsIdempotentElem tri2QE0 := by
  ext i j; change (tri2QE0.1 * tri2QE0.1) i j = tri2QE0.1 i j
  fin_cases i <;> fin_cases j <;> simp [tri2QE0, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two]

private lemma tri2QE1_idem : IsIdempotentElem tri2QE1 := by
  ext i j; change (tri2QE1.1 * tri2QE1.1) i j = tri2QE1.1 i j
  fin_cases i <;> fin_cases j <;> simp [tri2QE1, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two]

/-- 1-dimensional diagonal simple left `Tri2Q`-module at coordinate `k : Fin 2`. -/
@[ext] structure Tri2QDiag (k : Fin 2) : Type where
  /-- Underlying rational scalar. -/
  val : ℚ

/-- The 1-dimensional simple left `Tri2Q`-module supported at the `(0, 0)` diagonal entry. -/
abbrev Tri2QSimple0 : Type := Tri2QDiag 0

/-- The 1-dimensional simple left `Tri2Q`-module supported at the `(1, 1)` diagonal entry. -/
abbrev Tri2QSimple1 : Type := Tri2QDiag 1

/-- The 2-dimensional indecomposable projective left `Tri2Q`-module corresponding to column `1` of
`Tri2Q`. -/
@[ext] structure Tri2QProj1 : Type where
  /-- `(0, 1)` entry. -/
  top : ℚ
  /-- `(1, 1)` entry. -/
  bot : ℚ

instance (k : Fin 2) : Zero (Tri2QDiag k) := ⟨⟨0⟩⟩
instance (k : Fin 2) : Add (Tri2QDiag k) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance (k : Fin 2) : Neg (Tri2QDiag k) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance (k : Fin 2) : Sub (Tri2QDiag k) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance (k : Fin 2) : SMul ℕ (Tri2QDiag k) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance (k : Fin 2) : SMul ℤ (Tri2QDiag k) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance (k : Fin 2) : AddCommGroup (Tri2QDiag k) :=
  Function.Injective.addCommGroup Tri2QDiag.val (fun _ _ h ↦ Tri2QDiag.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance (k : Fin 2) : Module Tri2Q (Tri2QDiag k) where
  smul M x := ⟨M.1 k k * x.val⟩
  one_smul x := by ext; change (1 : Tri2Q).1 k k * x.val = x.val; simp
  mul_smul M N x := by
    ext; change (M * N).1 k k * x.val = M.1 k k * (N.1 k k * x.val); rw [tri2Q_mul_diag, mul_assoc]
  smul_zero M := by ext; change M.1 k k * 0 = 0; exact mul_zero _
  smul_add M x y := by
    ext; change M.1 k k * (x.val + y.val) = M.1 k k * x.val + M.1 k k * y.val; ring
  add_smul M N x := by
    ext; change (M.1 k k + N.1 k k) * x.val = M.1 k k * x.val + N.1 k k * x.val; ring
  zero_smul x := by ext; change (0 : Tri2Q).1 k k * x.val = 0; simp

instance (k : Fin 2) : Module ℚ (Tri2QDiag k) :=
  Module.compHom (Tri2QDiag k) (algebraMap ℚ (↥Tri2Q))

instance (k : Fin 2) : IsSimpleModule Tri2Q (Tri2QDiag k) :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨⟨⟨1⟩, 0, fun h ↦ one_ne_zero (congrArg Tri2QDiag.val h)⟩, fun v hv w ↦
      ⟨algebraMap ℚ Tri2Q (w.val / v.val), Tri2QDiag.ext (by
        change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (w.val / v.val)) k k * v.val = w.val
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        exact div_mul_cancel₀ w.val (fun h ↦ hv (Tri2QDiag.ext h)))⟩⟩

instance : Zero Tri2QProj1 := ⟨⟨0, 0⟩⟩
instance : Add Tri2QProj1 := ⟨fun x y ↦ ⟨x.top + y.top, x.bot + y.bot⟩⟩
instance : Neg Tri2QProj1 := ⟨fun x ↦ ⟨-x.top, -x.bot⟩⟩
instance : Sub Tri2QProj1 := ⟨fun x y ↦ ⟨x.top - y.top, x.bot - y.bot⟩⟩
instance : SMul ℕ Tri2QProj1 := ⟨fun n x ↦ ⟨n • x.top, n • x.bot⟩⟩
instance : SMul ℤ Tri2QProj1 := ⟨fun n x ↦ ⟨n • x.top, n • x.bot⟩⟩
instance : AddCommGroup Tri2QProj1 :=
  Function.Injective.addCommGroup (fun x : Tri2QProj1 ↦ (x.top, x.bot))
    (fun _ _ h ↦ Tri2QProj1.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module Tri2Q Tri2QProj1 where
  smul M x := ⟨M.1 0 0 * x.top + M.1 0 1 * x.bot, M.1 1 1 * x.bot⟩
  one_smul x := by
    ext <;> [change (1 : Tri2Q).1 0 0 * x.top + (1 : Tri2Q).1 0 1 * x.bot = x.top;
      change (1 : Tri2Q).1 1 1 * x.bot = x.bot] <;> simp
  mul_smul M N x := by
    ext
    · change (M * N).1 0 0 * x.top + (M * N).1 0 1 * x.bot =
        M.1 0 0 * (N.1 0 0 * x.top + N.1 0 1 * x.bot) + M.1 0 1 * (N.1 1 1 * x.bot)
      rw [tri2Q_mul_diag M N 0, tri2Q_mul_01]; ring
    · change (M * N).1 1 1 * x.bot = M.1 1 1 * (N.1 1 1 * x.bot)
      rw [tri2Q_mul_diag M N 1, mul_assoc]
  smul_zero M := by ext <;> [change M.1 0 0 * 0 + M.1 0 1 * 0 = 0; change M.1 1 1 * 0 = 0] <;> ring
  smul_add M x y := by
    ext
    · change M.1 0 0 * (x.top + y.top) + M.1 0 1 * (x.bot + y.bot) =
        (M.1 0 0 * x.top + M.1 0 1 * x.bot) + (M.1 0 0 * y.top + M.1 0 1 * y.bot); ring
    · change M.1 1 1 * (x.bot + y.bot) = M.1 1 1 * x.bot + M.1 1 1 * y.bot; ring
  add_smul M N x := by
    ext
    · change (M.1 0 0 + N.1 0 0) * x.top + (M.1 0 1 + N.1 0 1) * x.bot =
        (M.1 0 0 * x.top + M.1 0 1 * x.bot) + (N.1 0 0 * x.top + N.1 0 1 * x.bot); ring
    · change (M.1 1 1 + N.1 1 1) * x.bot = M.1 1 1 * x.bot + N.1 1 1 * x.bot; ring
  zero_smul x := by
    ext <;> [change (0 : Tri2Q).1 0 0 * x.top + (0 : Tri2Q).1 0 1 * x.bot = 0;
      change (0 : Tri2Q).1 1 1 * x.bot = 0] <;> simp

instance : Module ℚ Tri2QProj1 :=
  Module.compHom Tri2QProj1 (algebraMap ℚ (↥Tri2Q))

/-- `Tri2QSimple0` and `Tri2QSimple1` are non-isomorphic as left `Tri2Q`-modules. -/
theorem isEmpty_tri2QSimple_equiv : IsEmpty (Tri2QSimple0 ≃ₗ[Tri2Q] Tri2QSimple1) := by
  refine ⟨fun φ ↦ ?_⟩
  have h1 : tri2QE0 • (⟨1⟩ : Tri2QSimple0) = ⟨1⟩ := by
    ext; change tri2QE0.1 0 0 * 1 = 1; simp [tri2QE0, mkTri2Q]
  have h0 : tri2QE0 • φ ⟨1⟩ = 0 := by
    ext; change tri2QE0.1 1 1 * (φ ⟨1⟩).val = 0; simp [tri2QE0, mkTri2Q]
  have h10 : (⟨1⟩ : Tri2QSimple0) = 0 :=
    φ.injective ((by rw [← h1, map_smul, h0] : φ ⟨1⟩ = 0).trans (map_zero φ).symm)
  exact one_ne_zero (congrArg Tri2QDiag.val h10)

/-- Inclusion `Tri2QSimple0 →ₗ[Tri2Q] Tri2QProj1`, `⟨x⟩ ↦ ⟨x, 0⟩`. -/
@[expose] def tri2QProj1Incl : Tri2QSimple0 →ₗ[Tri2Q] Tri2QProj1 where
  toFun x := ⟨x.val, 0⟩
  map_add' _ _ := Tri2QProj1.ext rfl (add_zero 0).symm
  map_smul' M x := Tri2QProj1.ext
    (by change M.1 0 0 * x.val = M.1 0 0 * x.val + M.1 0 1 * 0; ring)
    (by change 0 = M.1 1 1 * 0; ring)

/-- Quotient projection `Tri2QProj1 →ₗ[Tri2Q] Tri2QSimple1`, `⟨x, y⟩ ↦ ⟨y⟩`. -/
@[expose] def tri2QProj1Proj : Tri2QProj1 →ₗ[Tri2Q] Tri2QSimple1 where
  toFun x := ⟨x.bot⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tri2QProj1Incl_injective : Function.Injective tri2QProj1Incl :=
  fun _ _ h ↦ Tri2QDiag.ext (congrArg Tri2QProj1.top h)

lemma tri2QProj1Proj_surjective : Function.Surjective tri2QProj1Proj :=
  fun y ↦ ⟨⟨0, y.val⟩, rfl⟩

lemma tri2QProj1_exact : LinearMap.range tri2QProj1Incl = LinearMap.ker tri2QProj1Proj := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; rfl
  · intro x hx
    exact ⟨⟨x.top⟩, Tri2QProj1.ext rfl (congrArg Tri2QDiag.val hx).symm⟩

/-- The canonical short exact sequence `0 → Tri2QSimple0 → Tri2QProj1 → Tri2QSimple1 → 0` does not
split over `Tri2Q`. -/
theorem tri2QProj1_nonSplit :
    ¬ ∃ σ : Tri2QProj1 →ₗ[Tri2Q] Tri2QSimple0, σ.comp tri2QProj1Incl = LinearMap.id := by
  rintro ⟨σ, hσ⟩
  have hact : tri2QE01 • (⟨0, 1⟩ : Tri2QProj1) = tri2QProj1Incl ⟨1⟩ := by
    ext <;> [change tri2QE01.1 0 0 * 0 + tri2QE01.1 0 1 * 1 = 1;
      change tri2QE01.1 1 1 * 1 = 0] <;> simp [tri2QE01, mkTri2Q]
  have h1 : (σ (tri2QProj1Incl ⟨1⟩)).val = 1 :=
    congrArg Tri2QDiag.val (LinearMap.congr_fun hσ ⟨1⟩)
  have h0 : (σ (tri2QE01 • (⟨0, 1⟩ : Tri2QProj1))).val = 0 := by
    rw [map_smul]; change tri2QE01.1 0 0 * (σ ⟨0, 1⟩).val = 0; simp [tri2QE01, mkTri2Q]
  rw [← hact, h0] at h1
  exact zero_ne_one h1

private instance tri2QSimple0_projective : Module.Projective Tri2Q Tri2QSimple0 := by
  let P0 := (Ideal.span {tri2QE0} : Ideal Tri2Q)
  have : Module.Projective Tri2Q P0 := tri2QE0_idem.projective_span_singleton
  exact Module.Projective.of_equiv' ({
    toFun := fun X ↦ ⟨X.1.1 0 0⟩
    invFun := fun ⟨q⟩ ↦ ⟨mkTri2Q q 0 0, (TauCeti.mem_span_singleton_iff_mul_eq_self
      tri2QE0_idem).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [tri2QE0, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two])⟩
    left_inv := fun X ↦ Subtype.ext (by
      have hE : ∀ i j, X.1.1 i j = (X.1.1 * tri2QE0.1) i j := fun i j ↦ (congrArg
        (fun M : Tri2Q ↦ M.1 i j) ((TauCeti.mem_span_singleton_iff_mul_eq_self
          tri2QE0_idem).mp X.2)).symm
      ext i j; fin_cases i <;> fin_cases j
      · rfl
      · rw [hE]; simp [tri2QE0, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two]
      · exact X.1.2.symm
      · rw [hE]; simp [tri2QE0, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two])
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun M X ↦ Tri2QDiag.ext (tri2Q_mul_diag M X.1 0) } : P0 ≃ₗ[Tri2Q] Tri2QSimple0)

instance : Module.Projective Tri2Q Tri2QProj1 := by
  let P1 := (Ideal.span {tri2QE1} : Ideal Tri2Q)
  have : Module.Projective Tri2Q P1 := tri2QE1_idem.projective_span_singleton
  exact Module.Projective.of_equiv' ({
    toFun := fun X ↦ ⟨X.1.1 0 1, X.1.1 1 1⟩
    invFun := fun ⟨x, y⟩ ↦ ⟨mkTri2Q 0 x y, (TauCeti.mem_span_singleton_iff_mul_eq_self
      tri2QE1_idem).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [tri2QE1, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two])⟩
    left_inv := fun X ↦ Subtype.ext (by
      have hE : ∀ i j, X.1.1 i j = (X.1.1 * tri2QE1.1) i j := fun i j ↦ (congrArg
        (fun M : Tri2Q ↦ M.1 i j) ((TauCeti.mem_span_singleton_iff_mul_eq_self
          tri2QE1_idem).mp X.2)).symm
      ext i j; fin_cases i <;> fin_cases j
      · rw [hE]; simp [tri2QE1, mkTri2Q, Matrix.mul_apply, Fin.sum_univ_two]
      · rfl
      · exact X.1.2.symm
      · rfl)
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun M X ↦ Tri2QProj1.ext (tri2Q_mul_01 M X.1) (tri2Q_mul_diag M X.1 1) } :
    P1 ≃ₗ[Tri2Q] Tri2QProj1)

/-- `Tri2QProj1` is an indecomposable `Tri2Q`-module (`End_{Tri2Q}(Tri2QProj1) ≅ ℚ`). -/
theorem tri2QProj1_indecomposable : TauCeti.IsIndecomposableModule Tri2Q Tri2QProj1 := by
  let _ : Nontrivial Tri2QProj1 :=
    ⟨⟨⟨1, 0⟩, 0, fun h ↦ one_ne_zero (congrArg Tri2QProj1.top h)⟩⟩
  refine TauCeti.isIndecomposableModule_of_forall_isIdempotentElem fun f hf ↦ ?_
  let c : ℚ := (f ⟨0, 1⟩).bot
  have hq_smul : ∀ (q : ℚ) (v : Tri2QProj1),
      algebraMap ℚ Tri2Q q • v = ⟨q * v.top, q * v.bot⟩ := fun q v ↦ by
    ext <;> [change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 0 0 * v.top +
        (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 0 1 * v.bot = q * v.top;
      change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 1 1 * v.bot = q * v.bot] <;>
      simp [Algebra.algebraMap_eq_smul_one]
  have hf01 : f ⟨0, 1⟩ = ⟨0, c⟩ := by
    have hE : tri2QE1 • (⟨0, 1⟩ : Tri2QProj1) = ⟨0, 1⟩ := by
      ext <;> [change tri2QE1.1 0 0 * 0 + tri2QE1.1 0 1 * 1 = 0;
        change tri2QE1.1 1 1 * 1 = 1] <;> simp [tri2QE1, mkTri2Q]
    calc f ⟨0, 1⟩ = tri2QE1 • f ⟨0, 1⟩ := by rw [← map_smul, hE]
      _ = ⟨0, c⟩ := by ext <;> [change tri2QE1.1 0 0 * (f ⟨0, 1⟩).top + tri2QE1.1 0 1 * c = 0;
          change tri2QE1.1 1 1 * c = c] <;> simp [tri2QE1, mkTri2Q, c]
  have hf10 : f ⟨1, 0⟩ = ⟨c, 0⟩ := by
    have hE : tri2QE01 • (⟨0, 1⟩ : Tri2QProj1) = ⟨1, 0⟩ := by
      ext <;> [change tri2QE01.1 0 0 * 0 + tri2QE01.1 0 1 * 1 = 1;
        change tri2QE01.1 1 1 * 1 = 0] <;> simp [tri2QE01, mkTri2Q]
    calc f ⟨1, 0⟩ = tri2QE01 • f ⟨0, 1⟩ := by rw [← map_smul, hE]
      _ = ⟨c, 0⟩ := by rw [hf01]; ext <;> [change tri2QE01.1 0 0 * 0 + tri2QE01.1 0 1 * c = c;
          change tri2QE01.1 1 1 * c = 0] <;> simp [tri2QE01, mkTri2Q]
  have hf_all : ∀ x : Tri2QProj1, f x = ⟨c * x.top, c * x.bot⟩ := fun x ↦ by
    have hx : x = algebraMap ℚ Tri2Q x.top • ⟨1, 0⟩ + algebraMap ℚ Tri2Q x.bot • ⟨0, 1⟩ := by
      rw [hq_smul, hq_smul]; ext <;> [change x.top = x.top * 1 + x.bot * 0;
        change x.bot = x.top * 0 + x.bot * 1] <;> ring
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, hf10, hf01, hq_smul, hq_smul]
    ext <;> [change x.top * c + x.bot * 0 = c * x.top;
      change x.top * 0 + x.bot * c = c * x.bot] <;> ring
  have hidem : c * c = c := by
    have := congrArg Tri2QProj1.bot (DFunLike.congr_fun hf ⟨0, 1⟩)
    change (f (f ⟨0, 1⟩)).bot = (f ⟨0, 1⟩).bot at this; simpa [hf_all] using this
  rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, hidem, sub_self] : c * (c - 1) = 0) with
    hc0 | hc1
  · left; ext x <;> [change (f x).top = 0; change (f x).bot = 0] <;> simp [hf_all, hc0]
  · right; have hc : c = 1 := sub_eq_zero.mp hc1; ext x <;> simp [hf_all, hc]

/-- The non-split short exact sequence `0 → Tri2QSimple0 → Tri2QProj1 → Tri2QSimple1 → 0`
witnesses `Ext¹_{Tri2Q}(Tri2QSimple1, Tri2QSimple0) ≠ 0`. -/
theorem nontrivial_ext_tri2Q_1_0 :
    Nontrivial (Ext.{0} (ModuleCat.of Tri2Q Tri2QSimple1)
      (ModuleCat.of Tri2Q Tri2QSimple0) 1) := by
  let SC : ShortComplex (ModuleCat.{0} Tri2Q) :=
    ShortComplex.mk (ModuleCat.ofHom tri2QProj1Incl) (ModuleCat.ofHom tri2QProj1Proj)
      (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)
  have hSC : SC.ShortExact := ModuleCat.shortComplex_shortExact SC
    (fun x ↦ by
      change x ∈ LinearMap.ker tri2QProj1Proj ↔ x ∈ LinearMap.range tri2QProj1Incl
      rw [← tri2QProj1_exact])
    tri2QProj1Incl_injective tri2QProj1Proj_surjective
  refine nontrivial_of_ne hSC.extClass 0 fun hzero ↦ ?_
  have hcomp :
      hSC.extClass.comp (Ext.mk₀ (𝟙 (ModuleCat.of Tri2Q Tri2QSimple0))) (add_zero 1) = 0 := by
    rw [hzero, Ext.zero_comp]
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hSC
    (ModuleCat.of Tri2Q Tri2QSimple0) (Ext.mk₀ (𝟙 (ModuleCat.of Tri2Q Tri2QSimple0))) rfl hcomp
  rw [← Ext.mk₀_addEquiv₀_apply x₂, Ext.mk₀_comp_mk₀] at hx₂
  have hmor := Ext.addEquiv₀.symm.injective hx₂
  refine tri2QProj1_nonSplit ⟨(Ext.addEquiv₀ x₂).hom, LinearMap.ext fun a ↦ ?_⟩
  exact congrArg (fun (m : ModuleCat.of Tri2Q Tri2QSimple0 ⟶ ModuleCat.of Tri2Q Tri2QSimple0) ↦
    m.hom a) hmor

/-- The opposite linear order on `Fin 2` (`1 ≤ 0`, so `1 < 0`). -/
@[instance_reducible, expose] def tri2QPreorder : Preorder (Fin 2) := OrderDual.instPreorder (Fin 2)

/-- The family of simple `Tri2Q`-modules indexed by `Fin 2`. -/
abbrev tri2QDelta : Fin 2 → Type := Tri2QDiag

private lemma tri2QDiag_finite (k : Fin 2) : Module.Finite Tri2Q (Tri2QDiag k) := by
  refine (Module.finite_def (R := Tri2Q) (M := Tri2QDiag k)).mpr ⟨{(⟨1⟩ : Tri2QDiag k)}, ?_⟩
  rw [eq_top_iff]; intro x _; rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  refine ⟨algebraMap ℚ Tri2Q x.val, Tri2QDiag.ext ?_⟩
  change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) x.val) k k * 1 = x.val
  simp [Algebra.algebraMap_eq_smul_one]

private lemma tri2QSimple_localEnd {S : Type} [AddCommGroup S] [Module Tri2Q S]
    [IsSimpleModule Tri2Q S] : IsLocalRing (Module.End Tri2Q S) := by
  have : Nontrivial S := IsSimpleModule.nontrivial Tri2Q S
  have : Nontrivial (Module.End Tri2Q S) := ⟨⟨LinearMap.id, 0, fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : S); exact hx (DFunLike.congr_fun h x)⟩⟩
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ by
    rcases f.bijective_or_eq_zero with hf | hf
    · exact Or.inl ((Module.End.isUnit_iff f).mpr hf)
    · rw [hf, sub_zero]; exact Or.inr isUnit_one

/-- The genuine non-commutative `HomologicalSystem` over `Tri2Q` on `(Fin 2, 1 < 0)` with
`Δ 0 = Tri2QSimple0` and `Δ 1 = Tri2QSimple1`. -/
noncomputable def tri2QHomologicalSystem :
    @HomologicalSystem.{0, 0, 0} Tri2Q _ _ (Fin 2) tri2QPreorder :=
  let _ : Preorder (Fin 2) := tri2QPreorder
  let _ : IsArtinianRing Tri2Q := Subalgebra.isArtinianRing Tri2Q
  let _ : ∀ i : Fin 2, Module.Finite Tri2Q (tri2QDelta i) := tri2QDiag_finite
  let _ : ∀ i : Fin 2, IsLocalRing (Module.End Tri2Q (tri2QDelta i)) := fun _ ↦ tri2QSimple_localEnd
  HomologicalSystem.ofNoetherian tri2QDelta
    (fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact isEmpty_tri2QSimple_equiv
      · exact ⟨fun φ ↦ isEmpty_tri2QSimple_equiv.false φ.symm⟩
      · exact absurd rfl hij)
    (fun {i j} hhom ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [tri2QDelta] at hhom ⊢
      · exact le_rfl
      · exact False.elim (isEmpty_tri2QSimple_equiv.false
          ((TauCeti.nontrivial_linearMap_iff_nonempty_linearEquiv).mp hhom).some)
      · exact False.elim (isEmpty_tri2QSimple_equiv.false
          ((TauCeti.nontrivial_linearMap_iff_nonempty_linearEquiv).mp hhom).some.symm)
      · exact le_rfl)
    (fun {i j} hext ↦ by
      have : CategoryTheory.Projective (ModuleCat.of Tri2Q Tri2QSimple0) :=
        ModuleCat.projective_of_categoryTheory_projective _
      fin_cases i <;> fin_cases j <;> dsimp [tri2QDelta] at hext ⊢
      · exact False.elim (not_nontrivial_iff_subsingleton.mpr
          (Ext.subsingleton_of_projective _ _ 0) hext)
      · exact False.elim (not_nontrivial_iff_subsingleton.mpr
          (Ext.subsingleton_of_projective _ _ 0) hext)
      · exact ⟨by change (0 : Fin 2) ≤ 1; decide, by change ¬ ((1 : Fin 2) ≤ 0); decide⟩
      · let SC : ShortComplex (ModuleCat.{0} Tri2Q) :=
          ShortComplex.mk (ModuleCat.ofHom tri2QProj1Incl) (ModuleCat.ofHom tri2QProj1Proj)
            (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)
        have hSC : SC.ShortExact := ModuleCat.shortComplex_shortExact SC
          (fun x ↦ by
            change x ∈ LinearMap.ker tri2QProj1Proj ↔ x ∈ LinearMap.range tri2QProj1Incl
            rw [← tri2QProj1_exact])
          tri2QProj1Incl_injective tri2QProj1Proj_surjective
        have : CategoryTheory.Projective (ModuleCat.of Tri2Q Tri2QProj1) :=
          ModuleCat.projective_of_categoryTheory_projective _
        have hsub11 : Subsingleton (Ext.{0} (ModuleCat.of Tri2Q Tri2QSimple1)
            (ModuleCat.of Tri2Q Tri2QSimple1) 1) := by
          refine subsingleton_of_forall_eq 0 fun e ↦ ?_
          obtain ⟨x₀, rfl⟩ := Ext.contravariant_sequence_exact₃ hSC
            (ModuleCat.of Tri2Q Tri2QSimple1) e (Ext.eq_zero_of_projective _) (add_zero 1)
          have : Subsingleton (Tri2QSimple0 →ₗ[Tri2Q] Tri2QSimple1) :=
            TauCeti.subsingleton_linearMap_of_isEmpty_linearEquiv isEmpty_tri2QSimple_equiv
          have hx0 : x₀ = 0 := Ext.addEquiv₀.injective (by
            rw [map_zero]; exact ModuleCat.hom_ext (Subsingleton.elim _ _))
          change hSC.extClass.comp x₀ (add_zero 1) = 0; rw [hx0, Ext.comp_zero]
        exact False.elim (not_nontrivial_iff_subsingleton.mpr hsub11 hext))

/-- Infinite-dimensional left `Tri2Q`-module `Tri2QProj1 × (ℕ →₀ Tri2QSimple1)`. -/
abbrev tri2QWitnessModule : Type := Tri2QProj1 × (ℕ →₀ Tri2QSimple1)

/-- `tri2QWitnessModule` is infinite-dimensional over `ℚ` and not finitely generated over
`Tri2Q`. -/
theorem tri2QWitnessModule_not_finite :
    ¬ Module.Finite Tri2Q tri2QWitnessModule ∧ ¬ Module.Finite ℚ tri2QWitnessModule := by
  have haux : ∀ (R₀ : Type) [Ring R₀] [Module R₀ tri2QWitnessModule],
      (∀ (r : R₀) (x : tri2QWitnessModule), (r • x).2.support ⊆ x.2.support) →
      ¬ Module.Finite R₀ tri2QWitnessModule := by
    intro R₀ _ _ hsupp ⟨⟨S, hS⟩⟩
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (S.biUnion fun v ↦ v.2.support)
    have hmem : ((0 : Tri2QProj1), Finsupp.single n (⟨1⟩ : Tri2QSimple1)) ∈
        Submodule.span R₀ (S : Set tri2QWitnessModule) := hS.symm ▸ Submodule.mem_top
    have hzero : ∀ y ∈ Submodule.span R₀ (S : Set tri2QWitnessModule), y.2 n = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv =>
        exact Finsupp.notMem_support_iff.mp fun h ↦
          hn (Finset.mem_biUnion.mpr ⟨v, Finset.mem_coe.mp hv, h⟩)
      | zero => rfl
      | add a b _ _ ha hb => change a.2 n + b.2 n = 0; rw [ha, hb, add_zero]
      | smul r a _ ha =>
        by_contra hne
        exact hne (Finsupp.notMem_support_iff.mp fun h1 ↦
          (Finsupp.notMem_support_iff.mpr ha) (hsupp r a h1))
    have h1 := hzero _ hmem; simp only [Finsupp.single_eq_same] at h1
    exact one_ne_zero (congrArg Tri2QDiag.val h1)
  refine ⟨haux Tri2Q fun M x n hn ↦ ?_, haux ℚ fun q x n hn ↦ ?_⟩
  · rw [Finsupp.mem_support_iff] at hn ⊢; intro hx0; apply hn
    change M • x.2 n = 0; rw [hx0, smul_zero]
  · rw [Finsupp.mem_support_iff] at hn ⊢; intro hx0; apply hn
    change q • x.2 n = 0; rw [hx0, smul_zero]

private noncomputable def singletonBlockEquiv {R : Type u} [Ring R] {Ω : Type w}
    (Δ : Ω → Type v) [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    (ω₀ : Ω) (J : Ω → Type v) {M : Type v} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] (J ω₀ →₀ Δ ω₀)) :
    M ≃ₗ[R] let _ : DecidableEq Ω := Classical.decEq Ω
      ⨁ ω : ({ω₀} : Finset Ω), (J ω.1 →₀ Δ ω.1) := by
  classical
  let E (ω : ({ω₀} : Finset Ω)) := J ω.1 →₀ Δ ω.1
  let ω₁ : ({ω₀} : Finset Ω) := ⟨ω₀, Finset.mem_singleton_self _⟩
  exact e.trans
    { toFun := fun f ↦ DirectSum.lof R _ E ω₁ f, invFun := fun g ↦ DirectSum.component R _ E ω₁ g
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ DirectSum.ext fun ω ↦ by
        have hω : ω = ω₁ := Subtype.ext (Finset.mem_singleton.mp ω.2)
        subst hω; dsimp only; rw [DirectSum.lof_apply]; rfl
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

private noncomputable def finsuppUnitEquiv {R : Type u} [Ring R]
    (M₀ : Type v) [AddCommGroup M₀] [Module R M₀] : M₀ ≃ₗ[R] (PUnit.{1} →₀ M₀) where
  toFun x := Finsupp.single () x
  invFun f := f ()
  left_inv _ := by simp
  right_inv f := by ext; simp
  map_add' _ _ := by simp [Finsupp.single_add]
  map_smul' _ _ := by ext; simp

private noncomputable def tri2QWitnessFiltration :
    @ExtendedDeltaFiltration Tri2Q _ _ (Fin 2) tri2QPreorder
      tri2QHomologicalSystem tri2QWitnessModule _ _ := by
  classical
  let _ : Preorder (Fin 2) := tri2QPreorder
  let H := tri2QHomologicalSystem
  let incl0 : Tri2QSimple0 →ₗ[Tri2Q] tri2QWitnessModule :=
    (LinearMap.inl Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1)).comp tri2QProj1Incl
  let M1 : Submodule Tri2Q tri2QWitnessModule := LinearMap.range incl0
  have hincl0_inj : Function.Injective incl0 :=
    LinearMap.inl_injective.comp tri2QProj1Incl_injective
  have hM1_gt_bot : ⊥ < M1 := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hmem : incl0 ⟨1⟩ ∈ (⊥ : Submodule Tri2Q tri2QWitnessModule) := h ▸ ⟨⟨1⟩, rfl⟩
    exact one_ne_zero (congrArg (fun v : tri2QWitnessModule ↦ v.1.top)
      ((Submodule.mem_bot Tri2Q).mp hmem))
  have hM1_lt_top : M1 < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : ((0 : Tri2QProj1), Finsupp.single 0 (⟨1⟩ : Tri2QSimple1)) ∈ M1 :=
      h.symm ▸ Submodule.mem_top
    obtain ⟨_, ha⟩ := hmem
    have hbot := congrArg (fun v : tri2QWitnessModule ↦ v.2 0) ha
    simp only [incl0, LinearMap.comp_apply, LinearMap.inl_apply, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_same] at hbot
    exact one_ne_zero (congrArg Tri2QDiag.val hbot.symm)
  let e0 : (↥M1 ⧸ Submodule.comap M1.subtype ⊥) ≃ₗ[Tri2Q]
      ⨁ ω : ({0} : Finset (Fin 2)),
        ((if ω.1 = 0 then PUnit.{1} else PEmpty.{1}) →₀ H.Δ ω.1) :=
    ((Submodule.quotEquivOfEq _ ⊥ (by simp [Submodule.comap_bot])).trans
      (Submodule.quotEquivOfEqBot _ rfl)).trans
      (singletonBlockEquiv H.Δ 0 (fun ω ↦ if ω = 0 then PUnit.{1} else PEmpty.{1})
        (((LinearEquiv.ofInjective incl0 hincl0_inj).symm).trans
          (finsuppUnitEquiv (R := Tri2Q) (H.Δ 0))))
  let e1 : (↥(⊤ : Submodule Tri2Q tri2QWitnessModule) ⧸
        Submodule.comap (⊤ : Submodule Tri2Q tri2QWitnessModule).subtype M1) ≃ₗ[Tri2Q]
      ⨁ ω : ({1} : Finset (Fin 2)),
        ((if ω.1 = 0 then PUnit.{1} else Option ℕ) →₀ H.Δ ω.1) := by
    let pQ : tri2QWitnessModule →ₗ[Tri2Q] Tri2QSimple1 × (ℕ →₀ Tri2QSimple1) :=
      tri2QProj1Proj.prodMap LinearMap.id
    have hpQ_surj : Function.Surjective pQ :=
      tri2QProj1Proj_surjective.prodMap Function.surjective_id
    have hpQ_ker : LinearMap.ker pQ = M1 := by
      ext ⟨⟨x, y⟩, g⟩
      simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk_eq_zero,
        pQ]
      exact ⟨fun ⟨hy, hg⟩ ↦ hg ▸ ⟨⟨x⟩, Prod.ext
          (Tri2QProj1.ext rfl (congrArg Tri2QDiag.val hy).symm) rfl⟩,
        fun ⟨⟨_⟩, ha⟩ ↦ ⟨Tri2QDiag.ext (congrArg (fun v : tri2QWitnessModule ↦ v.1.bot)
          ha).symm, (congrArg (fun v : tri2QWitnessModule ↦ v.2) ha).symm⟩⟩
    let eQuot : (↥(⊤ : Submodule Tri2Q tri2QWitnessModule) ⧸
        Submodule.comap (⊤ : Submodule Tri2Q tri2QWitnessModule).subtype M1) ≃ₗ[Tri2Q]
        Tri2QSimple1 × (ℕ →₀ Tri2QSimple1) :=
      (Submodule.Quotient.equiv _ _ Submodule.topEquiv (by
        ext x
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.mem_top⟩, hx, rfl⟩⟩)).trans
        ((Submodule.quotEquivOfEq _ _ hpQ_ker.symm).trans
          (LinearMap.quotKerEquivOfSurjective pQ hpQ_surj))
    have hSomeInj : Function.Injective (Option.some : ℕ → Option ℕ) := fun _ _ h ↦ Option.some.inj h
    let eProd : (Tri2QSimple1 × (ℕ →₀ Tri2QSimple1)) ≃ₗ[Tri2Q] (Option ℕ →₀ Tri2QSimple1) :=
      { toFun := fun ⟨y, g⟩ ↦ Finsupp.single none y + g.mapDomain some
        invFun := fun f ↦ (f none, f.comapDomain some hSomeInj.injOn)
        left_inv := fun ⟨y, g⟩ ↦ Prod.ext
          (by dsimp only; rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero])
          (Finsupp.ext fun n ↦ by
            dsimp only; rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
              Finsupp.single_eq_of_ne (by simp), Finsupp.mapDomain_apply_of_injective hSomeInj,
              zero_add])
        right_inv := fun f ↦ by
          ext (rfl | n) <;> dsimp only
          · rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp),
              Finsupp.mapDomain_apply_of_injective hSomeInj, Finsupp.comapDomain_apply, zero_add]
        map_add' := fun a b ↦ by simp only [Finsupp.single_add, Finsupp.mapDomain_add]; abel
        map_smul' := fun M a ↦ by
          refine Finsupp.ext fun x ↦ ?_
          rcases x with rfl | n <;> dsimp only <;>
            rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.add_apply]
          · rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, add_zero]; rfl
          · rw [Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp),
              Finsupp.mapDomain_apply_of_injective hSomeInj,
              Finsupp.mapDomain_apply_of_injective hSomeInj, zero_add, zero_add]; rfl }
    let eProdH : (Tri2QSimple1 × (ℕ →₀ Tri2QSimple1)) ≃ₗ[Tri2Q] (Option ℕ →₀ H.Δ 1) := eProd
    exact singletonBlockEquiv H.Δ 1 (fun ω ↦ if ω = 0 then PUnit.{1} else Option ℕ)
      (eQuot.trans eProdH)
  exact
    { length := 2, submod := ![⊥, M1, ⊤], submod_zero := rfl, submod_last := rfl,
      strictMono := fun k ↦ by fin_cases k <;> [exact hM1_gt_bot; exact hM1_lt_top],
      support := fun k ↦ if k = 0 then {0} else {1},
      indexType := fun k ω ↦
        if (k : ℕ) = 0 then if ω = 0 then PUnit.{1} else PEmpty.{1}
        else if ω = 0 then PUnit.{1} else Option ℕ,
      stepIso := fun k ↦ by fin_cases k <;> [exact ⟨e0⟩; exact ⟨e1⟩] }

/-- `tri2QWitnessModule = Tri2QProj1 × (ℕ →₀ Tri2QSimple1)` is extended `Δ`-filtered for
`tri2QHomologicalSystem`. -/
theorem tri2QWitnessModule_isExtendedDeltaFiltered :
    @IsExtendedDeltaFiltered Tri2Q _ _ (Fin 2) tri2QPreorder
      tri2QHomologicalSystem tri2QWitnessModule _ _ :=
  ⟨tri2QWitnessFiltration⟩

/-- Closure-under-summands and multiplicity-additivity witness on the non-commutative
infinite-dimensional module `tri2QWitnessModule`: both `Tri2QProj1` (the non-split indecomposable
projective summand) and `ℕ →₀ Tri2QSimple1` lie in `widetilde{ℱ}(Δ)`, with
`ℓ_0(Tri2QProj1) = 1`, `ℓ_1(Tri2QProj1) = 1`, `ℓ_0(ℕ →₀ Tri2QSimple1) = 0`,
`ℓ_1(ℕ →₀ Tri2QSimple1) = ℵ₀`, and `ℓ_ω(M) = ℓ_ω(L) + ℓ_ω(N)` for all `ω : Fin 2`. -/
theorem tri2QWitness_closed_summands :
    let _ : Preorder (Fin 2) := tri2QPreorder
    let H := tri2QHomologicalSystem
    let L : Submodule Tri2Q tri2QWitnessModule :=
      LinearMap.range (LinearMap.inl Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1))
    let N : Submodule Tri2Q tri2QWitnessModule :=
      LinearMap.range (LinearMap.inr Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1))
    IsCompl L N ∧
    ∃ (hP1 : IsExtendedDeltaFiltered H Tri2QProj1)
      (hInf : IsExtendedDeltaFiltered H (ℕ →₀ Tri2QSimple1))
      (hL : IsExtendedDeltaFiltered H L) (hN : IsExtendedDeltaFiltered H N),
      hP1.cardinality H 0 = 1 ∧ hP1.cardinality H 1 = 1 ∧
      hInf.cardinality H 0 = 0 ∧ hInf.cardinality H 1 = ℵ₀ ∧
      ∀ ω : Fin 2,
        tri2QWitnessModule_isExtendedDeltaFiltered.cardinality H ω =
          hL.cardinality H ω + hN.cardinality H ω := by
  classical
  let _ : Preorder (Fin 2) := tri2QPreorder
  let H := tri2QHomologicalSystem
  let L : Submodule Tri2Q tri2QWitnessModule :=
    LinearMap.range (LinearMap.inl Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1))
  let N : Submodule Tri2Q tri2QWitnessModule :=
    LinearMap.range (LinearMap.inr Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1))
  have hLN : IsCompl L N := isCompl_inl_inr Tri2QProj1 (ℕ →₀ Tri2QSimple1)
  have hM := tri2QWitnessModule_isExtendedDeltaFiltered
  obtain ⟨hP1, hInf⟩ := isExtendedDeltaFiltered_of_prod H hM
  obtain ⟨hL, hN⟩ := isExtendedDeltaFiltered_of_isCompl H hM hLN
  have hS0_pair := isExtendedDeltaFiltered_of_equiv_blockDirectSum H {0} (fun _ ↦ PUnit.{1})
    (singletonBlockEquiv H.Δ 0 (fun _ ↦ PUnit.{1}) (finsuppUnitEquiv (R := Tri2Q) (H.Δ 0)))
  have hS1_pair := isExtendedDeltaFiltered_of_equiv_blockDirectSum H {1} (fun _ ↦ PUnit.{1})
    (singletonBlockEquiv H.Δ 1 (fun _ ↦ PUnit.{1}) (finsuppUnitEquiv (R := Tri2Q) (H.Δ 1)))
  have hS0 : IsExtendedDeltaFiltered H Tri2QSimple0 := hS0_pair.1
  have hS1 : IsExtendedDeltaFiltered H Tri2QSimple1 := hS1_pair.1
  have hS0_c : ∀ ω : Fin 2, hS0.cardinality H ω = if ω = 0 then 1 else 0 := fun ω ↦ by
    have heq : hS0.cardinality H ω = hS0_pair.1.cardinality H ω :=
      IsExtendedDeltaFiltered.cardinality_of_linearEquiv H
        (LinearEquiv.refl Tri2Q Tri2QSimple0 : Tri2QSimple0 ≃ₗ[Tri2Q] H.Δ 0) hS0 hS0_pair.1 ω
    rw [heq, hS0_pair.2 hS0_pair.1 ω]; split_ifs <;> simp_all
  have hS1_c : ∀ ω : Fin 2, hS1.cardinality H ω = if ω = 1 then 1 else 0 := fun ω ↦ by
    have heq : hS1.cardinality H ω = hS1_pair.1.cardinality H ω :=
      IsExtendedDeltaFiltered.cardinality_of_linearEquiv H
        (LinearEquiv.refl Tri2Q Tri2QSimple1 : Tri2QSimple1 ≃ₗ[Tri2Q] H.Δ 1) hS1 hS1_pair.1 ω
    rw [heq, hS1_pair.2 hS1_pair.1 ω]; split_ifs <;> simp_all
  have hP1_c : ∀ ω : Fin 2, hP1.cardinality H ω = 1 := fun ω ↦ by
    have hadd := IsExtendedDeltaFiltered.cardinality_of_shortExact H
      tri2QProj1Incl tri2QProj1Proj tri2QProj1Incl_injective tri2QProj1Proj_surjective
      tri2QProj1_exact hS0 hP1 hS1 ω
    fin_cases ω <;> dsimp only <;> rw [hadd, hS0_c, hS1_c] <;> simp
  have hInf_pair := isExtendedDeltaFiltered_of_equiv_blockDirectSum H {1} (fun _ ↦ ℕ)
    (singletonBlockEquiv H.Δ 1 (fun _ ↦ ℕ) (LinearEquiv.refl Tri2Q (ℕ →₀ H.Δ 1)))
  have hInf_eq : ∀ ω, hInf.cardinality H ω = hInf_pair.1.cardinality H ω :=
    IsExtendedDeltaFiltered.cardinality_of_linearEquiv H
      (LinearEquiv.refl Tri2Q (ℕ →₀ Tri2QSimple1) : (ℕ →₀ Tri2QSimple1) ≃ₗ[Tri2Q] (ℕ →₀ H.Δ 1))
      hInf hInf_pair.1
  refine ⟨hLN, hP1, hInf, hL, hN, hP1_c 0, hP1_c 1, ?_, ?_, fun ω ↦
    IsExtendedDeltaFiltered.cardinality_of_isCompl H hLN hM hL hN ω⟩
  · rw [hInf_eq 0, hInf_pair.2 hInf_pair.1 0]; simp
  · rw [hInf_eq 1, hInf_pair.2 hInf_pair.1 1]; simp [Cardinal.mk_eq_aleph0]

/-- The multiplicity `ℓ_0(tri2QWitnessModule)` equals `1`. -/
theorem tri2QWitnessModule_cardinality_zero :
    @IsExtendedDeltaFiltered.cardinality Tri2Q _ _ (Fin 2) tri2QPreorder
      tri2QHomologicalSystem tri2QWitnessModule _ _
      tri2QWitnessModule_isExtendedDeltaFiltered 0 = 1 := by
  let _ : Preorder (Fin 2) := tri2QPreorder; let H := tri2QHomologicalSystem
  obtain ⟨_, hP1, hInf, hL, hN, hP1_0, _, hInf_0, _, hadd⟩ := tri2QWitness_closed_summands
  rw [hadd 0, IsExtendedDeltaFiltered.cardinality_of_linearEquiv H (LinearEquiv.ofInjective
      (LinearMap.inl Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1)) LinearMap.inl_injective).symm hL hP1 0,
    IsExtendedDeltaFiltered.cardinality_of_linearEquiv H (LinearEquiv.ofInjective
      (LinearMap.inr Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1)) LinearMap.inr_injective).symm
      hN hInf 0, hP1_0, hInf_0, add_zero]

/-- The multiplicity `ℓ_1(tri2QWitnessModule)` equals `ℵ₀`. -/
theorem tri2QWitnessModule_cardinality_one :
    @IsExtendedDeltaFiltered.cardinality Tri2Q _ _ (Fin 2) tri2QPreorder
      tri2QHomologicalSystem tri2QWitnessModule _ _
      tri2QWitnessModule_isExtendedDeltaFiltered 1 = ℵ₀ := by
  let _ : Preorder (Fin 2) := tri2QPreorder; let H := tri2QHomologicalSystem
  obtain ⟨_, hP1, hInf, hL, hN, _, hP1_1, _, hInf_1, hadd⟩ := tri2QWitness_closed_summands
  rw [hadd 1, IsExtendedDeltaFiltered.cardinality_of_linearEquiv H (LinearEquiv.ofInjective
      (LinearMap.inl Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1)) LinearMap.inl_injective).symm hL hP1 1,
    IsExtendedDeltaFiltered.cardinality_of_linearEquiv H (LinearEquiv.ofInjective
      (LinearMap.inr Tri2Q Tri2QProj1 (ℕ →₀ Tri2QSimple1)) LinearMap.inr_injective).symm
      hN hInf 1, hP1_1, hInf_1]
  simpa using Cardinal.nat_add_aleph0 1

end Witness

end Papers.arxiv_2401_10069

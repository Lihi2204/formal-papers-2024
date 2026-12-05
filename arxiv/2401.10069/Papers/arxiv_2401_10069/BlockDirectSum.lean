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

public import PaperLib.Algebra.Homology.ExtDirectSum
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.SetTheory.Cardinal.Arithmetic

import PaperLib.RingTheory.KrullSchmidt.InfiniteDirectSum
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Module.Submodule.Quotient

/-!
# Block Direct-Sum `Ext`/`Hom` Commutation, Splitting, and Azumaya Helpers

Reusable `Hom`, `Ext`, submodule-splitting, block-direct-sum reindexing, and Azumaya cardinal
uniqueness helpers used in the arrangement and multiplicity proofs of *A second note on homological
systems* (`arXiv:2401.10069v1`).

## Main declarations

* `Papers.«arxiv-2401.10069».subsingleton_hom_blockDirectSum`,
  `Papers.«arxiv-2401.10069».subsingleton_hom_of_equiv_blockDirectSum`: vanishing of `Hom` between
  block direct sums when component `Hom` spaces vanish.
* `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquivZero`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquivOne`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquiv`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquiv_of_noetherian`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquivZeroOfSmall`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquivOneOfSmall`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquivOfSmall`,
  `Papers.«arxiv-2401.10069».ext_doubleBlockDirectSum_addEquivOfSmall_of_noetherian`: double block
  direct-sum commutation for `Extⁿ` under sharp finite-generation, finite-presentation,
  `n`-pseudocoherence, and left-Noetherian hypotheses.
* `Papers.«arxiv-2401.10069».subsingleton_ext_blockDirectSum_zero`,
  `Papers.«arxiv-2401.10069».subsingleton_ext_blockDirectSum_one`,
  `Papers.«arxiv-2401.10069».subsingleton_ext_blockDirectSum`,
  `Papers.«arxiv-2401.10069».subsingleton_ext_blockDirectSum_of_noetherian`,
  `Papers.«arxiv-2401.10069».subsingleton_ext_one_of_equiv_blockDirectSum`,
  `Papers.«arxiv-2401.10069».subsingleton_ext_one_of_equiv_finsupp`: `Ext` vanishing criteria for
  block direct sums.
* `Papers.«arxiv-2401.10069».exists_isCompl_of_ext_eq_zero`,
  `Papers.«arxiv-2401.10069».exists_submodule_swap_of_ext_eq_zero`: extension-splitting and
  adjacent subquotient swapping when `Ext¹ = 0`.
* `Papers.«arxiv-2401.10069».blockDirectSumProdEquivInsert`,
  `Papers.«arxiv-2401.10069».azumaya_blockDirectSum_cardinal`: reindexing of `Finset`-indexed
  block direct sums and Krull–Schmidt–Azumaya cardinal uniqueness of block multiplicities.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Lemma `\ref{ejercicio_AH}`: `ext_doubleBlockDirectSum_addEquiv*`,
    `subsingleton_ext_blockDirectSum*`, `subsingleton_hom_blockDirectSum`,
    `blockExtOne_finite_not_finitePresentation_counterexample`.
-/

public section

namespace Papers.arxiv_2401_10069

open CategoryTheory CategoryTheory.Abelian DirectSum

universe u v w w₁ w₂

section BlockDirectSumExt

private noncomputable def directSumCongrAddEquiv {ι : Type*} {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] (e : ∀ i, M i ≃+ N i) :
    (⨁ i, M i) ≃+ ⨁ i, N i where
  toFun := DirectSum.map fun i ↦ (e i).toAddMonoidHom
  invFun := DirectSum.map fun i ↦ (e i).symm.toAddMonoidHom
  left_inv x := DirectSum.ext fun i ↦ by simp
  right_inv x := DirectSum.ext fun i ↦ by simp
  map_add' := map_add _

/-- Linear equivalence on direct sums induced by componentwise linear equivalences. -/
noncomputable def directSumCongrLinearEquiv {R : Type*} [Semiring R] {ι : Type*}
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] (e : ∀ i, M i ≃ₗ[R] N i) :
    (⨁ i, M i) ≃ₗ[R] ⨁ i, N i where
  toFun := DirectSum.lmap fun i ↦ (e i).toLinearMap
  invFun := DirectSum.lmap fun i ↦ (e i).symm.toLinearMap
  left_inv x := DirectSum.ext fun i ↦ by simp
  right_inv x := DirectSum.ext fun i ↦ by simp
  map_add' := map_add _
  map_smul' := map_smul _

private noncomputable def directSumRightAddEquivZeroOfSmall {R : Type u} [Ring R] [Small.{v} R]
    {A : Type v} [AddCommGroup A] [Module R A] [Module.Finite R A]
    {ι : Type w} [Small.{v} ι] (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (Shrink.{v} (⨁ j, B j))) 0 ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 0 := by
  classical
  let eι := equivShrink.{v} ι
  let B' : Shrink.{v} ι → Type v := fun k ↦ B (eι.symm k)
  let eMod : Shrink.{v} (⨁ j, B j) ≃ₗ[R] ⨁ k : Shrink.{v} ι, B' k :=
    (Shrink.linearEquiv R (⨁ j, B j)).trans (DirectSum.lequivCongrLeft R eι)
  exact (TauCeti.extAddEquivOfIso (Iso.refl _) eMod.toModuleIso 0).trans <|
    (Ext.directSumRightAddEquivZero R B' (A := A)).trans
      (DirectSum.equivCongrLeft
        (β := fun j ↦ Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 0) eι).symm

private noncomputable def directSumLeftBlockAddEquiv {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type v} (S : ι₁ → Type v) (A : ι₁ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, (S i →₀ A i))) Y n ≃+
      ∀ i, S i → Ext.{v} (ModuleCat.of R (A i)) Y n := by
  classical
  refine (Ext.directSumLeftAddEquiv (fun i ↦ S i →₀ A i) Y n).trans
    (AddEquiv.piCongrRight fun i ↦ ?_)
  exact (TauCeti.extAddEquivOfIso (finsuppLEquivDirectSum R (A i) (S i)).toModuleIso
    (Iso.refl Y) n).trans (Ext.directSumLeftAddEquiv (fun _ : S i ↦ A i) Y n)

private noncomputable def directSumLeftBlockAddEquivOfSmall {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} [Small.{v} ι₁] (S : ι₁ → Type v) (A : ι₁ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i)))) Y n ≃+
      ∀ i, S i → Ext.{v} (ModuleCat.of R (A i)) Y n := by
  classical
  refine (Ext.directSumLeftAddEquivOfSmall (fun i ↦ S i →₀ A i) Y n).trans
    (AddEquiv.piCongrRight fun i ↦ ?_)
  exact (TauCeti.extAddEquivOfIso (finsuppLEquivDirectSum R (A i) (S i)).toModuleIso
    (Iso.refl Y) n).trans (Ext.directSumLeftAddEquiv (fun _ : S i ↦ A i) Y n)

private noncomputable def finsuppBlockRightAddEquiv {R : Type u} [Ring R] [Small.{v} R]
    {A₀ : Type v} [AddCommGroup A₀] [Module R A₀]
    {ι₂ : Type w₂} (T : ι₂ → Type v) (B : ι₂ → Type v)
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (eRight : ∀ j,
      Ext.{v} (ModuleCat.of R A₀) (ModuleCat.of R (⨁ _ : T j, B j)) n ≃+
        ⨁ _ : T j, Ext.{v} (ModuleCat.of R A₀) (ModuleCat.of R (B j)) n) :
    (⨁ j, Ext.{v} (ModuleCat.of R A₀) (ModuleCat.of R (T j →₀ B j)) n) ≃+
      ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R A₀) (ModuleCat.of R (B j)) n) := by
  classical
  refine directSumCongrAddEquiv fun j ↦ ?_
  let eExt := TauCeti.extAddEquivOfIso (Iso.refl (ModuleCat.of R A₀))
    (finsuppLEquivDirectSum R (B j) (T j)).toModuleIso n
  let eBack := (finsuppLEquivDirectSum ℤ
    (Ext.{v} (ModuleCat.of R A₀) (ModuleCat.of R (B j)) n) (T j)).toAddEquiv.symm
  exact eExt.trans ((eRight j).trans eBack)

private noncomputable def doubleBlockOfLeftRight {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (S : ι₁ → Type v) (T : ι₂ → Type v)
    (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (n : ℕ)
    (eL : Ext.{v} (ModuleCat.of R X) (ModuleCat.of R Y) n ≃+
      ∀ i, S i → Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R Y) n)
    (eR : ∀ i, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R Y) n ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (T j →₀ B j)) n)
    (eB : ∀ i j,
      Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (⨁ _ : T j, B j)) n ≃+
        ⨁ _ : T j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n) :
    Ext.{v} (ModuleCat.of R X) (ModuleCat.of R Y) n ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n) :=
  eL.trans <| AddEquiv.piCongrRight fun i ↦ AddEquiv.piCongrRight fun _ ↦
    (eR i).trans (finsuppBlockRightAddEquiv T B n (eB i))

/-- Over arbitrary universes, `Hom_R(⨁ i, (S i →₀ A i), ⨁ j, (T j →₀ B j))` vanishes whenever
every component `Hom_R(A i, B j)` vanishes. -/
theorem subsingleton_hom_blockDirectSum {R : Type u} [Ring R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (S : ι₁ → Type*) (T : ι₂ → Type*)
    (A : ι₁ → Type*) (B : ι₂ → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (h : ∀ i j, Subsingleton (A i →ₗ[R] B j)) :
    Subsingleton ((⨁ i, (S i →₀ A i)) →ₗ[R] ⨁ j, (T j →₀ B j)) := by
  classical
  refine subsingleton_of_forall_eq 0 fun f ↦ LinearMap.eq_zero_of_directSum_eq_zero fun i j ↦ ?_
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun a ↦ Finsupp.ext fun t ↦ ?_
  let φ : A i →ₗ[R] B j := (Finsupp.lapply t).comp
    (((DirectSum.component R ι₂ (fun j ↦ T j →₀ B j) j).comp
      (f.comp (DirectSum.lof R ι₁ (fun i ↦ S i →₀ A i) i))).comp (Finsupp.lsingle s))
  exact DFunLike.congr_fun (@Subsingleton.elim _ (h i j) φ 0) a

/-- If `M₁` and `M₂` are isomorphic to block direct sums with vanishing pairwise `Hom`, then
`M₁ →ₗ[R] M₂` is subsingleton. -/
theorem subsingleton_hom_of_equiv_blockDirectSum {R : Type u} [Ring R]
    {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (S : ι₁ → Type*) (T : ι₂ → Type*)
    (A : ι₁ → Type*) (B : ι₂ → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (e₁ : M₁ ≃ₗ[R] ⨁ i, (S i →₀ A i)) (e₂ : M₂ ≃ₗ[R] ⨁ j, (T j →₀ B j))
    (h : ∀ i j, Subsingleton (A i →ₗ[R] B j)) : Subsingleton (M₁ →ₗ[R] M₂) := by
  have := subsingleton_hom_blockDirectSum S T A B h
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  have h0 : (e₂.toLinearMap.comp f).comp e₁.symm.toLinearMap = 0 := Subsingleton.elim _ _
  ext x
  have hx := LinearMap.congr_fun h0 (e₁ x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.zero_apply] at hx
  exact e₂.injective (hx.trans (map_zero e₂).symm)

/-- Degree-zero double block direct-sum commutation for `Ext⁰` when each `A i` is finitely
generated (`ι₁, ι₂ : Type v`). -/
noncomputable def ext_doubleBlockDirectSum_addEquivZero {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ ι₂ : Type v} (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Finite R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Ext.{v} (ModuleCat.of R (⨁ i, (S i →₀ A i))) (ModuleCat.of R (⨁ j, (T j →₀ B j))) 0 ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 0) :=
  doubleBlockOfLeftRight S T A B 0 (directSumLeftBlockAddEquiv S A _ 0)
    (fun i ↦ Ext.directSumRightAddEquivZero R (A := A i) (fun j ↦ T j →₀ B j))
    (fun i j ↦ Ext.directSumRightAddEquivZero R (A := A i) (fun _ ↦ B j))

/-- Degree-one double block direct-sum commutation for `Ext¹` when each `A i` is finitely
presented (`ι₁, ι₂ : Type v`). -/
noncomputable def ext_doubleBlockDirectSum_addEquivOne {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ ι₂ : Type v} (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.FinitePresentation R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Ext.{v} (ModuleCat.of R (⨁ i, (S i →₀ A i))) (ModuleCat.of R (⨁ j, (T j →₀ B j))) 1 ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1) :=
  doubleBlockOfLeftRight S T A B 1 (directSumLeftBlockAddEquiv S A _ 1)
    (fun i ↦ Ext.directSumRightAddEquivOne R (A := A i) (fun j ↦ T j →₀ B j))
    (fun i j ↦ Ext.directSumRightAddEquivOne R (A := A i) (fun _ ↦ B j))

/-- General-degree double block direct-sum commutation for `Extⁿ` when each `A i` is
`n`-pseudocoherent over `R` (`ι₁, ι₂ : Type v`). -/
noncomputable def ext_doubleBlockDirectSum_addEquiv {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ ι₂ : Type v} (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n) :
    Ext.{v} (ModuleCat.of R (⨁ i, (S i →₀ A i))) (ModuleCat.of R (⨁ j, (T j →₀ B j))) n ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n) :=
  doubleBlockOfLeftRight S T A B n (directSumLeftBlockAddEquiv S A _ n)
    (fun i ↦ Ext.directSumRightAddEquiv R (fun j ↦ T j →₀ B j) n (hA i))
    (fun i j ↦ Ext.directSumRightAddEquiv R (fun _ ↦ B j) n (hA i))

/-- Noetherian specialization of `ext_doubleBlockDirectSum_addEquiv` (`ι₁, ι₂ : Type v`). -/
noncomputable def ext_doubleBlockDirectSum_addEquiv_of_noetherian
    {R : Type u} [Ring R] [Small.{v} R] [IsNoetherianRing R]
    {ι₁ ι₂ : Type v} (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Finite R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, (S i →₀ A i))) (ModuleCat.of R (⨁ j, (T j →₀ B j))) n ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n) :=
  ext_doubleBlockDirectSum_addEquiv S T A B n fun _ ↦
    TauCeti.Huber.IsPseudoCoherentOver.of_isNoetherianRing.mono le_top

/-- Degree-zero double block direct-sum commutation for `Ext⁰` over `v`-small index types. -/
noncomputable def ext_doubleBlockDirectSum_addEquivZeroOfSmall {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Finite R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
        (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) 0 ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 0) :=
  doubleBlockOfLeftRight S T A B 0 (directSumLeftBlockAddEquivOfSmall S A _ 0)
    (fun i ↦ directSumRightAddEquivZeroOfSmall (A := A i) (fun j ↦ T j →₀ B j))
    (fun i j ↦ Ext.directSumRightAddEquivZero R (A := A i) (fun _ ↦ B j))

/-- Degree-one double block direct-sum commutation for `Ext¹` over `v`-small index types. -/
noncomputable def ext_doubleBlockDirectSum_addEquivOneOfSmall {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.FinitePresentation R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
        (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) 1 ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1) :=
  doubleBlockOfLeftRight S T A B 1 (directSumLeftBlockAddEquivOfSmall S A _ 1)
    (fun _ ↦ Ext.directSumRightAddEquivOfSmall R (fun j ↦ T j →₀ B j) 1
      (TauCeti.Huber.IsPseudoCoherentOver.one_iff.mpr inferInstance))
    (fun i j ↦ Ext.directSumRightAddEquivOne R (A := A i) (fun _ ↦ B j))

/-- General-degree double block direct-sum commutation for `Extⁿ` over `v`-small index types. -/
noncomputable def ext_doubleBlockDirectSum_addEquivOfSmall {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n) :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
        (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) n ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n) :=
  doubleBlockOfLeftRight S T A B n (directSumLeftBlockAddEquivOfSmall S A _ n)
    (fun i ↦ Ext.directSumRightAddEquivOfSmall R (fun j ↦ T j →₀ B j) n (hA i))
    (fun i j ↦ Ext.directSumRightAddEquiv R (fun _ ↦ B j) n (hA i))

/-- Noetherian specialization of `ext_doubleBlockDirectSum_addEquivOfSmall`. -/
noncomputable def ext_doubleBlockDirectSum_addEquivOfSmall_of_noetherian
    {R : Type u} [Ring R] [Small.{v} R] [IsNoetherianRing R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Finite R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ) :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
        (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) n ≃+
      ∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n) :=
  ext_doubleBlockDirectSum_addEquivOfSmall S T A B n fun _ ↦
    TauCeti.Huber.IsPseudoCoherentOver.of_isNoetherianRing.mono le_top

private lemma subsingleton_target_block {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (S : ι₁ → Type v) (T : ι₂ → Type v)
    (A : ι₁ → Type v) (B : ι₂ → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n)) :
    Subsingleton
      (∀ i, S i → ⨁ j, (T j →₀ Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n)) :=
  subsingleton_of_forall_eq 0 fun f ↦ funext fun i ↦ funext fun s ↦ DirectSum.ext fun j ↦
    Finsupp.ext fun t ↦ @Subsingleton.elim _ (h i j) (f i s j t) 0

/-- Vanishing of `Ext⁰` between block direct sums when every `A i` is finitely generated. -/
theorem subsingleton_ext_blockDirectSum_zero {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Finite R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 0)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
      (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) 0) :=
  (ext_doubleBlockDirectSum_addEquivZeroOfSmall S T A B).subsingleton_congr.mpr
    (subsingleton_target_block S T A B 0 h)

/-- Vanishing of `Ext¹` between block direct sums when every `A i` is finitely presented. -/
theorem subsingleton_ext_blockDirectSum_one {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.FinitePresentation R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
      (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) 1) :=
  (ext_doubleBlockDirectSum_addEquivOneOfSmall S T A B).subsingleton_congr.mpr
    (subsingleton_target_block S T A B 1 h)

/-- Vanishing of `Extⁿ` between block direct sums when every `A i` is `n`-pseudocoherent. -/
theorem subsingleton_ext_blockDirectSum {R : Type u} [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] {n : ℕ}
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n)
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
      (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) n) :=
  (ext_doubleBlockDirectSum_addEquivOfSmall S T A B n hA).subsingleton_congr.mpr
    (subsingleton_target_block S T A B n h)

/-- Noetherian vanishing of `Extⁿ` between block direct sums for finitely generated `A i`. -/
theorem subsingleton_ext_blockDirectSum_of_noetherian
    {R : Type u} [Ring R] [Small.{v} R] [IsNoetherianRing R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.Finite R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, (S i →₀ A i))))
      (ModuleCat.of R (Shrink.{v} (⨁ j, (T j →₀ B j)))) n) :=
  (ext_doubleBlockDirectSum_addEquivOfSmall_of_noetherian S T A B n).subsingleton_congr.mpr
    (subsingleton_target_block S T A B n h)

/-- Convenience `Ext¹` vanishing across linear equivalences to block direct sums. -/
theorem subsingleton_ext_one_of_equiv_blockDirectSum {R : Type u} [Ring R] [Small.{v} R]
    {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (S : ι₁ → Type v) (T : ι₂ → Type v) (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, Module.FinitePresentation R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (e₁ : M₁ ≃ₗ[R] ⨁ i, (S i →₀ A i)) (e₂ : M₂ ≃ₗ[R] ⨁ j, (T j →₀ B j))
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1)) :
    Subsingleton (Ext.{v} (ModuleCat.of R M₁) (ModuleCat.of R M₂) 1) := by
  let iso₁ := (e₁.trans (Shrink.linearEquiv R _).symm).toModuleIso
  let iso₂ := (e₂.trans (Shrink.linearEquiv R _).symm).toModuleIso
  exact (TauCeti.extAddEquivOfIso iso₁ iso₂ 1).subsingleton_congr.mpr
    (subsingleton_ext_blockDirectSum_one S T A B h)

/-- Convenience `Ext¹` vanishing across linear equivalences to `S₀ →₀ A₀` and `T₀ →₀ B₀`. -/
theorem subsingleton_ext_one_of_equiv_finsupp {R : Type u} [Ring R] [Small.{v} R]
    {M₁ M₂ S₀ T₀ A₀ B₀ : Type v}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup A₀] [Module R A₀] [Module.FinitePresentation R A₀]
    [AddCommGroup B₀] [Module R B₀]
    (e₁ : M₁ ≃ₗ[R] (S₀ →₀ A₀)) (e₂ : M₂ ≃ₗ[R] (T₀ →₀ B₀))
    (h : Subsingleton (Ext.{v} (ModuleCat.of R A₀) (ModuleCat.of R B₀) 1)) :
    Subsingleton (Ext.{v} (ModuleCat.of R M₁) (ModuleCat.of R M₂) 1) := by
  classical
  exact subsingleton_ext_one_of_equiv_blockDirectSum (fun _ : PUnit.{1} ↦ S₀)
    (fun _ : PUnit.{1} ↦ T₀) (fun _ : PUnit.{1} ↦ A₀) (fun _ : PUnit.{1} ↦ B₀)
    (e₁.trans (DirectSum.lid R (S₀ →₀ A₀) PUnit.{1}).symm)
    (e₂.trans (DirectSum.lid R (T₀ →₀ B₀) PUnit.{1}).symm) (fun _ _ ↦ h)

/-- Counterexample showing that finite generation of each `A i` alone does not suffice for
`Ext¹` block direct-sum commutation over non-Noetherian rings: over `Ext.evConstSubring`, the
singleton family `A _ = evConstSubring ⧸ finSuppIdeal` is finitely generated and satisfies
`Ext¹(A i, B j) = 0` for every `j : ℕ` (`B = EvConstEvalMod`), yet
`Ext¹(⨁ i, (PUnit →₀ A i), ⨁ j, (PUnit →₀ B j))` is nontrivial. -/
theorem blockExtOne_finite_not_finitePresentation_counterexample :
    let R := Ext.evConstSubring
    let A : PUnit.{1} → Type := fun _ ↦ Ext.evConstSubring ⧸ Ext.finSuppIdeal
    let B : ℕ → Type := Ext.EvConstEvalMod
    let S : PUnit.{1} → Type := fun _ ↦ PUnit.{1}
    let T : ℕ → Type := fun _ ↦ PUnit.{1}
    (∀ i, Module.Finite R (A i)) ∧
      (∀ i j, Subsingleton (Ext.{0} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1)) ∧
      Nontrivial (Ext.{0} (ModuleCat.of R (⨁ i, (S i →₀ A i)))
        (ModuleCat.of R (⨁ j, (T j →₀ B j))) 1) := by
  classical
  intro R A B S T
  refine ⟨fun _ ↦ Ext.finite_evConstSubring_quotient,
    fun _ j ↦ Ext.subsingleton_ext_evConstQuot_evalMod_one j, ?_⟩
  let eL : (⨁ i : PUnit.{1}, (S i →₀ A i)) ≃ₗ[R] A PUnit.unit :=
    (DirectSum.lid R (S PUnit.unit →₀ A PUnit.unit) PUnit.{1}).trans
      (Finsupp.uniqueLinearEquiv R (A PUnit.unit) PUnit.unit)
  let eR : (⨁ j : ℕ, (T j →₀ B j)) ≃ₗ[R] ⨁ j : ℕ, B j :=
    directSumCongrLinearEquiv fun j ↦ Finsupp.uniqueLinearEquiv R (B j) PUnit.unit
  have hnot : ¬ Subsingleton (Ext.{0} (ModuleCat.of R (⨁ i, (S i →₀ A i)))
      (ModuleCat.of R (⨁ j, (T j →₀ B j))) 1) := fun hsub ↦
    Ext.not_subsingleton_ext_evConstQuot_directSum_one
      ((TauCeti.extAddEquivOfIso eL.toModuleIso eR.toModuleIso 1).subsingleton_congr.mp hsub)
  exact not_subsingleton_iff_nontrivial.mp hnot

end BlockDirectSumExt

section SplittingAndBlockAzumaya

variable {R : Type u} [Ring R]

/-- Any submodule `Lbar ≤ Q` with `Ext¹(Q ⧸ Lbar, Lbar) = 0` admits a complement in `Q`. -/
lemma exists_isCompl_of_ext_eq_zero [Small.{v} R] {Q : Type v} [AddCommGroup Q] [Module R Q]
    (Lbar : Submodule R Q)
    (hExt : Subsingleton (Ext.{v} (ModuleCat.of R (Q ⧸ Lbar)) (ModuleCat.of R Lbar) 1)) :
    ∃ Nbar : Submodule R Q, IsCompl Lbar Nbar := by
  let SC := ShortComplex.moduleCatMk Lbar.subtype Lbar.mkQ
    (LinearMap.exact_subtype_mkQ Lbar).linearMap_comp_eq_zero
  have hSC : SC.ShortExact := ModuleCat.shortComplex_shortExact SC
    (LinearMap.exact_subtype_mkQ Lbar) Lbar.injective_subtype Lbar.mkQ_surjective
  obtain ⟨ψ, hψ⟩ := hSC.moduleCat_exists_comp_eq_of_ext_eq_zero
    (fun x ↦ @Subsingleton.elim _ hExt x 0) (LinearMap.id : ↥Lbar →ₗ[R] ↥Lbar)
  let ψ' : Q →ₗ[R] ↥Lbar := ψ
  refine ⟨LinearMap.ker ψ', Submodule.disjoint_def.mpr fun x hxL hxN ↦ ?_,
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun q ↦ ?_)⟩
  · have h2 : ψ' (Lbar.subtype ⟨x, hxL⟩) = ⟨x, hxL⟩ := LinearMap.congr_fun hψ ⟨x, hxL⟩
    rw [Submodule.subtype_apply, LinearMap.mem_ker.mp hxN] at h2
    exact congrArg Subtype.val h2.symm
  · have hq2 : q - Lbar.subtype (ψ' q) ∈ LinearMap.ker ψ' := by
      rw [LinearMap.mem_ker, map_sub, show ψ' (Lbar.subtype (ψ' q)) = ψ' q from
        LinearMap.congr_fun hψ (ψ' q), sub_self]
    exact (add_sub_cancel (Lbar.subtype (ψ' q)) q).symm ▸ Submodule.add_mem_sup (ψ' q).2 hq2

/-- Identification `(B.subtype).comap A ≃ₗ[R] A` when `A ≤ B`. -/
noncomputable def comapSubmoduleLEquiv {M : Type v} [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (hAB : A ≤ B) : Submodule.comap B.subtype A ≃ₗ[R] ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, hAB x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equality of comparable submodules from a subsingleton quotient `B / A`. -/
lemma eq_of_le_of_subsingleton_quot {M : Type v} [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (hAB : A ≤ B) (hsub : Subsingleton (↥B ⧸ Submodule.comap B.subtype A)) :
    A = B := by
  refine le_antisymm hAB fun x hxB ↦ ?_
  have hx0 : (Submodule.Quotient.mk ⟨x, hxB⟩ : ↥B ⧸ Submodule.comap B.subtype A) = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (Submodule.comap B.subtype A)).mp hx0

/-- If `K < L < N` satisfies `Ext¹(N / L, L / K) = 0`, then there exists an intermediate
submodule `K < N' < N` swapping the subquotients: `N' / K ≃ N / L` and `N / N' ≃ L / K`. -/
lemma exists_submodule_swap_of_ext_eq_zero [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]
    (K L N : Submodule R M) (hKL : K < L) (hLN : L < N)
    (hExt : Subsingleton
      (Ext.{v} (ModuleCat.of R (↥N ⧸ Submodule.comap N.subtype L))
        (ModuleCat.of R (↥L ⧸ Submodule.comap L.subtype K)) 1)) :
    ∃ N' : Submodule R M, K < N' ∧ N' < N ∧
      Nonempty ((↥N' ⧸ Submodule.comap N'.subtype K) ≃ₗ[R] (↥N ⧸ Submodule.comap N.subtype L)) ∧
      Nonempty ((↥N ⧸ Submodule.comap N.subtype N') ≃ₗ[R] (↥L ⧸ Submodule.comap L.subtype K)) := by
  let K_in_N := Submodule.comap N.subtype K
  let L_in_N := Submodule.comap N.subtype L
  let Q := ↥N ⧸ K_in_N
  let p : ↥N →ₗ[R] Q := K_in_N.mkQ
  let Lbar : Submodule R Q := L_in_N.map p
  let eLbar : ↥Lbar ≃ₗ[R] ↥L ⧸ Submodule.comap L.subtype K := by
    let f : ↥L_in_N →ₗ[R] Q := p.comp L_in_N.subtype
    have hker : LinearMap.ker f = Submodule.comap L_in_N.subtype K_in_N := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have hrf : LinearMap.range f = Lbar := by
      ext q
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩⟩
    have eRange : (↥L_in_N ⧸ Submodule.comap L_in_N.subtype K_in_N) ≃ₗ[R] ↥Lbar :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrf))
    let eLN := comapSubmoduleLEquiv hLN.le
    have hmap : Submodule.map eLN.toLinearMap (Submodule.comap L_in_N.subtype K_in_N) =
        Submodule.comap L.subtype K := by
      ext x
      constructor
      · rintro ⟨_, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨⟨x.1, hLN.le x.2⟩, x.2⟩, hx, Subtype.ext rfl⟩
    exact eRange.symm.trans (Submodule.Quotient.equiv _ _ eLN hmap)
  let eQLbar : (Q ⧸ Lbar) ≃ₗ[R] ↥N ⧸ L_in_N :=
    Submodule.quotientQuotientEquivQuotient K_in_N L_in_N (Submodule.comap_mono hKL.le)
  have hExtQ : Subsingleton (Ext.{v} (ModuleCat.of R (Q ⧸ Lbar)) (ModuleCat.of R Lbar) 1) :=
    (TauCeti.extAddEquivOfIso eQLbar.toModuleIso eLbar.toModuleIso 1).subsingleton_congr.mpr hExt
  obtain ⟨Nbar, hCompl⟩ := exists_isCompl_of_ext_eq_zero Lbar hExtQ
  have eNbar : ↥Nbar ≃ₗ[R] ↥N ⧸ L_in_N :=
    (Submodule.quotientEquivOfIsCompl Lbar Nbar hCompl).symm.trans eQLbar
  have eQNbar : (Q ⧸ Nbar) ≃ₗ[R] ↥L ⧸ Submodule.comap L.subtype K :=
    (Submodule.quotientEquivOfIsCompl Nbar Lbar hCompl.symm).trans eLbar
  let N' : Submodule R M := (Nbar.comap p).map N.subtype
  have hN'N : N' ≤ N := Submodule.map_subtype_le N _
  have hKN' : K ≤ N' := fun x hxK ↦ by
    have hp0 : K_in_N.mkQ ⟨x, (hKL.le.trans hLN.le) hxK⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero K_in_N).mpr hxK
    refine ⟨⟨x, (hKL.le.trans hLN.le) hxK⟩, ?_, rfl⟩
    change K_in_N.mkQ ⟨x, _⟩ ∈ Nbar
    rw [hp0]
    exact Nbar.zero_mem
  have hN'comap : N'.comap N.subtype = Nbar.comap p :=
    Submodule.comap_map_eq_of_injective N.injective_subtype _
  have hKN'_lt : K < N' := lt_of_le_of_ne hKN' fun heq ↦ by
    have hKeq : K_in_N = Nbar.comap p := by dsimp [K_in_N]; rw [heq, hN'comap]
    have hNbar_bot : Nbar = ⊥ := by
      rw [← Submodule.map_comap_eq_of_surjective K_in_N.mkQ_surjective Nbar]
      change (Nbar.comap p).map p = ⊥
      rw [← hKeq]; exact Submodule.mkQ_map_self _
    have : Subsingleton ↥Nbar := by rw [hNbar_bot]; infer_instance
    exact hLN.ne (eq_of_le_of_subsingleton_quot hLN.le eNbar.symm.subsingleton)
  have hN'N_lt : N' < N := lt_of_le_of_ne hN'N fun heq ↦ by
    have hNeq : Nbar.comap p = ⊤ := by rw [← hN'comap, heq, Submodule.comap_subtype_self]
    have hNbar_top : Nbar = ⊤ := by
      rw [← Submodule.map_comap_eq_of_surjective K_in_N.mkQ_surjective Nbar]
      change (Nbar.comap p).map p = ⊤
      rw [hNeq, Submodule.map_top, LinearMap.range_eq_top]; exact K_in_N.mkQ_surjective
    have hLbar_bot : Lbar = ⊥ := by have h := hCompl.disjoint; rwa [hNbar_top, disjoint_top] at h
    have : Subsingleton ↥Lbar := by rw [hLbar_bot]; infer_instance
    exact hKL.ne (eq_of_le_of_subsingleton_quot hKL.le eLbar.symm.subsingleton)
  have eBot : (↥N' ⧸ Submodule.comap N'.subtype K) ≃ₗ[R] ↥N ⧸ L_in_N := by
    let e1 := comapSubmoduleLEquiv hN'N
    have hmap : Submodule.map e1.toLinearMap (Submodule.comap (N'.comap N.subtype).subtype K_in_N) =
        Submodule.comap N'.subtype K := by
      ext x
      constructor
      · rintro ⟨_, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨⟨x.1, hN'N x.2⟩, x.2⟩, hx, Subtype.ext rfl⟩
    let p' : ↥(N'.comap N.subtype) →ₗ[R] ↥Nbar :=
      (p.comp (N'.comap N.subtype).subtype).codRestrict Nbar fun x ↦ by
        change p x.1 ∈ Nbar; change x.1 ∈ Nbar.comap p; rw [← hN'comap]; exact x.2
    have hp'_surj : Function.Surjective p' := fun ⟨q, hq⟩ ↦ by
      obtain ⟨n, rfl⟩ := K_in_N.mkQ_surjective q
      exact ⟨⟨n, by rw [hN'comap]; exact hq⟩, Subtype.ext rfl⟩
    have hp'_ker : LinearMap.ker p' = Submodule.comap (N'.comap N.subtype).subtype K_in_N := by
      ext x; exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero K_in_N)
    exact (Submodule.Quotient.equiv _ _ e1 hmap).symm.trans
      ((Submodule.quotEquivOfEq _ _ hp'_ker.symm).trans
        ((p'.quotKerEquivOfSurjective hp'_surj).trans eNbar))
  have eTop : (↥N ⧸ Submodule.comap N.subtype N') ≃ₗ[R] (↥L ⧸ Submodule.comap L.subtype K) := by
    let q : ↥N →ₗ[R] Q ⧸ Nbar := Nbar.mkQ.comp p
    have hq_ker : LinearMap.ker q = Submodule.comap N.subtype N' := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, hN'comap]
    exact (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans
      ((q.quotKerEquivOfSurjective (Nbar.mkQ_surjective.comp K_in_N.mkQ_surjective)).trans eQNbar)
  exact ⟨N', hKN'_lt, hN'N_lt, ⟨eBot⟩, ⟨eTop⟩⟩

/-- Splitting `(α ⊕ β →₀ N) ≃ₗ[R] (α →₀ N) × (β →₀ N)`. -/
noncomputable def finsuppSumLEquivProd {α β N : Type*}
    [AddCommMonoid N] [Module R N] :
    (α ⊕ β →₀ N) ≃ₗ[R] (α →₀ N) × (β →₀ N) where
  toFun f := (f.comapDomain Sum.inl Sum.inl_injective.injOn,
    f.comapDomain Sum.inr Sum.inr_injective.injOn)
  invFun p := p.1.mapDomain Sum.inl + p.2.mapDomain Sum.inr
  left_inv f := by
    ext (a | b)
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range]
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range]
  right_inv p := by
    ext x
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range]
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range]
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp

/-- Congruence of `Finset`-indexed block direct sums under equal supports and index families. -/
noncomputable def blockDirectSumOfEq {Ω : Type w} (Δ : Ω → Type v)
    [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    {s₁ s₂ : Finset Ω} (hs : s₁ = s₂) {I₁ I₂ : Ω → Type v} (hI : I₁ = I₂) :
    let _ : DecidableEq Ω := Classical.decEq Ω
    (⨁ ω : ↥s₁, (I₁ ω.1 →₀ Δ ω.1)) ≃ₗ[R]
      let _ : DecidableEq Ω := Classical.decEq Ω
      ⨁ ω : ↥s₂, (I₂ ω.1 →₀ Δ ω.1) := by
  subst hs hI; exact LinearEquiv.refl R _

/-- Reindexing isomorphism merging a single block `J →₀ Δ ω₀` with a block direct sum over `s`. -/
noncomputable def blockDirectSumProdEquivInsert {Ω : Type w} [DecidableEq Ω] (Δ : Ω → Type v)
    [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    (s : Finset Ω) (I : Ω → Type v) (ω₀ : Ω) (J : Type v) :
    ((J →₀ Δ ω₀) × ⨁ ω : ↥s, (I ω.1 →₀ Δ ω.1)) ≃ₗ[R]
      ⨁ ω : ↥(insert ω₀ s),
        ((if ω.1 = ω₀ then if ω₀ ∈ s then J ⊕ I ω₀ else J else I ω.1) →₀ Δ ω.1) := by
  classical
  let I' : Ω → Type v := fun ω ↦
    if ω = ω₀ then if ω₀ ∈ s then J ⊕ I ω₀ else J else I ω
  by_cases hmem : ω₀ ∈ s
  · have hs_eq : insert ω₀ s = s := Finset.insert_eq_of_mem hmem
    let eSet : ↥(insert ω₀ s) ≃ ↥s :=
      { toFun := fun x ↦ ⟨x.1, (Finset.ext_iff.mp hs_eq x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (Finset.ext_iff.mp hs_eq x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eq0 := DirectSum.lequivCongrLeft R (M := fun ω : ↥(insert ω₀ s) ↦ I' ω.1 →₀ Δ ω.1) eSet
    let eSwap : Option {ω : ↥s // ω.1 ≠ ω₀} ≃ ↥s :=
      { toFun := fun | none => ⟨ω₀, hmem⟩ | some x => x.1
        invFun := fun ω ↦ if h : ω.1 = ω₀ then none else some ⟨ω, h⟩
        left_inv := fun | none => by simp | some x => by simp [x.2]
        right_inv := fun ω ↦ by
          dsimp only; split_ifs with h
          · exact Subtype.ext h.symm
          · rfl }
    let eqOpt := (DirectSum.lequivCongrLeft R (M := fun ω : ↥s ↦ I' ω.1 →₀ Δ ω.1)
      eSwap.symm).trans (DirectSum.lequivProdDirectSum R)
    let eqRest : (⨁ x : {ω : ↥s // ω.1 ≠ ω₀}, (I' x.1.1 →₀ Δ x.1.1)) ≃ₗ[R]
        ⨁ x : {ω : ↥s // ω.1 ≠ ω₀}, (I x.1.1 →₀ Δ x.1.1) :=
      directSumCongrLinearEquiv fun x ↦ Finsupp.domLCongr (Equiv.cast (by simp [I', x.2]))
    let eqHead : (I' ω₀ →₀ Δ ω₀) ≃ₗ[R] (J →₀ Δ ω₀) × (I ω₀ →₀ Δ ω₀) :=
      (Finsupp.domLCongr (Equiv.cast (by simp [I', hmem]))).trans finsuppSumLEquivProd
    let eqOptOrig := (DirectSum.lequivCongrLeft R (M := fun ω : ↥s ↦ I ω.1 →₀ Δ ω.1)
      eSwap.symm).trans (DirectSum.lequivProdDirectSum R)
    let eqProd := (LinearEquiv.prodAssoc R (J →₀ Δ ω₀) (I ω₀ →₀ Δ ω₀)
      (⨁ x : {ω : ↥s // ω.1 ≠ ω₀}, (I x.1.1 →₀ Δ x.1.1))).symm.trans
        (eqHead.symm.prodCongr eqRest.symm)
    exact ((LinearEquiv.refl R (J →₀ Δ ω₀)).prodCongr eqOptOrig).trans
      (eqProd.trans (eqOpt.symm.trans eq0.symm))
  · let eOpt : Option ↥s ≃ ↥(insert ω₀ s) :=
      { toFun := fun | none => ⟨ω₀, Finset.mem_insert_self ω₀ s⟩
                     | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        invFun := fun ω ↦ if h : ω.1 = ω₀ then none else
          some ⟨ω.1, (Finset.mem_insert.mp ω.2).resolve_left h⟩
        left_inv := fun
          | none => by simp
          | some x => by
            have hne : x.1 ≠ ω₀ := fun h ↦ hmem (h ▸ x.2)
            simp [hne]
        right_inv := fun ω ↦ by
          dsimp only; split_ifs with h
          · exact Subtype.ext h.symm
          · rfl }
    let eqOpt := (DirectSum.lequivCongrLeft R
      (M := fun ω : ↥(insert ω₀ s) ↦ I' ω.1 →₀ Δ ω.1) eOpt.symm).trans
        (DirectSum.lequivProdDirectSum R)
    let eqHead : (I' ω₀ →₀ Δ ω₀) ≃ₗ[R] (J →₀ Δ ω₀) :=
      Finsupp.domLCongr (Equiv.cast (by simp [I', hmem]))
    let eqRest : (⨁ x : ↥s, (I' x.1 →₀ Δ x.1)) ≃ₗ[R] ⨁ x : ↥s, (I x.1 →₀ Δ x.1) :=
      directSumCongrLinearEquiv fun x ↦
        Finsupp.domLCongr (Equiv.cast (by
          have hne : x.1 ≠ ω₀ := fun h ↦ hmem (h ▸ x.2)
          exact ite_eq_right hne))
    exact (eqHead.symm.prodCongr eqRest.symm).trans eqOpt.symm

private noncomputable def blockDirectSumFlattenEquiv {Ω : Type w} (Δ : Ω → Type v)
    [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)] (s : Finset Ω) (I : Ω → Type v) :
    (⨁ ω : ↥s, (I ω.1 →₀ Δ ω.1)) ≃ₗ[R]
      ⨁ p : (Σ a : Fin s.card, I ((Finset.equivFin s).symm a).1),
        Δ ((Finset.equivFin s).symm p.1).1 := by
  classical
  let eFin := Finset.equivFin s
  exact (DirectSum.lequivCongrLeft R eFin).trans <|
    (directSumCongrLinearEquiv fun a ↦
      finsuppLEquivDirectSum R (Δ (eFin.symm a).1) _).trans
      (DirectSum.sigmaLcurryEquiv R).symm

private lemma azumaya_fiber_cardinal {Ω : Type w} (Δ : Ω → Type v)
    [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    (hnoniso : ∀ ⦃ω₁ ω₂ : Ω⦄, ω₁ ≠ ω₂ → IsEmpty (Δ ω₁ ≃ₗ[R] Δ ω₂))
    (s : Finset Ω) (I : Ω → Type v) (ω : Ω) :
    let e := Finset.equivFin s
    let ι := Σ a : Fin s.card, I (e.symm a).1
    let G : ι → Type v := fun p ↦ Δ (e.symm p.1).1
    Cardinal.mk {p : ι // Nonempty (G p ≃ₗ[R] Δ ω)} =
      let _ := Classical.propDecidable; if ω ∈ s then Cardinal.mk (I ω) else 0 := by
  classical
  intro e ι G
  have hiff : ∀ ω' : Ω, Nonempty (Δ ω' ≃ₗ[R] Δ ω) ↔ ω' = ω := fun ω' ↦
    ⟨fun ⟨φ⟩ ↦ by_contra fun hne ↦ (hnoniso hne).false φ, fun h ↦ h ▸ ⟨LinearEquiv.refl R _⟩⟩
  by_cases hmem : ω ∈ s
  · rw [ite_eq_left hmem]
    let a₀ : Fin s.card := e ⟨ω, hmem⟩
    have ha₀ : (e.symm a₀).1 = ω := congrArg Subtype.val (e.symm_apply_apply ⟨ω, hmem⟩)
    have eq1 : {p : ι // Nonempty (G p ≃ₗ[R] Δ ω)} ≃ {p : ι // p.1 = a₀} :=
      Equiv.subtypeEquivRight fun p ↦ by
        rw [show Nonempty (G p ≃ₗ[R] Δ ω) ↔ (e.symm p.1).1 = ω from hiff _]
        exact ⟨fun h ↦ e.symm.injective (Subtype.ext (h.trans ha₀.symm)), fun h ↦ h ▸ ha₀⟩
    have eq2 : {p : ι // p.1 = a₀} ≃ I (e.symm a₀).1 :=
      { toFun := fun ⟨p, hp⟩ ↦ hp ▸ p.2
        invFun := fun i ↦ ⟨⟨a₀, i⟩, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ by dsimp at hp; subst hp; rfl
        right_inv := fun _ ↦ rfl }
    exact Cardinal.mk_congr ((eq1.trans eq2).trans (Equiv.cast (congrArg I ha₀)))
  · rw [ite_eq_right hmem]
    have : IsEmpty {p : ι // Nonempty (G p ≃ₗ[R] Δ ω)} := ⟨fun ⟨p, hp⟩ ↦
      hmem ((hiff _).mp hp ▸ (e.symm p.1).2)⟩
    exact Cardinal.mk_eq_zero _

/-- Krull–Schmidt–Azumaya uniqueness of multiplicities for block direct sums of pairwise
non-isomorphic modules with local endomorphism rings. -/
lemma azumaya_blockDirectSum_cardinal {Ω : Type w} (Δ : Ω → Type v)
    [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    (hloc : ∀ ω : Ω, IsLocalRing (Module.End R (Δ ω)))
    (hnoniso : ∀ ⦃ω₁ ω₂ : Ω⦄, ω₁ ≠ ω₂ → IsEmpty (Δ ω₁ ≃ₗ[R] Δ ω₂))
    (s₁ s₂ : Finset Ω) (I₁ I₂ : Ω → Type v)
    (e : (⨁ ω : ↥s₁, (I₁ ω.1 →₀ Δ ω.1)) ≃ₗ[R] ⨁ ω : ↥s₂, (I₂ ω.1 →₀ Δ ω.1)) (ω : Ω) :
    (let _ := Classical.propDecidable; if ω ∈ s₁ then Cardinal.mk (I₁ ω) else 0) =
      (let _ := Classical.propDecidable; if ω ∈ s₂ then Cardinal.mk (I₂ ω) else 0) := by
  classical
  let e₁ := Finset.equivFin s₁
  let e₂ := Finset.equivFin s₂
  let G₁ : (Σ a : Fin s₁.card, I₁ (e₁.symm a).1) → Type v := fun p ↦ Δ (e₁.symm p.1).1
  let G₂ : (Σ b : Fin s₂.card, I₂ (e₂.symm b).1) → Type v := fun q ↦ Δ (e₂.symm q.1).1
  let eFlat := (blockDirectSumFlattenEquiv Δ s₁ I₁).symm.trans
    (e.trans (blockDirectSumFlattenEquiv Δ s₂ I₂))
  have hG₁loc : ∀ p, IsLocalRing (Module.End R (G₁ p)) := fun p ↦ hloc _
  have hG₂ind : ∀ q, TauCeti.IsIndecomposableModule R (G₂ q) := fun q ↦
    have : IsLocalRing (Module.End R (G₂ q)) := hloc (e₂.symm q.1).1
    TauCeti.isIndecomposableModule_of_isLocalRing_end
  have hcard := Module.cardinal_eq_of_infinite_directSum eFlat hG₁loc hG₂ind (Δ ω)
  rw [← azumaya_fiber_cardinal Δ hnoniso s₁ I₁ ω, ← azumaya_fiber_cardinal Δ hnoniso s₂ I₂ ω]
  exact hcard

end SplittingAndBlockAzumaya

end Papers.arxiv_2401_10069

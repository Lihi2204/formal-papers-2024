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

public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Artinian.Ring
public import Papers.arxiv_2411_12410.BasicProperties

import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import PaperLib.RingTheory.SimpleModule.Socle
import Mathlib.Algebra.Field.Opposite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Quasi-Tight Structure Lemmas (Lemmas 4.10 and 4.11)

Formalizes Lemmas 4.10 and 4.11 from Section 4.1 of Nasief Khlaif and Mohammad Saleh, *Further
Notes on Tightness* (`arXiv:2411.12410`), in both left-module form over `[Ring R]` and
right-module form over `Rᵐᵒᵖ`, together with multiplicity invariance for arbitrary direct sums of
simple modules and arbitrary projective decompositions over Artinian rings.

## Main declarations

* Lemma 4.10 (`lem_4_10_equiv_of_relQuasiTight`, `lem_4_10_right`): finitely generated modules
  over an Artinian ring that are mutually quasi tight with isomorphic socles are isomorphic.
* Universe-transfer helpers for indecomposable projectives
  (`isUniform_and_isRelQuasiTight_of_isIndecomposableModule`,
  `forall_indecomposable_projective_of_type_max`).
* Lemma 4.11 (`lem_4_11_1`, `lem_4_11_2`, `lem_4_11_3`, `lem_4_11`, and `*_right` counterparts):
  over an Artinian ring whose indecomposable projectives are uniform and quasi `R`-tight, every
  simple module is isomorphic to the socle of an indecomposable projective and embeds in `Soc(R)`,
  and any two projective modules (even infinitely generated and across arbitrary universes) with
  isomorphic socles are isomorphic.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Section 4.1, Lemma 4.10 (lines 303–309), Lemma 4.11 (lines 311–322).
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w w'

/-! ### Uniformity and Socle Preliminaries -/

private lemma isIndecomposableModule_of_isUniform {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : Module.IsUniform R M) :
    TauCeti.IsIndecomposableModule R M := by
  obtain ⟨hnt, hinf⟩ := Module.isUniform_iff_inf_ne_bot.mp hM
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine ⟨hnt, fun A B hAB ↦ ?_⟩
  by_cases hA : A = ⊥
  · exact Or.inl hA
  · by_cases hB : B = ⊥
    · exact Or.inr hB
    · exact False.elim (hinf hA hB hAB.inf_eq_bot)

private lemma isSimpleModule_socle_of_isUniform_of_isArtinian {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] [IsArtinian R M] (hM : Module.IsUniform R M) :
    IsSimpleModule R (TauCeti.socle R M) := by
  have hess : IsEssentialEmbedding (TauCeti.socle R M).subtype := .mk Subtype.val_injective
    (by rw [Submodule.range_subtype]; exact TauCeti.isEssential_socle R M)
  exact (isIndecomposableModule_of_isUniform
    ((isUniform_iff_of_isEssentialEmbedding hess).mpr hM)).isSimpleModule

private lemma isUniform_of_linearEquiv {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : Module.IsUniform R M) : Module.IsUniform R N :=
  (isUniform_iff_of_isEssentialEmbedding (isEssentialEmbedding_of_linearEquiv e)).mp hM

private lemma exists_linearEquiv_envelopes_of_socle_equiv {R : Type u} {M : Type v} {N : Type w}
    {EM : Type (max u v)} {EN : Type (max u w)} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] [AddCommGroup N] [Module R N] [IsArtinian R N] [AddCommGroup EM] [Module R EM]
    [AddCommGroup EN] [Module R EN] {εM : M →ₗ[R] EM} {εN : N →ₗ[R] EN}
    (hεM : TauCeti.IsInjectiveEnvelope εM) (hεN : TauCeti.IsInjectiveEnvelope εN)
    (esoc : TauCeti.socle R M ≃ₗ[R] TauCeti.socle R N) : Nonempty (EM ≃ₗ[R] EN) := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  have : Small.{max u w} R := ⟨ULift.{w} R, ⟨Equiv.ulift.symm⟩⟩
  have hM_soc : TauCeti.IsInjectiveEnvelope (εM ∘ₗ (TauCeti.socle R M).subtype) :=
    hεM.comp Subtype.val_injective
      (by rw [Submodule.range_subtype]; exact TauCeti.isEssential_socle R M)
  have hN_soc0 : TauCeti.IsInjectiveEnvelope (εN ∘ₗ (TauCeti.socle R N).subtype) :=
    hεN.comp Subtype.val_injective
      (by rw [Submodule.range_subtype]; exact TauCeti.isEssential_socle R N)
  have hN_soc :
      TauCeti.IsInjectiveEnvelope ((εN ∘ₗ (TauCeti.socle R N).subtype) ∘ₗ esoc.toLinearMap) :=
    hN_soc0.comp esoc.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨eE, _⟩ := hM_soc.exists_linearEquiv hN_soc
  exact ⟨eE⟩

private lemma exists_injective_of_isRelQuasiTight_of_isEssentialEmbedding
    {R : Type u} {M : Type v} {N : Type w} {E : Type (max u v)} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]
    (hMN : IsRelQuasiTight R M N) {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε)
    {f : N →ₗ[R] E} (hf : IsEssentialEmbedding f) :
    ∃ g : N →ₗ[R] M, Function.Injective g := by
  rw [isRelQuasiTight_def] at hMN
  let q : (N ⧸ (⊥ : Submodule R N)) ≃ₗ[R] N := Submodule.quotEquivOfEqBot ⊥ rfl
  obtain ⟨g₀, hg₀⟩ := hMN hε ⊥
    ⟨f ∘ₗ q.toLinearMap, hf.comp (isEssentialEmbedding_of_linearEquiv q)⟩
  exact ⟨g₀ ∘ₗ q.symm.toLinearMap, hg₀.comp q.symm.injective⟩

/-! ### Lemma 4.10 -/

/-- **Lemma 4.10** (`paper.tex` lines 303–309, left-module version): finitely generated modules
`M` and `N` over a left Artinian ring `R` that are mutually quasi tight and have isomorphic socles
are isomorphic. -/
theorem lem_4_10_equiv_of_relQuasiTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hMN : IsRelQuasiTight R M N) (hNM : IsRelQuasiTight R N M)
    (hsoc : Nonempty (TauCeti.socle R M ≃ₗ[R] TauCeti.socle R N)) :
    Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨esoc⟩ := hsoc
  obtain ⟨EM, _, _, εM, hεM⟩ := exists_isInjectiveEnvelope_max R M
  obtain ⟨EN, _, _, εN, hεN⟩ := exists_isInjectiveEnvelope_max R N
  obtain ⟨eE⟩ := exists_linearEquiv_envelopes_of_socle_equiv hεM hεN esoc
  have hf_ess : IsEssentialEmbedding (eE.symm.toLinearMap ∘ₗ εN) :=
    (isEssentialEmbedding_of_linearEquiv eE.symm).comp (.mk hεN.injective hεN.isEssential_range)
  have hg_ess : IsEssentialEmbedding (eE.toLinearMap ∘ₗ εM) :=
    (isEssentialEmbedding_of_linearEquiv eE).comp (.mk hεM.injective hεM.isEssential_range)
  obtain ⟨f, hf⟩ := exists_injective_of_isRelQuasiTight_of_isEssentialEmbedding hMN hεM hf_ess
  obtain ⟨g, hg⟩ := exists_injective_of_isRelQuasiTight_of_isEssentialEmbedding hNM hεN hg_ess
  have hbij : Function.Bijective (g ∘ₗ f) :=
    IsArtinian.bijective_of_injective_endomorphism (g ∘ₗ f) (hg.comp hf)
  exact ⟨LinearEquiv.ofBijective g ⟨hg, fun y ↦ let ⟨x, hx⟩ := hbij.2 y; ⟨f x, hx⟩⟩⟩

/-- **Lemma 4.10 (right-module version)** (`paper.tex` lines 303–309): finitely generated right
`R`-modules over a right Artinian ring `R` that are mutually quasi tight with isomorphic socles
are isomorphic. -/
theorem lem_4_10_right {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [IsArtinianRing Rᵐᵒᵖ] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N]
    (hMN : IsRelQuasiTight Rᵐᵒᵖ M N) (hNM : IsRelQuasiTight Rᵐᵒᵖ N M)
    (hsoc : Nonempty (TauCeti.socle Rᵐᵒᵖ M ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ N)) :
    Nonempty (M ≃ₗ[Rᵐᵒᵖ] N) :=
  lem_4_10_equiv_of_relQuasiTight (R := Rᵐᵒᵖ) hMN hNM hsoc

/-! ### Multiplicity Invariance and Projective Decomposition Helpers for Lemma 4.11 -/

private def eqCastLinearEquiv (R : Type u) [Ring R] {C : Type*} (M : C → Type*)
    [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)] {c₁ c₂ : C} (h : c₁ = c₂) :
    M c₁ ≃ₗ[R] M c₂ :=
  match c₂, h with
  | _, rfl => LinearEquiv.refl R (M c₁)

private lemma eqCastLinearEquiv_symm_apply (R : Type u) [Ring R] {C : Type*} (M : C → Type*)
    [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)] {c₁ c₂ : C} (h : c₁ = c₂) (x : M c₁) :
    eqCastLinearEquiv R M h.symm (eqCastLinearEquiv R M h x) = x := by subst h; rfl

private lemma mem_support_of_lapply_comp_lsingle_ne_zero {R : Type u} {U : Type u}
    {X : Type v} {Y : Type w} [Ring R] [AddCommGroup U] [Module R U] [IsSimpleModule R U]
    {u₀ : U} (hu₀ : u₀ ≠ 0) (ψ : (X →₀ U) →ₗ[R] (Y →₀ U)) (x : X) (y : Y)
    (hne : Finsupp.lapply y ∘ₗ ψ ∘ₗ Finsupp.lsingle x ≠ 0) :
    y ∈ (ψ (Finsupp.single x u₀)).support := by
  have hspan : Submodule.span R ({u₀} : Set U) = ⊤ := IsSimpleModule.span_singleton_eq_top R hu₀
  rw [Finsupp.mem_support_iff]
  refine fun h0 ↦ hne (LinearMap.ext fun u ↦ ?_)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; trivial : u ∈ _)
  change (ψ (Finsupp.single x (r • u₀))) y = 0
  rw [← Finsupp.smul_single, map_smul, Finsupp.coe_smul, Pi.smul_apply, h0, smul_zero]

private noncomputable def endCol {R : Type u} {U : Type u} {X : Type v} {Y : Type w} [Ring R]
    [AddCommGroup U] [Module R U] [IsSimpleModule R U] {u₀ : U} (hu₀ : u₀ ≠ 0)
    (ψ : (X →₀ U) →ₗ[R] (Y →₀ U)) (x : X) : Y →₀ (Module.End R U)ᵐᵒᵖ := by
  classical
  exact
    { support := (ψ (Finsupp.single x u₀)).support.filter fun y ↦
        MulOpposite.op (Finsupp.lapply y ∘ₗ ψ ∘ₗ Finsupp.lsingle x) ≠ 0
      toFun := fun y ↦ MulOpposite.op (Finsupp.lapply y ∘ₗ ψ ∘ₗ Finsupp.lsingle x)
      mem_support_toFun := fun y ↦ by
        simp only [Finset.mem_filter, ne_eq, and_iff_right_iff_imp]
        exact fun hne ↦ mem_support_of_lapply_comp_lsingle_ne_zero hu₀ ψ x y
          fun h0 ↦ hne (congrArg MulOpposite.op h0) }

private lemma linearCombination_endCol_comp {R : Type u} {U : Type u} {X : Type v} {Y : Type w}
    [Ring R] [AddCommGroup U] [Module R U] [IsSimpleModule R U] {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : (X →₀ U) ≃ₗ[R] (Y →₀ U)) (x : X) :
    Finsupp.linearCombination (Module.End R U)ᵐᵒᵖ (endCol hu₀ e.symm.toLinearMap)
        (endCol hu₀ e.toLinearMap x) = Finsupp.single x 1 := by
  classical
  have hspan : Submodule.span R ({u₀} : Set U) = ⊤ := IsSimpleModule.span_singleton_eq_top R hu₀
  ext x'
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hsum : (∑ y ∈ (endCol hu₀ e.toLinearMap x).support,
      (endCol hu₀ e.toLinearMap x y • endCol hu₀ e.symm.toLinearMap y) x') =
      ∑ y ∈ (e (Finsupp.single x u₀)).support,
        (endCol hu₀ e.toLinearMap x y • endCol hu₀ e.symm.toLinearMap y) x' :=
    Finset.sum_subset (fun _ hy ↦ (Finset.mem_filter.mp hy).1) fun _ _ hny ↦ by
      simp [Finsupp.notMem_support_iff.mp hny]
  rw [hsum]
  let opAdd : Module.End R U ≃+ (Module.End R U)ᵐᵒᵖ := MulOpposite.opAddEquiv
  have hentry : ∀ y, (endCol hu₀ e.toLinearMap x y • endCol hu₀ e.symm.toLinearMap y) x' =
      opAdd ((Finsupp.lapply x' ∘ₗ e.symm.toLinearMap ∘ₗ Finsupp.lsingle y) ∘ₗ
        (Finsupp.lapply y ∘ₗ e.toLinearMap ∘ₗ Finsupp.lsingle x)) := fun y ↦ by
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, endCol, Finsupp.coe_mk]
    exact (MulOpposite.op_mul _ _).symm
  simp_rw [hentry, ← map_sum opAdd]
  have hrhs : (Finsupp.single x (1 : (Module.End R U)ᵐᵒᵖ)) x' =
      opAdd (if x = x' then (1 : Module.End R U) else 0) := by
    by_cases hx : x = x' <;> simp [hx, opAdd]
  rw [hrhs]; apply congrArg opAdd; ext u
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lapply_apply]
  change (∑ c ∈ (e (Finsupp.single x u₀)).support, Finsupp.lapply (R := R) x'
    (e.symm.toLinearMap (Finsupp.single c ((e (Finsupp.single x u)) c)))) = _
  rw [← map_sum (Finsupp.lapply (R := R) x'), ← map_sum e.symm.toLinearMap]
  have hsupp_sub : (e (Finsupp.single x u)).support ⊆ (e (Finsupp.single x u₀)).support := by
    intro y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; trivial : u ∈ _)
    rw [← Finsupp.smul_single, map_smul] at hy; exact Finsupp.support_smul hy
  have hsum_u : ∑ y ∈ (e (Finsupp.single x u₀)).support,
      Finsupp.single y ((e (Finsupp.single x u)) y) = e (Finsupp.single x u) := by
    conv_rhs => rw [← Finsupp.sum_single (e (Finsupp.single x u)), Finsupp.sum]
    exact (Finset.sum_subset hsupp_sub fun _ _ hny ↦ by
      rw [Finsupp.notMem_support_iff.mp hny, Finsupp.single_zero]).symm
  rw [hsum_u]; change (e.symm (e (Finsupp.single x u))) x' = _; rw [e.symm_apply_apply]
  split_ifs with hx <;> simp [hx]

private lemma nonempty_equiv_of_finsupp_simple_equiv {R : Type u} {U : Type u}
    {A : Type v} {B : Type w} [Ring R] [AddCommGroup U] [Module R U] [IsSimpleModule R U]
    (Φ : (A →₀ U) ≃ₗ[R] (B →₀ U)) : Nonempty (A ≃ B) := by
  classical
  let D := (Module.End R U)ᵐᵒᵖ
  have : Nontrivial U := IsSimpleModule.nontrivial R U
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  let F : (A →₀ D) →ₗ[D] (B →₀ D) := Finsupp.linearCombination D (endCol hu₀ Φ.toLinearMap)
  let G : (B →₀ D) →ₗ[D] (A →₀ D) := Finsupp.linearCombination D (endCol hu₀ Φ.symm.toLinearMap)
  have hGF_id : G ∘ₗ F = LinearMap.id := Finsupp.lhom_ext' fun a ↦ LinearMap.ext fun d ↦ by
    change G (F (Finsupp.single a d)) = Finsupp.single a d
    rw [← mul_one d, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
      Finsupp.linearCombination_single, one_smul]
    exact congrArg (d • ·) (linearCombination_endCol_comp hu₀ Φ a)
  have hFG_id : F ∘ₗ G = LinearMap.id := Finsupp.lhom_ext' fun b ↦ LinearMap.ext fun d ↦ by
    change F (G (Finsupp.single b d)) = Finsupp.single b d
    rw [← mul_one d, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
      Finsupp.linearCombination_single, one_smul]
    exact congrArg (d • ·) (linearCombination_endCol_comp hu₀ Φ.symm b)
  let eD : (A →₀ D) ≃ₗ[D] (B →₀ D) := LinearEquiv.ofLinearMap F G hFG_id hGF_id
  exact ⟨(Module.Basis.ofRepr (LinearEquiv.refl D (A →₀ D))).indexEquiv
    (Module.Basis.ofRepr eD)⟩

private noncomputable def isotypicFiberEquiv {R : Type u} {C : Type*} {A : Type v}
    [Ring R] {U : C → Type u} [∀ c, AddCommGroup (U c)] [∀ c, Module R (U c)]
    [∀ c, IsSimpleModule R (U c)]
    (hU : ∀ c₁ c₂, Nonempty (U c₁ ≃ₗ[R] U c₂) → c₁ = c₂)
    (cA : A → C) (c : C) :
    ({a : A // cA a = c} →₀ U c) ≃ₗ[R] isotypicComponent R (Π₀ a : A, U (cA a)) (U c) := by
  classical
  let ιFun (f : {a : A // cA a = c} →₀ U c) : Π₀ a : A, U (cA a) :=
    DFinsupp.mk (f.support.map ⟨Subtype.val, Subtype.val_injective⟩)
      fun a ↦ if h : cA a.1 = c then eqCastLinearEquiv R U h.symm (f ⟨a.1, h⟩) else 0
  have hιFun : ∀ (f : {a : A // cA a = c} →₀ U c) (i : A), ιFun f i =
      if h : cA i = c then eqCastLinearEquiv R U h.symm (f ⟨i, h⟩) else 0 := fun f i ↦ by
    simp only [ιFun, DFinsupp.mk_apply, Finset.mem_map, Function.Embedding.coeFn_mk,
      Subtype.exists]
    split_ifs with hmap hci hci2
    · obtain ⟨j, _, _, rfl⟩ := hmap; simp
    · obtain ⟨j, hj_eq, _, rfl⟩ := hmap; exact absurd hj_eq hci
    · simp [Finsupp.notMem_support_iff.mp fun hmem ↦ hmap ⟨i, hci2, hmem, rfl⟩]
    · rfl
  let ι : ({a : A // cA a = c} →₀ U c) →ₗ[R] (Π₀ a : A, U (cA a)) :=
    { toFun := ιFun
      map_add' := fun f g ↦ by ext i; simp only [hιFun, DFinsupp.add_apply]; split_ifs <;> simp
      map_smul' := fun r f ↦ by ext i; simp only [hιFun, DFinsupp.smul_apply]; split_ifs <;> simp }
  have hι_inj : Function.Injective ι := fun f₁ f₂ h ↦ by
    ext ⟨a, ha⟩
    have hc : ι f₁ a = ι f₂ a := DFunLike.congr_fun h a
    change ιFun f₁ a = ιFun f₂ a at hc
    rw [hιFun, hιFun] at hc; simp only [ha, ↓reduceDIte] at hc
    exact (eqCastLinearEquiv R U ha.symm).injective hc
  have hι_mem : ∀ f, ι f ∈ isotypicComponent R (Π₀ a : A, U (cA a)) (U c) := fun f ↦ by
    have hsingle : ∀ (a : {a : A // cA a = c}) (u : U c),
        ι (Finsupp.single a u) = DFinsupp.single a.1 (eqCastLinearEquiv R U a.2.symm u) := by
      intro ⟨a₀, ha₀⟩ u; ext i; change ιFun _ i = _; rw [hιFun]
      by_cases hi : i = a₀
      · subst hi; simp [ha₀]
      · simp only [DFinsupp.single_apply, Ne.symm hi, ↓reduceDIte]
        split_ifs with hic
        · rw [Finsupp.single_eq_of_ne (fun h ↦ hi (congrArg Subtype.val h)), map_zero]
        · rfl
    rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [hsingle a (f a)]
    exact LinearMap.apply_mem_isotypicComponent
      ((DFinsupp.lsingle (R := R) (M := fun i ↦ U (cA i)) a.1).comp
        (eqCastLinearEquiv R U a.2.symm).toLinearMap) (f a)
  have hι_range : LinearMap.range ι = isotypicComponent R (Π₀ a : A, U (cA a)) (U c) := by
    refine le_antisymm (by rintro _ ⟨f, rfl⟩; exact hι_mem f) fun x hx ↦ ?_
    have hx_zero : ∀ a : A, cA a ≠ c → x a = 0 := fun a hne ↦ by
      have hcomp : x a ∈ isotypicComponent R (U (cA a)) (U c) :=
        Submodule.mem_comap.mp (LinearMap.le_comap_isotypicComponent (U c)
          (DFinsupp.lapply (R := R) a) hx)
      have hbot : isotypicComponent R (U (cA a)) (U c) = ⊥ := by
        rw [isotypicComponent, sSup_eq_bot]; intro m ⟨e⟩; by_contra hm_ne
        have : IsSimpleModule R m := IsSimpleModule.congr e
        have hm_top : m = ⊤ := (eq_bot_or_eq_top m).resolve_left hm_ne
        exact absurd (hU (cA a) c ⟨(Submodule.topEquiv.symm.trans
          (LinearEquiv.ofEq ⊤ m hm_top.symm)).trans e⟩) hne
      rwa [hbot, Submodule.mem_bot] at hcomp
    let f : {a : A // cA a = c} →₀ U c :=
      { support := x.support.preimage Subtype.val Subtype.val_injective.injOn
        toFun := fun a ↦ eqCastLinearEquiv R U a.2 (x a.1)
        mem_support_toFun := fun a ↦ by
          simp only [Finset.mem_preimage, DFinsupp.mem_support_toFun, ne_eq]
          refine ⟨fun h0 heq ↦ h0 ?_, fun h0 hx0 ↦ h0 (by simp [hx0])⟩
          simpa [eqCastLinearEquiv_symm_apply] using
            congrArg (eqCastLinearEquiv R U a.2.symm) heq }
    refine ⟨f, ?_⟩
    ext a; change ιFun f a = x a; rw [hιFun]; split_ifs with ha
    · exact eqCastLinearEquiv_symm_apply R U ha (x a)
    · exact (hx_zero a ha).symm
  exact (LinearEquiv.ofInjective ι hι_inj).trans (LinearEquiv.ofEq _ _ hι_range)

private lemma nonempty_equiv_of_dfinsupp_simple_equiv {R : Type u} {C : Type*}
    {A : Type v} {B : Type w} [Ring R] {U : C → Type u}
    [∀ c, AddCommGroup (U c)] [∀ c, Module R (U c)] [∀ c, IsSimpleModule R (U c)]
    (hU : ∀ c₁ c₂, Nonempty (U c₁ ≃ₗ[R] U c₂) → c₁ = c₂)
    (cA : A → C) (cB : B → C)
    (Φ : (Π₀ a : A, U (cA a)) ≃ₗ[R] (Π₀ b : B, U (cB b))) :
    ∀ c : C, Nonempty ({a : A // cA a = c} ≃ {b : B // cB b = c}) := fun c ↦ by
  have hmap : (isotypicComponent R (Π₀ a : A, U (cA a)) (U c)).map Φ.toLinearMap =
      isotypicComponent R (Π₀ b : B, U (cB b)) (U c) := by
    refine le_antisymm
      (Submodule.map_le_iff_le_comap.mpr (LinearMap.le_comap_isotypicComponent _ _)) ?_
    have h2 := Submodule.map_mono (f := Φ.toLinearMap)
      (Submodule.map_le_iff_le_comap.mpr
        (LinearMap.le_comap_isotypicComponent (U c) Φ.symm.toLinearMap))
    rwa [← Submodule.map_comp, Φ.comp_symm, Submodule.map_id] at h2
  let eIso := (Φ.submoduleMap (isotypicComponent R (Π₀ a : A, U (cA a)) (U c))).trans
    (LinearEquiv.ofEq _ _ hmap)
  exact nonempty_equiv_of_finsupp_simple_equiv
    (((isotypicFiberEquiv hU cA c).trans eIso).trans (isotypicFiberEquiv hU cB c).symm)

private noncomputable def dfinsuppSocleEquiv {R : Type u} {A : Type v} [Ring R]
    (M : A → Type w) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] :
    TauCeti.socle R (Π₀ a : A, M a) ≃ₗ[R] (Π₀ a : A, TauCeti.socle R (M a)) := by
  classical
  let toF (x : TauCeti.socle R (Π₀ a : A, M a)) : Π₀ a : A, TauCeti.socle R (M a) :=
    DFinsupp.mk x.1.support fun a ↦ ⟨x.1 a.1, (TauCeti.mem_socle_dfinsupp_iff.mp x.2) a.1⟩
  have hto : ∀ x a, ((toF x a : TauCeti.socle R (M a)) : M a) = x.1 a := fun x a ↦ by
    dsimp only [toF]; rw [DFinsupp.mk_apply]; split_ifs with ha
    · rfl
    · exact (DFinsupp.notMem_support_iff.mp ha).symm
  let invF (y : Π₀ a : A, TauCeti.socle R (M a)) : TauCeti.socle R (Π₀ a : A, M a) :=
    ⟨DFinsupp.mk y.support fun a ↦ (y a.1).1, TauCeti.mem_socle_dfinsupp_iff.mpr fun a ↦ by
      rw [DFinsupp.mk_apply]; split_ifs
      · exact (y a).2
      · exact Submodule.zero_mem _⟩
  have hinv : ∀ y a, (invF y).1 a = (y a : M a) := fun y a ↦ by
    dsimp only [invF]; rw [DFinsupp.mk_apply]; split_ifs with ha
    · rfl
    · simp [DFinsupp.notMem_support_iff.mp ha]
  exact
    { toFun := toF, invFun := invF
      left_inv := fun x ↦ Subtype.ext (DFinsupp.ext fun a ↦ (hinv (toF x) a).trans (hto x a))
      right_inv := fun y ↦ DFinsupp.ext fun a ↦ Subtype.ext ((hto (invF y) a).trans (hinv y a))
      map_add' := fun _ _ ↦ DFinsupp.ext fun a ↦ Subtype.ext (by simp [hto])
      map_smul' := fun _ _ ↦ DFinsupp.ext fun a ↦ Subtype.ext (by simp [hto]) }

private def projRepSetoid {R : Type u} [Ring R] {n : ℕ} (e : Fin n → R) : Setoid (Fin n) where
  r i j := Nonempty ((Ideal.span {e i} : Ideal R) ≃ₗ[R] (Ideal.span {e j} : Ideal R))
  iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl R _⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

private lemma exists_dfinsupp_linearEquiv_of_projective {R : Type u} {P : Type v} [Ring R]
    [IsArtinianRing R] {n : ℕ} {e : Fin n → R} (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    [AddCommGroup P] [Module R P] [Module.Projective R P] :
    ∃ (A : Type v) (cA : A → Quotient (projRepSetoid e)),
      Nonempty (P ≃ₗ[R] Π₀ a : A, (Ideal.span {e (Quotient.out (cA a))} : Ideal R)) := by
  classical
  let C := Quotient (projRepSetoid e)
  let I (c : C) : Ideal R := Ideal.span {e (Quotient.out c)}
  let J : Ideal R := Ring.jacobson R
  have hJ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  let M := P ⧸ J • (⊤ : Submodule R P)
  have : IsSemisimpleModule R M := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top R P
  obtain ⟨s, eM, _, hs_simple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp (R := R) (M := M)
  have hex : ∀ m : s, ∃ (c : C) (g : I c →ₗ[R] m.1), Function.Surjective g := fun m ↦ by
    have : IsSimpleModule R m.1 := hs_simple m
    obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule m.1
    obtain ⟨φ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (projRepSetoid e) i)).symm
    exact ⟨Quotient.mk (projRepSetoid e) i, f ∘ₗ φ.symm.toLinearMap, hf.comp φ.symm.surjective⟩
  choose cA g hg using hex
  let Q := Π₀ m : s, I (cA m)
  have hI_proj : ∀ c : C, Module.Projective R (I c) := fun c ↦
    (he.idem (Quotient.out c)).projective_span_singleton
  have hQ_proj : Module.Projective R Q := inferInstance
  let π : Q →ₗ[R] Π₀ m : s, m.1 := DFinsupp.mapRange.linearMap g
  let p : Q →ₗ[R] M := eM.symm.toLinearMap ∘ₗ π
  have hπ_surj : Function.Surjective π := fun y ↦ by
    let q : Q := DFinsupp.mk y.support fun m ↦ Classical.choose (hg m.1 (y m.1))
    refine ⟨q, DFinsupp.ext fun m ↦ ?_⟩
    change g m (q m) = y m
    rw [DFinsupp.mk_apply]; split_ifs with hm
    · exact Classical.choose_spec (hg m (y m))
    · rw [map_zero, (DFinsupp.notMem_support_iff.mp hm).symm]
  have hker_le : LinearMap.ker p ≤ J • (⊤ : Submodule R Q) := fun q hq ↦ by
    have hπq : π q = 0 := eM.symm.injective (by simpa [p] using hq)
    have hcoord : ∀ m : s, q m ∈ J • (⊤ : Submodule R (I (cA m))) := fun m ↦ by
      have : IsSimpleModule R m.1 := hs_simple m
      have : Nontrivial m.1 := IsSimpleModule.nontrivial R m.1
      have hgm_ne : g m ≠ 0 := fun h0 ↦ by
        obtain ⟨x, hx⟩ := exists_ne (0 : m.1); obtain ⟨z, hz⟩ := hg m x
        exact hx (by rw [← hz, h0, LinearMap.zero_apply])
      have : IsSimpleModule R (I (cA m) ⧸ J • (⊤ : Submodule R (I (cA m)))) :=
        (hprim (Quotient.out (cA m))).isSimpleModule_quotient_jacobson_smul_top
      rw [← TauCeti.ker_eq_jacobson_smul_top_of_ne_zero hgm_ne, LinearMap.mem_ker]
      exact DFunLike.congr_fun hπq m
    have hsingle : ∀ m : s,
        (J • (⊤ : Submodule R (I (cA m)))).map (DFinsupp.lsingle (R := R) m) ≤
          J • (⊤ : Submodule R Q) := fun m ↦ by
      rw [Submodule.map_le_iff_le_comap, Submodule.smul_le]
      intro r hr x _
      change DFinsupp.lsingle m (r • x) ∈ J • (⊤ : Submodule R Q)
      rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    rw [← DFinsupp.sum_single (f := q), DFinsupp.sum]
    exact Submodule.sum_mem _ fun m _ ↦ hsingle m ⟨q m, hcoord m, rfl⟩
  have hp_cov : TauCeti.IsProjectiveCover p :=
    ⟨hQ_proj, eM.symm.surjective.comp hπ_surj,
      (TauCeti.isSuperfluous_smul_top_of_isNilpotent hJ).mono hker_le⟩
  obtain ⟨ePQ, _⟩ :=
    (TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent (P := P) hJ).exists_linearEquiv hp_cov
  exact ⟨s, cA, ⟨ePQ⟩⟩

private noncomputable def topEquiv (R : Type u) [Ring R] [IsArtinianRing R] :
    Ring.IndecomposableProjectiveIsoClass R ≃ Ring.SimpleModuleIsoClass R := by
  let J : Ideal R := Ring.jacobson R
  have hJ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  let top (P : Type u) [AddCommGroup P] [Module R P] := P ⧸ J • (⊤ : Submodule R P)
  have htop_simple : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → IsSimpleModule R (top P) := fun P _ _ _ hP ↦
    TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hP
  let φ : Ring.IndecomposableProjectiveIsoClass R → Ring.SimpleModuleIsoClass R :=
    Quotient.map'
      (fun P ↦ by
        have : Module.Projective R P.1 := P.2.1
        exact ⟨ModuleCat.of R (top P.1), htop_simple P.1 P.2.2⟩)
      (fun P₁ P₂ ⟨i⟩ ↦ by
        have : Module.Projective R P₁.1 := P₁.2.1; have : Module.Projective R P₂.1 := P₂.2.1
        have : IsSimpleModule R (top P₂.1) := htop_simple P₂.1 P₂.2.2
        have : Nontrivial (top P₂.1) := IsSimpleModule.nontrivial R _
        exact ⟨(P₁.2.2.quotientJacobsonEquivOfSurjective (top P₂.1)
          ((J • (⊤ : Submodule R P₂.1)).mkQ ∘ₗ i.toLinearEquiv.toLinearMap)
          ((Submodule.mkQ_surjective _).comp i.toLinearEquiv.surjective)).toModuleIso⟩)
  have hφ_inj : Function.Injective φ := Quotient.ind₂ fun P₁ P₂ h ↦ Quotient.sound <| by
    obtain ⟨ψ⟩ := Quotient.exact h
    have : Module.Projective R P₁.1 := P₁.2.1; have : Module.Projective R P₂.1 := P₂.2.1
    have : IsSimpleModule R (top P₂.1) := htop_simple P₂.1 P₂.2.2
    have : Nontrivial (top P₂.1) := IsSimpleModule.nontrivial R _
    obtain ⟨e, _⟩ := (P₁.2.2.isProjectiveCover_of_surjective (top P₂.1)
      (ψ.toLinearEquiv.toLinearMap ∘ₗ (J • (⊤ : Submodule R P₁.1)).mkQ)
      (ψ.toLinearEquiv.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv
      (TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent hJ)
    exact ⟨e.toModuleIso⟩
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨_, e, he, hprim⟩ :=
      TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
    refine Quotient.ind fun S ↦ ?_
    have : IsSimpleModule R S.1 := S.2; have : Nontrivial S.1 := IsSimpleModule.nontrivial R S.1
    obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule S.1
    have : Module.Projective R (Ideal.span {e i} : Ideal R) :=
      (he.idem i).projective_span_singleton
    have : IsSimpleModule R (top (Ideal.span {e i} : Ideal R)) :=
      htop_simple _ (hprim i).isIndecomposableModule
    let eTop := (hprim i).isIndecomposableModule.quotientJacobsonEquivOfSurjective S.1 f hf
    refine ⟨Ring.IndecomposableProjectiveIsoClass.mk R (Ideal.span {e i} : Ideal R)
      (hprim i).isIndecomposableModule, ?_⟩
    rw [Ring.IndecomposableProjectiveIsoClass.mk_def]
    exact Quotient.sound ⟨eTop.toModuleIso⟩
  exact Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-! ### Universe Transfer Helpers and Lemma 4.11 -/

/-- Over a left Artinian ring `R`, if every indecomposable projective left `R`-module in `Type u`
is uniform and quasi `R`-tight, then the same holds for every indecomposable projective left
`R`-module `P : Type v` in any universe. -/
theorem isUniform_and_isRelQuasiTight_of_isIndecomposableModule {R : Type u} {P : Type v}
    [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P₀ : Type u) [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀],
      TauCeti.IsIndecomposableModule R P₀ → Module.IsUniform R P₀ ∧ IsRelQuasiTight R P₀ R)
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hP : TauCeti.IsIndecomposableModule R P) :
    Module.IsUniform R P ∧ IsRelQuasiTight R P R := by
  obtain ⟨e, he, ⟨φ⟩⟩ :=
    Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hP
  have : Module.Projective R (Ideal.span {e} : Ideal R) :=
    he.isIdempotentElem.projective_span_singleton
  obtain ⟨hUnif, hQT⟩ := hInd (Ideal.span {e} : Ideal R) he.isIndecomposableModule
  exact ⟨isUniform_of_linearEquiv φ.symm hUnif, isRelQuasiTight_of_linearEquiv_left φ.symm hQT⟩

/-- Universe-lifting helper: if every indecomposable projective left `R`-module in `Type (max u v)`
is uniform and quasi `R`-tight, then the same holds in `Type u`. -/
theorem forall_indecomposable_projective_of_type_max {R : Type u} [Ring R]
    (hInd : ∀ (Q : Type (max u v)) [AddCommGroup Q] [Module R Q] [Module.Projective R Q],
      TauCeti.IsIndecomposableModule R Q → Module.IsUniform R Q ∧ IsRelQuasiTight R Q R) :
    ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R := by
  intro P _ _ _ hP
  let e : P ≃ₗ[R] ULift.{v} P := (ULift.moduleEquiv (R := R) (M := P)).symm
  obtain ⟨hUnif, hQT⟩ := hInd (ULift.{v} P) (hP.of_linearEquiv e)
  exact ⟨isUniform_of_linearEquiv e.symm hUnif, isRelQuasiTight_of_linearEquiv_left e.symm hQT⟩

private noncomputable def socleMapOfIndecQuasiTight (R : Type u) [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R) :
    Ring.IndecomposableProjectiveIsoClass R → Ring.SimpleModuleIsoClass R :=
  Quotient.map'
    (fun P ↦ by
      have : Module.Projective R P.1 := P.2.1
      have : IsArtinian R P.1 := by
        obtain ⟨e, _, ⟨φ⟩⟩ :=
          Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule
            P.2.2
        exact isArtinian_of_linearEquiv φ.symm
      exact ⟨ModuleCat.of R (TauCeti.socle R P.1),
        isSimpleModule_socle_of_isUniform_of_isArtinian (hInd P.1 P.2.2).1⟩)
    (fun _ _ ⟨i⟩ ↦ ⟨(TauCeti.socleEquiv i.toLinearEquiv).toModuleIso⟩)

private lemma socleMapOfIndecQuasiTight_mk {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R)
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hP : TauCeti.IsIndecomposableModule R P) [IsSimpleModule R (TauCeti.socle R P)] :
    socleMapOfIndecQuasiTight R hInd (Ring.IndecomposableProjectiveIsoClass.mk R P hP) =
      Ring.SimpleModuleIsoClass.mk R (TauCeti.socle R P) := by
  rw [Ring.IndecomposableProjectiveIsoClass.mk_def, Ring.SimpleModuleIsoClass.mk_def]; rfl

private lemma socleMapOfIndecQuasiTight_bijective (R : Type u) [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R) :
    Function.Bijective (socleMapOfIndecQuasiTight R hInd) := by
  have hinj : Function.Injective (socleMapOfIndecQuasiTight R hInd) :=
    Quotient.ind₂ fun P₁ P₂ h ↦ Quotient.sound <| by
      obtain ⟨α⟩ := Quotient.exact h
      have : Module.Projective R P₁.1 := P₁.2.1; have : Module.Projective R P₂.1 := P₂.2.1
      obtain ⟨e₁, _, ⟨φ₁⟩⟩ :=
        Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule
          P₁.2.2
      obtain ⟨e₂, _, ⟨φ₂⟩⟩ :=
        Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule
          P₂.2.2
      have : Module.Finite R (Ideal.span {e₁} : Ideal R) :=
        Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e₁)
      have : Module.Finite R (Ideal.span {e₂} : Ideal R) :=
        Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton e₂)
      have : Module.Finite R P₁.1 := Module.Finite.equiv φ₁.symm
      have : Module.Finite R P₂.1 := Module.Finite.equiv φ₂.symm
      obtain ⟨ψ⟩ := lem_4_10_equiv_of_relQuasiTight
        (isRelQuasiTight_of_linearEquiv_right φ₂.symm
          (isRelQuasiTight_of_submodule (hInd P₁.1 P₁.2.2).2 (Ideal.span {e₂} : Ideal R)))
        (isRelQuasiTight_of_linearEquiv_right φ₁.symm
          (isRelQuasiTight_of_submodule (hInd P₂.1 P₂.2.2).2 (Ideal.span {e₁} : Ideal R)))
        ⟨α.toLinearEquiv⟩
      exact ⟨ψ.toModuleIso⟩
  have hcomp_surj := Finite.injective_iff_surjective.mp (hinj.comp (topEquiv R).symm.injective)
  exact ⟨hinj, fun y ↦ let ⟨x, hx⟩ := hcomp_surj y; ⟨(topEquiv R).symm x, hx⟩⟩

/-- **Lemma 4.11(1)** (`paper.tex` line 314, left-module version): over a left Artinian ring `R`
whose indecomposable projective left modules are uniform and quasi `R`-tight, every simple left
`R`-module `S` is isomorphic to the socle of an indecomposable projective left `R`-module. -/
theorem lem_4_11_1 {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
      Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
        Nonempty (S ≃ₗ[R] TauCeti.socle R P) := by
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s₀
  let eS : (R ⧸ LinearMap.ker φ) ≃ₗ[R] S :=
    LinearMap.quotKerEquivOfSurjective φ (IsSimpleModule.toSpanSingleton_surjective R hs₀)
  have : IsSimpleModule R (R ⧸ LinearMap.ker φ) := IsSimpleModule.congr eS
  obtain ⟨q, hq⟩ := (socleMapOfIndecQuasiTight_bijective R hInd).2
    (Ring.SimpleModuleIsoClass.mk R (R ⧸ LinearMap.ker φ))
  refine Quotient.inductionOn q (fun P hq ↦ ?_) hq
  have : Module.Projective R P.1 := P.2.1
  have : IsArtinian R P.1 := by
    obtain ⟨_, _, ⟨ψ⟩⟩ :=
      Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule P.2.2
    exact isArtinian_of_linearEquiv ψ.symm
  have : IsSimpleModule R (TauCeti.socle R P.1) :=
    isSimpleModule_socle_of_isUniform_of_isArtinian (hInd P.1 P.2.2).1
  have hmk : Ring.SimpleModuleIsoClass.mk R (TauCeti.socle R P.1) =
      Ring.SimpleModuleIsoClass.mk R (R ⧸ LinearMap.ker φ) := by
    rw [Ring.SimpleModuleIsoClass.mk_def]; exact hq
  obtain ⟨α⟩ := (Ring.SimpleModuleIsoClass.mk_eq_mk_iff _ _).mp hmk
  exact ⟨P.1, inferInstance, inferInstance, P.2.1, P.2.2, ⟨eS.symm.trans α.symm⟩⟩

/-- **Lemma 4.11(2)** (`paper.tex` line 315, left-module version): over a left Artinian ring `R`
whose indecomposable projective left modules are uniform and quasi `R`-tight, every simple left
`R`-module embeds into `TauCeti.socle R R`. -/
theorem lem_4_11_2 {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ f : S →ₗ[R] TauCeti.socle R R, Function.Injective f := by
  obtain ⟨P, _, _, _, hP_ind, ⟨α⟩⟩ := lem_4_11_1 hInd S
  obtain ⟨e, _, ⟨φ⟩⟩ :=
    Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hP_ind
  let ι : (Ideal.span {e} : Ideal R) →ₗ[R] R := (Ideal.span {e} : Ideal R).subtype
  let fSoc : TauCeti.socle R (Ideal.span {e} : Ideal R) →ₗ[R] TauCeti.socle R R :=
    (ι ∘ₗ (TauCeti.socle R (Ideal.span {e} : Ideal R)).subtype).codRestrict _ fun x ↦
      TauCeti.map_socle_le ι ⟨x.1, x.2, rfl⟩
  have hfSoc_inj : Function.Injective fSoc := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : TauCeti.socle R R ↦ (z : R)) hxy))
  let β := α.trans (TauCeti.socleEquiv φ)
  exact ⟨fSoc ∘ₗ β.toLinearMap, hfSoc_inj.comp β.injective⟩

/-- **Lemma 4.11(3)** (`paper.tex` line 316, left-module version): over a left Artinian ring `R`
whose indecomposable projective left modules are uniform and quasi `R`-tight, any two projective
left `R`-modules `P : Type v` and `Q : Type w` (not necessarily finitely generated) with isomorphic
socles are isomorphic. -/
theorem lem_4_11_3 {R : Type u} {P : Type v} {Q : Type w} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P₀ : Type u) [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀],
      TauCeti.IsIndecomposableModule R P₀ → Module.IsUniform R P₀ ∧ IsRelQuasiTight R P₀ R)
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (hsoc : Nonempty (TauCeti.socle R P ≃ₗ[R] TauCeti.socle R Q)) :
    Nonempty (P ≃ₗ[R] Q) := by
  obtain ⟨esoc⟩ := hsoc
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  let C := Quotient (projRepSetoid e)
  let I (c : C) : Ideal R := Ideal.span {e (Quotient.out c)}
  let U (c : C) : Type u := TauCeti.socle R (I c)
  have hI_proj : ∀ c : C, Module.Projective R (I c) :=
    fun c ↦ (he.idem (Quotient.out c)).projective_span_singleton
  have hI_ind : ∀ c : C, TauCeti.IsIndecomposableModule R (I c) :=
    fun c ↦ (hprim (Quotient.out c)).isIndecomposableModule
  have hU_simp : ∀ c : C, IsSimpleModule R (U c) :=
    fun c ↦ isSimpleModule_socle_of_isUniform_of_isArtinian (hInd (I c) (hI_ind c)).1
  have hU_inj : ∀ c₁ c₂ : C, Nonempty (U c₁ ≃ₗ[R] U c₂) → c₁ = c₂ := fun c₁ c₂ h ↦ by
    have hq : socleMapOfIndecQuasiTight R hInd
        (Ring.IndecomposableProjectiveIsoClass.mk R (I c₁) (hI_ind c₁)) =
        socleMapOfIndecQuasiTight R hInd
        (Ring.IndecomposableProjectiveIsoClass.mk R (I c₂) (hI_ind c₂)) := by
      simpa [socleMapOfIndecQuasiTight_mk, Ring.SimpleModuleIsoClass.mk_eq_mk_iff] using h
    have hI_iso : Nonempty (I c₁ ≃ₗ[R] I c₂) :=
      (Ring.IndecomposableProjectiveIsoClass.mk_eq_mk_iff (hI_ind c₁) (hI_ind c₂)).mp
        ((socleMapOfIndecQuasiTight_bijective R hInd).1 hq)
    exact (Quotient.out_eq c₁).symm.trans ((Quotient.sound hI_iso).trans (Quotient.out_eq c₂))
  obtain ⟨A, cA, ⟨ePA⟩⟩ := exists_dfinsupp_linearEquiv_of_projective (P := P) he hprim
  obtain ⟨B, cB, ⟨eQB⟩⟩ := exists_dfinsupp_linearEquiv_of_projective (P := Q) he hprim
  let Φ : (Π₀ a : A, U (cA a)) ≃ₗ[R] (Π₀ b : B, U (cB b)) :=
    ((dfinsuppSocleEquiv (fun a ↦ I (cA a))).symm.trans
      (((TauCeti.socleEquiv ePA).symm.trans esoc).trans (TauCeti.socleEquiv eQB))).trans
      (dfinsuppSocleEquiv (fun b ↦ I (cB b)))
  have hfib := nonempty_equiv_of_dfinsupp_simple_equiv (U := U) hU_inj cA cB Φ
  let eFib (c : C) : {a : A // cA a = c} ≃ {b : B // cB b = c} := Classical.choice (hfib c)
  let σ : A ≃ B := (Equiv.sigmaFiberEquiv cA).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv cB))
  have hcσ : ∀ b : B, cA (σ.symm b) = cB b := fun b ↦ ((eFib (cB b)).symm ⟨b, rfl⟩).2
  let eAB : (Π₀ a : A, I (cA a)) ≃ₗ[R] (Π₀ b : B, I (cB b)) :=
    (DFinsupp.domLCongr σ).trans
      (DFinsupp.mapRange.linearEquiv fun b ↦ eqCastLinearEquiv R (fun c ↦ ↥(I c)) (hcσ b))
  exact ⟨(ePA.trans eAB).trans eQB.symm⟩

/-- **Lemma 4.11** (`paper.tex` lines 311–318, left-module version). -/
theorem lem_4_11 {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R) :
    (∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
        Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
          Nonempty (S ≃ₗ[R] TauCeti.socle R P)) ∧
    (∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∃ f : S →ₗ[R] TauCeti.socle R R, Function.Injective f) ∧
    (∀ (P : Type v) (Q : Type w) [AddCommGroup P] [Module R P] [Module.Projective R P]
      [AddCommGroup Q] [Module R Q] [Module.Projective R Q],
      Nonempty (TauCeti.socle R P ≃ₗ[R] TauCeti.socle R Q) → Nonempty (P ≃ₗ[R] Q)) :=
  ⟨fun S _ _ _ ↦ lem_4_11_1 hInd S, fun S _ _ _ ↦ lem_4_11_2 hInd S,
    fun _ _ _ _ _ _ _ _ h ↦ lem_4_11_3 hInd h⟩

/-- **Lemma 4.11(1) (right-module version)** (`paper.tex` line 314). -/
theorem lem_4_11_1_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelQuasiTight Rᵐᵒᵖ P Rᵐᵒᵖ)
    (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
      Module.Projective Rᵐᵒᵖ P ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ P ∧
        Nonempty (S ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ P) :=
  lem_4_11_1 (R := Rᵐᵒᵖ) hInd S

/-- **Lemma 4.11(2) (right-module version)** (`paper.tex` line 315). -/
theorem lem_4_11_2_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelQuasiTight Rᵐᵒᵖ P Rᵐᵒᵖ)
    (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S] :
    ∃ f : S →ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ, Function.Injective f :=
  lem_4_11_2 (R := Rᵐᵒᵖ) hInd S

/-- **Lemma 4.11(3) (right-module version)** (`paper.tex` line 316). -/
theorem lem_4_11_3_right {R : Type u} {P : Type v} {Q : Type w} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P₀ : Type u) [AddCommGroup P₀] [Module Rᵐᵒᵖ P₀] [Module.Projective Rᵐᵒᵖ P₀],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P₀ →
        Module.IsUniform Rᵐᵒᵖ P₀ ∧ IsRelQuasiTight Rᵐᵒᵖ P₀ Rᵐᵒᵖ)
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Projective Rᵐᵒᵖ Q]
    (hsoc : Nonempty (TauCeti.socle Rᵐᵒᵖ P ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Q)) :
    Nonempty (P ≃ₗ[Rᵐᵒᵖ] Q) :=
  lem_4_11_3 (R := Rᵐᵒᵖ) hInd hsoc

/-- **Lemma 4.11 (right-module version)** (`paper.tex` lines 311–318). -/
theorem lem_4_11_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelQuasiTight Rᵐᵒᵖ P Rᵐᵒᵖ) :
    (∀ (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
        Module.Projective Rᵐᵒᵖ P ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ P ∧
          Nonempty (S ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ P)) ∧
    (∀ (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S],
      ∃ f : S →ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ, Function.Injective f) ∧
    (∀ (P : Type v) (Q : Type w) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
      [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Projective Rᵐᵒᵖ Q],
      Nonempty (TauCeti.socle Rᵐᵒᵖ P ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Q) → Nonempty (P ≃ₗ[Rᵐᵒᵖ] Q)) :=
  lem_4_11 (R := Rᵐᵒᵖ) hInd

end Papers.arxiv_2411_12410

end

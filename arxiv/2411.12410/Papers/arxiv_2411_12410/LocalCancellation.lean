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
public import Papers.arxiv_2411_12410.BasicProperties

import PaperLib.Algebra.Module.BaerInjective
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Indecomposable Injectives, Local-Ring Cancellation, and Weak-Injectivity Lifting

Establishes the local endomorphism ring property of indecomposable injective modules,
Warfield--Evans finite-summand cancellation, and the weak-injectivity lifting engine for modules
with finite direct sums of indecomposable injectives, supporting Sections 2--4 of Nasief Khlaif and
Mohammad Saleh, *Further Notes on Tightness* (`arXiv:2411.12410`).

## Main declarations

1. **Indecomposable injectives and local endomorphism rings**:
   `isUniform_of_injective_of_isIndecomposableModule`, `isIndecomposableModule_of_isUniform`,
   `isLocalRing_end_of_injective_of_isIndecomposableModule`.
2. **Warfield--Evans local-ring cancellation and finite-direct-sum cancellation**:
   `exists_linearEquiv_of_prod_linearEquiv_of_isLocalRing`,
   `exists_linearEquiv_of_isCompl_finiteDirectSumOfIndecomposables`,
   `exists_aut_of_isCompl_finiteDirectSumOfIndecomposables`.
3. **Weak-injectivity lifting across finite indecomposable direct summands**:
   `exists_submodule_le_and_equiv_of_injective_of_isCompl_finiteIndec`,
   `exists_submodule_le_and_equiv_of_isRelTight_of_isCompl_finiteIndec`,
   `isWeaklyInjective_of_forall_fg_range`.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Supporting machinery for Section 2 (Proposition 2.2, Theorem 2.4), Section 3, and Section 4.

## Formalization Notes

* None in this module (pure structural cancellation foundations).
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w w'

/-! ### Internal Lattice and Submodule Helpers -/

private lemma subsingleton_of_bot_eq_top {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hbot : (⊥ : Submodule R M) = ⊤) : Subsingleton M :=
  ⟨fun x y ↦ by
    have hx : x ∈ (⊥ : Submodule R M) := hbot.symm ▸ trivial
    have hy : y ∈ (⊥ : Submodule R M) := hbot.symm ▸ trivial
    rw [Submodule.mem_bot] at hx hy
    exact hx.trans hy.symm⟩

private lemma map_biSup {R : Type u} {M : Type v} {N : Type w} {ι : Sort*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (p : ι → Prop) (U : ι → Submodule R M) :
    (⨆ (i : ι) (_ : p i), U i).map f = ⨆ (i : ι) (_ : p i), (U i).map f := by
  rw [Submodule.map_iSup]
  exact iSup_congr fun i ↦ Submodule.map_iSup f (fun _ : p i ↦ U i)

private lemma biSup_congr {ι : Sort*} {α : Type*} [CompleteLattice α]
    {p : ι → Prop} {U V : ι → α} (h : ∀ i, p i → U i = V i) :
    (⨆ (i : ι) (_ : p i), U i) = ⨆ (i : ι) (_ : p i), V i :=
  iSup_congr fun i ↦ iSup_congr fun hi ↦ h i hi

private lemma isEssentialEmbedding_codRestrict_subtype {R : Type u} {E : Type v} [Ring R]
    [AddCommGroup E] [Module R E] {U D : Submodule R E} (hUD : U ≤ D)
    (hess : TauCeti.IsEssential (U.comap D.subtype)) :
    IsEssentialEmbedding (U.subtype.codRestrict D fun u ↦ hUD u.2) := by
  let ι : U →ₗ[R] D := U.subtype.codRestrict D fun u ↦ hUD u.2
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val hab)
  have hι_range : LinearMap.range ι = U.comap D.subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hxU ↦ ⟨⟨x, hxU⟩, rfl⟩⟩
    have hux : (u : E) = x := by simpa [ι] using congrArg Subtype.val hu
    exact hux ▸ u.2
  exact .mk hι_inj (hι_range ▸ hess)

/-! ### 1. Indecomposable Injectives and Local Endomorphism Rings -/

/-- Every indecomposable injective module is uniform. -/
theorem isUniform_of_injective_of_isIndecomposableModule {R : Type u} {E : Type v} [Ring R]
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hE : TauCeti.IsIndecomposableModule R E) : Module.IsUniform R E := by
  rw [Module.isUniform_iff]
  refine ⟨hE.nontrivial, fun I hI ↦ ?_⟩
  obtain ⟨D, K, hDK, hID, hess⟩ :=
    (Module.isExtending_iff.mp (inferInstance : Module.IsExtending R E)) I
  rcases hE.eq_bot_or_eq_bot hDK with rfl | rfl
  · exact (hI (le_bot_iff.mp hID)).elim
  · have hD : D = ⊤ := by simpa using hDK.sup_eq_top
    exact (TauCeti.isEssential_iff_comap_subtype_and_isEssential hID).mpr
      ⟨hess, hD ▸ TauCeti.isEssential_top⟩

/-- Every uniform module is indecomposable. -/
theorem isIndecomposableModule_of_isUniform {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : Module.IsUniform R M) :
    TauCeti.IsIndecomposableModule R M := by
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine ⟨hM.nontrivial, fun N P hNP ↦ ?_⟩
  by_contra! h
  exact (Module.isUniform_iff_not_disjoint.mp hM).2 h.1 h.2 hNP.disjoint

private lemma isUnit_end_of_injective_of_isIndecomposable {R : Type u} {E : Type v} [Ring R]
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hE : TauCeti.IsIndecomposableModule R E) {f : Module.End R E}
    (hf : Function.Injective f) : IsUnit f := by
  obtain ⟨g, hgf0⟩ := Module.Injective.out f hf LinearMap.id
  have hgf : g.comp f = LinearMap.id := LinearMap.ext hgf0
  let p : Module.End R E := f.comp g
  have hp : IsIdempotentElem p := by
    change (f.comp g).comp (f.comp g) = f.comp g
    have h1 : g.comp (f.comp g) = g := by rw [← LinearMap.comp_assoc, hgf, LinearMap.id_comp]
    rw [LinearMap.comp_assoc, h1]
  rcases hE.eq_zero_or_eq_one_of_isIdempotentElem hp with hp0 | hp1
  · have hf0 : f = 0 := by
      calc f = f.comp (g.comp f) := by rw [hgf, LinearMap.comp_id]
        _ = p.comp f := (LinearMap.comp_assoc f g f).symm
        _ = 0 := by rw [hp0, LinearMap.zero_comp]
    have : Nontrivial E := hE.nontrivial
    obtain ⟨x, y, hxy⟩ := exists_pair_ne E
    exact (hxy (hf (by simp [hf0]))).elim
  · exact ⟨⟨f, g, hp1, hgf⟩, rfl⟩

/-- The endomorphism ring `Module.End R E` of an indecomposable injective `R`-module `E` is a
local ring (`IsLocalRing`). -/
theorem isLocalRing_end_of_injective_of_isIndecomposableModule {R : Type u} {E : Type v} [Ring R]
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hE : TauCeti.IsIndecomposableModule R E) : IsLocalRing (Module.End R E) := by
  have : Nontrivial E := hE.nontrivial
  have hUnif : Module.IsUniform R E := isUniform_of_injective_of_isIndecomposableModule hE
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  have hker : LinearMap.ker f ⊓ LinearMap.ker (1 - f) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hfx, h1fx⟩
    rw [Submodule.mem_bot]
    have h1 : f x = 0 := hfx
    have h2 : x - f x = 0 := h1fx
    rwa [h1, sub_zero] at h2
  by_cases hk : LinearMap.ker f = ⊥
  · exact Or.inl (isUnit_end_of_injective_of_isIndecomposable hE (LinearMap.ker_eq_bot.mp hk))
  · have hk' : LinearMap.ker (1 - f) = ⊥ := by
      by_contra hk2
      exact (Module.isUniform_iff_inf_ne_bot.mp hUnif).2 hk hk2 hker
    exact Or.inr (isUnit_end_of_injective_of_isIndecomposable hE (LinearMap.ker_eq_bot.mp hk'))

/-! ### 2. Warfield--Evans Local-Ring Cancellation and Finite-Summand Cancellation -/

private lemma isUnit_left_of_isUnit_mul_of_isLocalRing {S : Type*} [Ring S] [IsLocalRing S]
    {x y : S} (hxy : IsUnit (x * y)) : IsUnit x := by
  let u := hxy.unit
  let w : S := y * ↑u⁻¹
  have hw : x * w = 1 := by
    change x * (y * ↑u⁻¹) = 1
    rw [← mul_assoc]
    exact u.mul_inv
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (w * x) with hwx | h1wx
  · let v := hwx.unit
    have hv : ↑v⁻¹ * (w * x) = 1 := v.inv_mul
    have hl : (↑v⁻¹ * w) * x = 1 := by rw [mul_assoc, hv]
    have heq : ↑v⁻¹ * w = w := by
      calc ↑v⁻¹ * w = (↑v⁻¹ * w) * (x * w) := by rw [hw, mul_one]
        _ = ((↑v⁻¹ * w) * x) * w := (mul_assoc _ x w).symm
        _ = w := by rw [hl, one_mul]
    rw [heq] at hl
    exact ⟨⟨x, w, hw, hl⟩, rfl⟩
  · have h0 : (1 - w * x) * w = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hw, mul_one, sub_self]
    let v := h1wx.unit
    have hv : (↑v⁻¹ : S) * (1 - w * x) = 1 := v.inv_mul
    have hw0 : w = 0 := by
      calc w = 1 * w := (one_mul w).symm
        _ = ((↑v⁻¹ : S) * (1 - w * x)) * w := by rw [hv]
        _ = (↑v⁻¹ : S) * ((1 - w * x) * w) := mul_assoc _ _ _
        _ = 0 := by rw [h0, mul_zero]
    rw [hw0, mul_zero] at hw
    exact absurd hw.symm one_ne_zero

private lemma schur_cancel_of_isUnit {R : Type u} {A : Type v} {B : Type w} {C : Type w'}
    [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (φ : (A × B) ≃ₗ[R] (A × C))
    (hu : IsUnit ((LinearMap.fst R A C).comp (φ.toLinearMap.comp (LinearMap.inl R A B)))) :
    Nonempty (B ≃ₗ[R] C) := by
  let ψ : (A × C) ≃ₗ[R] (A × B) := φ.symm
  let φ₁₁ : Module.End R A := (LinearMap.fst R A C).comp (φ.toLinearMap.comp (LinearMap.inl R A B))
  let φ₁₂ : B →ₗ[R] A := (LinearMap.fst R A C).comp (φ.toLinearMap.comp (LinearMap.inr R A B))
  let φ₂₁ : A →ₗ[R] C := (LinearMap.snd R A C).comp (φ.toLinearMap.comp (LinearMap.inl R A B))
  let φ₂₂ : B →ₗ[R] C := (LinearMap.snd R A C).comp (φ.toLinearMap.comp (LinearMap.inr R A B))
  let q : Module.End R A := ↑hu.unit⁻¹
  have hφq : ∀ a : A, φ₁₁ (q a) = a := fun a ↦
    LinearMap.congr_fun (hu.unit.mul_inv : φ₁₁ * q = 1) a
  have hqφ : ∀ a : A, q (φ₁₁ a) = a := fun a ↦
    LinearMap.congr_fun (hu.unit.inv_mul : q * φ₁₁ = 1) a
  have hdecomp : ∀ (a : A) (b : B), φ (a, b) = (φ₁₁ a + φ₁₂ b, φ₂₁ a + φ₂₂ b) := fun a b ↦ by
    have hab : (a, b) = LinearMap.inl R A B a + LinearMap.inr R A B b := by ext <;> simp
    conv_lhs => rw [hab]
    rw [map_add]
    rfl
  let θ : B →ₗ[R] C := φ₂₂ - φ₂₁.comp (q.comp φ₁₂)
  let η : C →ₗ[R] B := (LinearMap.snd R A B).comp (ψ.toLinearMap.comp (LinearMap.inr R A C))
  have hφ_lift : ∀ b : B, φ (-q (φ₁₂ b), b) = ((0 : A), θ b) := fun b ↦ by
    rw [hdecomp, map_neg, map_neg, hφq (φ₁₂ b), neg_add_cancel]
    ext
    · rfl
    · change -φ₂₁ (q (φ₁₂ b)) + φ₂₂ b = φ₂₂ b - φ₂₁ (q (φ₁₂ b))
      abel
  refine ⟨LinearEquiv.ofLinearMap θ η ?_ ?_⟩
  · ext c
    change θ (η c) = c
    let a : A := (ψ (0, c)).1
    let b : B := (ψ (0, c)).2
    have hφab : φ (a, b) = ((0 : A), c) :=
      (congrArg φ (Prod.mk.eta (p := ψ (0, c)))).trans (φ.apply_symm_apply (0, c))
    have ha1 : φ₁₁ a + φ₁₂ b = 0 := by
      have := congrArg Prod.fst hφab
      rwa [hdecomp] at this
    have ha : a = -q (φ₁₂ b) := by
      have h1 : φ₁₁ a = -φ₁₂ b := eq_neg_of_add_eq_zero_left ha1
      calc a = q (φ₁₁ a) := (hqφ a).symm
        _ = -q (φ₁₂ b) := by rw [h1, map_neg]
    have h2 : ((0 : A), θ b) = ((0 : A), c) := by
      calc ((0 : A), θ b) = φ (-q (φ₁₂ b), b) := (hφ_lift b).symm
        _ = φ (a, b) := by rw [ha]
        _ = ((0 : A), c) := hφab
    exact congrArg Prod.snd h2
  · ext b
    change (ψ (0, θ b)).2 = b
    rw [← hφ_lift b]
    simp [ψ]

/-- **Warfield--Evans Cancellation for Modules with Local Endomorphism Ring**: if
`Module.End R A` is a local ring and `(A × B) ≃ₗ[R] (A × C)`, then `B ≃ₗ[R] C` (for arbitrary
modules `B` and `C` in any universes). -/
theorem exists_linearEquiv_of_prod_linearEquiv_of_isLocalRing {R : Type u} {A : Type v}
    {B : Type w} {C : Type w'} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [IsLocalRing (Module.End R A)] (φ : (A × B) ≃ₗ[R] (A × C)) :
    Nonempty (B ≃ₗ[R] C) := by
  let φ₁₁ : Module.End R A := (LinearMap.fst R A C).comp (φ.toLinearMap.comp (LinearMap.inl R A B))
  by_cases hu : IsUnit φ₁₁
  · exact schur_cancel_of_isUnit φ hu
  · let ψ : (A × C) ≃ₗ[R] (A × B) := φ.symm
    let φ₁₂ : B →ₗ[R] A := (LinearMap.fst R A C).comp (φ.toLinearMap.comp (LinearMap.inr R A B))
    let ψ₁₁ : Module.End R A :=
      (LinearMap.fst R A B).comp (ψ.toLinearMap.comp (LinearMap.inl R A C))
    let ψ₂₁ : A →ₗ[R] B := (LinearMap.snd R A B).comp (ψ.toLinearMap.comp (LinearMap.inl R A C))
    let τ : Module.End R A := φ₁₂.comp ψ₂₁
    have hsum : φ₁₁ * ψ₁₁ + τ = 1 := by
      ext a
      change φ₁₁ (ψ₁₁ a) + φ₁₂ (ψ₂₁ a) = a
      have hψa : ψ (a, 0) = LinearMap.inl R A B (ψ₁₁ a) + LinearMap.inr R A B (ψ₂₁ a) := by
        ext <;> simp [ψ₁₁, ψ₂₁]
      have hφψ : φ (ψ (a, 0)) = (a, 0) := φ.apply_symm_apply (a, 0)
      have h1 := congrArg Prod.fst hφψ
      rw [hψa, map_add] at h1
      exact h1
    have hnot_mul : ¬ IsUnit (φ₁₁ * ψ₁₁) :=
      fun hmul ↦ hu (isUnit_left_of_isUnit_mul_of_isLocalRing hmul)
    have hv : IsUnit τ := by
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum.symm ▸ isUnit_one) with h1 | h2
      · exact (hnot_mul h1).elim
      · exact h2
    let vInv : Module.End R A := ↑hv.unit⁻¹
    let s : A →ₗ[R] B := ψ₂₁.comp vInv
    have hφs : ∀ a : A, φ₁₂ (s a) = a := fun a ↦
      LinearMap.congr_fun (hv.unit.mul_inv : τ * vInv = 1) a
    let σ : (A × B) ≃ₗ[R] (A × B) :=
      { toFun := fun p ↦ (p.1, p.2 + s p.1)
        invFun := fun p ↦ (p.1, p.2 - s p.1)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> simp [map_add]; abel
        map_smul' := fun r ⟨a, b⟩ ↦ by ext <;> simp [map_smul] }
    let φ' : (A × B) ≃ₗ[R] (A × C) := σ.trans φ
    have hblock :
        (LinearMap.fst R A C).comp (φ'.toLinearMap.comp (LinearMap.inl R A B)) = φ₁₁ + 1 := by
      ext a
      change (φ (σ (a, 0))).1 = φ₁₁ a + a
      have hσa : σ (a, 0) = (a, s a) := by ext <;> simp [σ]
      have has : (a, s a) = LinearMap.inl R A B a + LinearMap.inr R A B (s a) := by ext <;> simp
      rw [hσa, has, map_add, Prod.fst_add]
      exact congrArg (φ₁₁ a + ·) (hφs a)
    have hu' : IsUnit (φ₁₁ + 1) := by
      have h1 : (-φ₁₁) + (φ₁₁ + 1) = 1 := by abel
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (h1.symm ▸ isUnit_one) with hneg | hpos
      · exact (hu (by simpa using hneg.neg)).elim
      · exact hpos
    exact schur_cancel_of_isUnit φ' (hblock ▸ hu')

private lemma prod_cancel_indec_fin {R : Type u} [Ring R] :
    ∀ (n : ℕ) {A : Type v} {B : Type w} {C : Type w'} [AddCommGroup A] [Module R A]
      [Module.Injective R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (F : Fin n → Submodule R A),
      iSupIndep F → (⨆ i, F i) = ⊤ → (∀ i, TauCeti.IsIndecomposableModule R (F i)) →
      ((A × B) ≃ₗ[R] (A × C)) → Nonempty (B ≃ₗ[R] C)
  | 0, A, B, C, _, _, _, _, _, _, _, F, _, hF_top, _, φ => by
    have hbot : (⊥ : Submodule R A) = ⊤ := by simpa using hF_top
    have : Subsingleton A := subsingleton_of_bot_eq_top hbot
    let eB : B ≃ₗ[R] A × B :=
      { toFun := fun b ↦ (0, b)
        invFun := Prod.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let eC : (A × C) ≃ₗ[R] C :=
      { toFun := Prod.snd
        invFun := fun c ↦ (0, c)
        left_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨(eB.trans φ).trans eC⟩
  | n + 1, A, B, C, _, _, _, _, _, _, _, F, hF_ind, hF_top, hF_indec, φ => by
    let F₀ : Submodule R A := F 0
    let F' : Submodule R A := ⨆ i : Fin n, F i.succ
    have hdisj : Disjoint F₀ F' := by
      refine (hF_ind 0).mono_right (iSup_le fun i ↦ ?_)
      exact le_iSup₂ (f := fun j (_ : j ≠ 0) ↦ F j) i.succ (Fin.succ_ne_zero i)
    have hcodisj : Codisjoint F₀ F' := by
      rw [codisjoint_iff]
      refine top_unique (hF_top ▸ iSup_le fun j ↦ ?_)
      refine Fin.cases ?_ ?_ j
      · exact le_sup_left
      · intro i; exact le_sup_of_le_right (le_iSup (fun k : Fin n ↦ F k.succ) i)
    have hCompl : IsCompl F₀ F' := ⟨hdisj, hcodisj⟩
    have : Module.Injective R F₀ := Module.Injective.of_isCompl hCompl
    have : Module.Injective R F' := Module.Injective.of_isCompl hCompl.symm
    have : IsLocalRing (Module.End R F₀) :=
      isLocalRing_end_of_injective_of_isIndecomposableModule (hF_indec 0)
    let eA : (F₀ × F') ≃ₗ[R] A := Submodule.prodEquivOfIsCompl F₀ F' hCompl
    let assocB : (F₀ × (F' × B)) ≃ₗ[R] (A × B) :=
      (LinearEquiv.prodAssoc R F₀ F' B).symm.trans (eA.prodCongr (LinearEquiv.refl R B))
    let assocC : (A × C) ≃ₗ[R] (F₀ × (F' × C)) :=
      (eA.symm.prodCongr (LinearEquiv.refl R C)).trans (LinearEquiv.prodAssoc R F₀ F' C)
    obtain ⟨φ'⟩ := exists_linearEquiv_of_prod_linearEquiv_of_isLocalRing
      ((assocB.trans φ).trans assocC)
    let G : Fin n → Submodule R F' := fun i ↦ (F i.succ).comap F'.subtype
    have hG_map : ∀ i : Fin n, (G i).map F'.subtype = F i.succ := fun i ↦ by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr (le_iSup (fun k : Fin n ↦ F k.succ) i)
    have hG_ind : iSupIndep G := by
      rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      intro x hxi hxj
      have hx1 : (x : A) ∈ F i.succ := hxi
      have hx2 : (x : A) ∈ ⨆ (j : Fin n) (_ : j ≠ i), F j.succ := by
        have hmem : (x : A) ∈ (⨆ (j : Fin n) (_ : j ≠ i), G j).map F'.subtype :=
          Submodule.mem_map_of_mem hxj
        rwa [map_biSup, biSup_congr fun j _ ↦ hG_map j] at hmem
      have hsub : (⨆ (j : Fin n) (_ : j ≠ i), F j.succ) ≤
          ⨆ (k : Fin (n + 1)) (_ : k ≠ i.succ), F k :=
        iSup₂_le fun j hj ↦ le_iSup₂_of_le j.succ (fun h ↦ hj (Fin.succ_injective _ h)) le_rfl
      exact Subtype.ext (Submodule.disjoint_def.mp (hF_ind i.succ) (x : A) hx1 (hsub hx2))
    have hG_top : (⨆ i : Fin n, G i) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hmap : (⨆ i : Fin n, G i).map F'.subtype = F' := by
        rw [Submodule.map_iSup]
        exact iSup_congr hG_map
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
      have hy_eq : y = ⟨x, hx⟩ := F'.injective_subtype (hyx : (y : A) = (⟨x, hx⟩ : F'))
      exact hy_eq ▸ hy
    have hG_indec : ∀ i : Fin n, TauCeti.IsIndecomposableModule R (G i) := fun i ↦ by
      let eG : G i ≃ₗ[R] F i.succ :=
        ((G i).equivMapOfInjective F'.subtype F'.injective_subtype).trans
          (LinearEquiv.ofEq _ _ (hG_map i))
      exact (hF_indec i.succ).of_linearEquiv eG.symm
    exact prod_cancel_indec_fin n G hG_ind hG_top hG_indec φ'

/-- Cancellation of isomorphic direct summands decomposing as finite direct sums of indecomposables
inside an injective module `E`: if `IsCompl E₁ E₂`, `IsCompl E₁' K`, `e : E₁ ≃ₗ[R] E₁'`, and `E₁`
is a finite direct sum of indecomposable submodules, then `E₂ ≃ₗ[R] K`. -/
theorem exists_linearEquiv_of_isCompl_finiteDirectSumOfIndecomposables {R : Type u} {E : Type v}
    [Ring R] [AddCommGroup E] [Module R E] [Module.Injective R E]
    {E₁ E₂ E₁' K : Submodule R E} (h₁ : IsCompl E₁ E₂) (h₂ : IsCompl E₁' K)
    (e : E₁ ≃ₗ[R] E₁') (hFin : IsFiniteDirectSumOfIndecomposables R E₁) :
    Nonempty (E₂ ≃ₗ[R] K) := by
  have : Module.Injective R E₁ := Module.Injective.of_isCompl h₁
  rw [isFiniteDirectSumOfIndecomposables_def] at hFin
  obtain ⟨n, F, hF_ind, hF_top, hF_indec⟩ := hFin
  let φ : (E₁ × E₂) ≃ₗ[R] (E₁ × K) :=
    (Submodule.prodEquivOfIsCompl E₁ E₂ h₁).trans
      ((Submodule.prodEquivOfIsCompl E₁' K h₂).symm.trans
        (e.symm.prodCongr (LinearEquiv.refl R K)))
  exact prod_cancel_indec_fin n F hF_ind hF_top hF_indec φ

/-- Automorphism form of finite-summand cancellation inside an injective module `E`: given
`IsCompl E₁ E₂`, `IsCompl E₁' K`, `e : E₁ ≃ₗ[R] E₁'`, and `IsFiniteDirectSumOfIndecomposables R E₁`,
there exists `α : E ≃ₗ[R] E` satisfying `α (e x) = x` for all `x : E₁`. -/
theorem exists_aut_of_isCompl_finiteDirectSumOfIndecomposables {R : Type u} {E : Type v}
    [Ring R] [AddCommGroup E] [Module R E] [Module.Injective R E]
    {E₁ E₂ E₁' K : Submodule R E} (h₁ : IsCompl E₁ E₂) (h₂ : IsCompl E₁' K)
    (e : E₁ ≃ₗ[R] E₁') (hFin : IsFiniteDirectSumOfIndecomposables R E₁) :
    ∃ α : E ≃ₗ[R] E, ∀ x : E₁, α (e x : E) = (x : E) := by
  obtain ⟨e₂⟩ := exists_linearEquiv_of_isCompl_finiteDirectSumOfIndecomposables h₁ h₂ e hFin
  let β : E ≃ₗ[R] E :=
    (Submodule.prodEquivOfIsCompl E₁ E₂ h₁).symm.trans
      ((e.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl E₁' K h₂))
  refine ⟨β.symm, fun x ↦ ?_⟩
  have hfst₁ : (Submodule.prodEquivOfIsCompl E₁ E₂ h₁) (x, 0) = (x : E) := by
    change (E₁.subtype.coprod E₂.subtype) (x, 0) = (x : E)
    simp
  have hsymm : (Submodule.prodEquivOfIsCompl E₁ E₂ h₁).symm (x : E) = (x, 0) :=
    (Submodule.prodEquivOfIsCompl E₁ E₂ h₁).injective
      (by rw [(Submodule.prodEquivOfIsCompl E₁ E₂ h₁).apply_symm_apply, hfst₁])
  have hβx : β (x : E) = (e x : E) := by
    change Submodule.prodEquivOfIsCompl E₁' K h₂
        ((e.prodCongr e₂) ((Submodule.prodEquivOfIsCompl E₁ E₂ h₁).symm (x : E))) = (e x : E)
    rw [hsymm]
    simp [LinearEquiv.prodCongr_apply]
  rw [← hβx]
  exact β.symm_apply_apply (x : E)

/-! ### 3. Shared Weak-Injectivity Engine -/

/-- If `ε : M →ₗ[R] E` is an injective envelope, `E₁` is a direct summand of `E` (`IsCompl E₁ E₂`)
decomposing as a finite direct sum of indecomposables, and `Y ≤ E₁` is essential in `E₁` and embeds
into `M`, then `Y` is contained in a submodule `X ≤ E` with `X ≃ₗ[R] M`. -/
theorem exists_submodule_le_and_equiv_of_injective_of_isCompl_finiteIndec {R : Type u}
    {M : Type v} {E : Type w} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε)
    {E₁ E₂ : Submodule R E} (hCompl : IsCompl E₁ E₂)
    (hFin : IsFiniteDirectSumOfIndecomposables R E₁) {Y : Submodule R E}
    (hYE₁ : Y ≤ E₁) (hY_ess : TauCeti.IsEssential (Y.comap E₁.subtype))
    (hg : ∃ g : Y →ₗ[R] M, Function.Injective g) :
    ∃ X : Submodule R E, Y ≤ X ∧ Nonempty (X ≃ₗ[R] M) := by
  obtain ⟨g, hg_inj⟩ := hg
  have hInjE : Module.Injective R E := hε.moduleInjective
  have hInjE₁ : Module.Injective R E₁ := Module.Injective.of_isCompl hCompl
  let ι : Y →ₗ[R] E₁ := Y.subtype.codRestrict E₁ fun y ↦ hYE₁ y.2
  have hι : IsEssentialEmbedding ι := isEssentialEmbedding_codRestrict_subtype hYE₁ hY_ess
  obtain ⟨φ, hφ_comp0⟩ := hInjE.out ι hι.injective (ε ∘ₗ g)
  have hφ_comp : φ ∘ₗ ι = ε ∘ₗ g := LinearMap.ext hφ_comp0
  have hφ_inj : Function.Injective φ :=
    hι.isEssential_range.injective_of_injective_comp (hφ_comp.symm ▸ hε.injective.comp hg_inj)
  let E₁' : Submodule R E := LinearMap.range φ
  let e : E₁ ≃ₗ[R] E₁' := LinearEquiv.ofInjective φ hφ_inj
  obtain ⟨r, hr0⟩ := hInjE₁.out φ hφ_inj LinearMap.id
  let proj : E →ₗ[R] E₁' := e.toLinearMap ∘ₗ r
  have hproj : ∀ z : E₁', proj z = z := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact Subtype.ext (congrArg φ (hr0 x))
  have hCompl' : IsCompl E₁' (LinearMap.ker proj) := LinearMap.isCompl_of_proj hproj
  obtain ⟨α, hα⟩ := exists_aut_of_isCompl_finiteDirectSumOfIndecomposables hCompl hCompl' e hFin
  refine ⟨(LinearMap.range ε).map α.toLinearMap, fun y hy ↦ ?_,
    ⟨(α.submoduleMap (LinearMap.range ε)).symm.trans (LinearEquiv.ofInjective ε hε.injective).symm⟩⟩
  have hφy : φ (ι ⟨y, hy⟩) = ε (g ⟨y, hy⟩) := hφ_comp0 ⟨y, hy⟩
  refine ⟨ε (g ⟨y, hy⟩), ⟨g ⟨y, hy⟩, rfl⟩, ?_⟩
  rw [← hφy]
  exact hα (ι ⟨y, hy⟩)

/-- Relative-tightness form of the weak-injectivity lifting engine: if `ε : M →ₗ[R] E` is an
injective envelope (`[Small.{w} R]`), `IsCompl E₁ E₂`, `IsFiniteDirectSumOfIndecomposables R E₁`,
`Y ≤ E₁` is essential in `E₁`, and `IsRelTight R M Y`, then
`∃ X ≤ E, Y ≤ X ∧ Nonempty (X ≃ₗ[R] M)`. -/
theorem exists_submodule_le_and_equiv_of_isRelTight_of_isCompl_finiteIndec {R : Type u}
    {M : Type v} {E : Type w} [Ring R] [Small.{w} R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε)
    {E₁ E₂ : Submodule R E} (hCompl : IsCompl E₁ E₂)
    (hFin : IsFiniteDirectSumOfIndecomposables R E₁) {Y : Submodule R E}
    (hYE₁ : Y ≤ E₁) (hY_ess : TauCeti.IsEssential (Y.comap E₁.subtype))
    (hTight : IsRelTight R M Y) :
    ∃ X : Submodule R E, Y ≤ X ∧ Nonempty (X ≃ₗ[R] M) := by
  let q : (Y ⧸ (⊥ : Submodule R Y)) ≃ₗ[R] Y := Submodule.quotEquivOfEqBot ⊥ rfl
  obtain ⟨g₀, hg₀⟩ := (isRelTight_iff_of_isInjectiveEnvelope hε).mp hTight ⊥
    ⟨Y.subtype ∘ₗ q.toLinearMap, Y.injective_subtype.comp q.injective⟩
  exact exists_submodule_le_and_equiv_of_injective_of_isCompl_finiteIndec hε hCompl hFin hYE₁
    hY_ess ⟨g₀ ∘ₗ q.symm.toLinearMap, hg₀.comp q.symm.injective⟩

/-- Reduction of `IsWeaklyInjective R M` to containing every finitely generated submodule `S ≤ E`
inside an `M`-isomorphic submodule of the injective envelope `ε : M →ₗ[R] E`. -/
theorem isWeaklyInjective_of_forall_fg_range {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M]
    (h : ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
      TauCeti.IsInjectiveEnvelope ε → ∀ {S : Submodule R E}, S.FG →
        ∃ X : Submodule R E, S ≤ X ∧ Nonempty (X ≃ₗ[R] M)) :
    IsWeaklyInjective R M := by
  rw [isWeaklyInjective_def]
  intro N _ _ _
  rw [isWeaklyRelInjective_def]
  intro E _ _ ε hε σ
  have hfg : (LinearMap.range σ).FG := by
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := R) (M := N)).map σ
  exact h hε hfg

end Papers.arxiv_2411_12410

end

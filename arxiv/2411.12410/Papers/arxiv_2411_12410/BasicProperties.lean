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
public import Papers.arxiv_2411_12410.Defs

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Basic Properties of Tight, Essentially Tight, Quasi Tight, and Minimally Tight Modules

Establishes the foundational hierarchy, isomorphism invariance, product/essential-extension
closure, and quotient-factorization characterizations from Nasief Khlaif and Mohammad Saleh,
*Further Notes on Tightness* (`arXiv:2411.12410`).

## Main declarations

* Hierarchy implications (Section 2, Corollaries 4.3–4.5, Corollaries 4.16–4.17):
  `isWeaklyInjective_of_injective`, `IsWeaklyInjective.isTight`,
  `IsWeaklyInjective.isEssentiallyTight`, `IsTight.isQuasiTight`,
  `IsEssentiallyTight.isQuasiTight`, `IsWeaklyInjective.isQuasiTight`,
  `IsMinimallyTight.isTight`, `IsMinimallyTight.isEssentiallyTight`,
  `IsNonzeroMinimallyTight.isTight`, `IsNonzeroMinimallyTight.isEssentiallyTight`,
  `isRelMinimallyTight_iff_subsingleton`, `isMinimallyTight_iff_subsingleton`.
* Linear-equivalence invariance in `M` (`*_of_linearEquiv_left`, `*_of_linearEquiv`).
* Product envelopes and uniformity transfer (`isEssential_prod`, `injective_prod`,
  `isInjectiveEnvelope_prodMap`, `isUniform_iff_of_isEssentialEmbedding`).
* `prop_2_1_weaklyRelInjective_tfae`, `prop_2_1_essentiallyTight_tfae`: Proposition 2.1.
* `prop_3_5_isRelTight_iff_isRelEssentiallyTight_of_isUniform`,
  `prop_3_5_isTight_iff_isEssentiallyTight_of_isUniform`: Proposition 3.5.
* `isRelQuasiTight_of_submodule` (generalizing Theorem 4.8(1)), `thm_4_8_2_of_linearEquiv`,
  `thm_4_8_3_of_isEssentialEmbedding`: Theorem 4.8.
* `isRelQuasiTight_prod` (generalizing Theorem 4.9(1)), `thm_4_9_2_prod`, `thm_4_9_2_pi_fin`:
  Theorem 4.9.
* `lem_4_18_literal_tfae`, `lem_4_18_nonzero_tfae`: Lemma 4.18 (both literal and nonzero-quotient
  versions).

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Section 2 (line 74), Proposition 2.1 (lines 76–84).
  * Section 3.1, Proposition 3.5 (lines 162–169).
  * Section 4.1, Corollaries 4.3–4.5 (lines 239–255), Theorem 4.8 (lines 276–287),
    Theorem 4.9 (lines 289–299).
  * Section 4.2, Corollaries 4.16–4.17 (lines 364–376), Lemma 4.18 (lines 378–385).
-/

public section

namespace Papers.arxiv_2411_12410

universe u v v' w

/-! ### Essential Embedding Accessors -/

theorem IsEssentialEmbedding.injective {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {f : A →ₗ[R] B}
    (hf : IsEssentialEmbedding f) : Function.Injective f :=
  (isEssentialEmbedding_iff f).mp hf |>.1

theorem IsEssentialEmbedding.isEssential_range {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {f : A →ₗ[R] B}
    (hf : IsEssentialEmbedding f) : TauCeti.IsEssential (LinearMap.range f) :=
  (isEssentialEmbedding_iff f).mp hf |>.2

theorem IsEssentialEmbedding.mk {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {f : A →ₗ[R] B}
    (hinj : Function.Injective f) (hess : TauCeti.IsEssential (LinearMap.range f)) :
    IsEssentialEmbedding f :=
  (isEssentialEmbedding_iff f).mpr ⟨hinj, hess⟩

/-! ### Basic Hierarchy Implications (Section 2, Corollaries 4.3–4.5, Corollaries 4.16–4.17) -/

/-- Every injective module is weakly `N`-injective for every module `N`. -/
theorem isWeaklyRelInjective_of_injective {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [Small.{v} R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Injective R M] :
    IsWeaklyRelInjective R M N := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isWeaklyRelInjective_def]
  intro E _ _ ε hε σ
  have : Module.Injective R (ULift.{u} M) :=
    (Module.injective_iff_ulift_injective (R := R) (M := M)).mp inferInstance
  have hε' : TauCeti.IsInjectiveEnvelope (LinearMap.id : ULift.{u} M →ₗ[R] ULift.{u} M) :=
    TauCeti.isInjectiveEnvelope_id
  let eM : M ≃ₗ[R] ULift.{u} M := (ULift.moduleEquiv (R := R) (M := M)).symm
  have hεM : TauCeti.IsInjectiveEnvelope eM.toLinearMap :=
    hε'.comp eM.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨e, _⟩ := hε.exists_linearEquiv hεM
  refine ⟨⊤, le_top, ⟨(Submodule.topEquiv.trans e).trans eM.symm⟩⟩

/-- Every injective module is weakly injective. -/
theorem isWeaklyInjective_of_injective {R : Type u} {M : Type v} [Ring R] [Small.{v} R]
    [AddCommGroup M] [Module R M] [Module.Injective R M] : IsWeaklyInjective R M := by
  rw [isWeaklyInjective_def]
  exact fun _ _ _ _ ↦ isWeaklyRelInjective_of_injective

/-- Every weakly `N`-injective module is `N`-tight. -/
theorem IsWeaklyRelInjective.isRelTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsWeaklyRelInjective R M N) : IsRelTight R M N := by
  rw [isWeaklyRelInjective_def] at h; rw [isRelTight_def]
  intro E _ _ ε hε K ⟨f, hf⟩
  obtain ⟨X, hX, ⟨eX⟩⟩ := h hε (f ∘ₗ K.mkQ)
  have hrange : LinearMap.range f ≤ X := by
    rintro _ ⟨q, rfl⟩; obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q; exact hX ⟨n, rfl⟩
  let fX : (N ⧸ K) →ₗ[R] X := f.codRestrict X fun q ↦ hrange ⟨q, rfl⟩
  exact ⟨eX.toLinearMap ∘ₗ fX, eX.injective.comp fun _ _ hab ↦ hf (congrArg Subtype.val hab)⟩

/-- Every weakly `N`-injective module is essentially `N`-tight. -/
theorem IsWeaklyRelInjective.isRelEssentiallyTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsWeaklyRelInjective R M N) : IsRelEssentiallyTight R M N := by
  rw [isWeaklyRelInjective_def] at h; rw [isRelEssentiallyTight_def]
  intro E _ _ ε hε K ⟨f, hf⟩
  obtain ⟨X, hX, ⟨eX⟩⟩ := h hε (f ∘ₗ K.mkQ)
  have hrange : LinearMap.range f ≤ X := by
    rintro _ ⟨q, rfl⟩; obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q; exact hX ⟨n, rfl⟩
  let fX : (N ⧸ K) →ₗ[R] X := f.codRestrict X fun q ↦ hrange ⟨q, rfl⟩
  have hfX_inj : Function.Injective fX := fun _ _ hab ↦ hf.injective (congrArg Subtype.val hab)
  have hfX_ess : TauCeti.IsEssential (LinearMap.range fX) := by
    rw [TauCeti.isEssential_iff]
    intro L hL
    have hdisj : LinearMap.range f ⊓ L.map X.subtype = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨q, rfl⟩, ⟨x, hxL, hxy⟩⟩
      have hmem : x ∈ LinearMap.range fX ⊓ L := ⟨⟨q, Subtype.ext hxy.symm⟩, hxL⟩
      rw [hL, Submodule.mem_bot] at hmem
      rw [← hxy, hmem]; exact Submodule.zero_mem _
    have hLbot : L.map X.subtype = ⊥ := (TauCeti.isEssential_iff.mp hf.isEssential_range) _ hdisj
    ext ⟨x, hx⟩
    simp only [Submodule.mem_bot]
    constructor
    · intro hmem
      have hx0 : x ∈ L.map X.subtype := ⟨⟨x, hx⟩, hmem, rfl⟩
      rw [hLbot, Submodule.mem_bot] at hx0
      exact Subtype.ext hx0
    · intro h0; rw [h0]; exact L.zero_mem
  exact ⟨eX.toLinearMap ∘ₗ fX,
    (isEssentialEmbedding_of_linearEquiv eX).comp (.mk hfX_inj hfX_ess)⟩

/-- Every weakly injective module is tight (Section 2, line 74). -/
theorem IsWeaklyInjective.isTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsWeaklyInjective R M) : IsTight R M := by
  rw [isWeaklyInjective_def] at h; rw [isTight_def]; exact fun N _ _ _ ↦ (h N).isRelTight

/-- Every weakly injective module is essentially tight (Section 2, line 74). -/
theorem IsWeaklyInjective.isEssentiallyTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsWeaklyInjective R M) : IsEssentiallyTight R M := by
  rw [isWeaklyInjective_def] at h; rw [isEssentiallyTight_def]
  exact fun N _ _ _ ↦ (h N).isRelEssentiallyTight

/-- Every `N`-tight module is quasi `N`-tight. -/
theorem IsRelTight.isRelQuasiTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelTight R M N) : IsRelQuasiTight R M N := by
  rw [isRelTight_def] at h; rw [isRelQuasiTight_def]
  exact fun hε K ⟨f, hf⟩ ↦ h hε K ⟨f, hf.injective⟩

/-- Every tight module is quasi tight (Corollary 4.3). -/
theorem IsTight.isQuasiTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsTight R M) : IsQuasiTight R M := by
  rw [isTight_def] at h; rw [isQuasiTight_def]; exact fun N _ _ _ ↦ (h N).isRelQuasiTight

/-- Every essentially `N`-tight module is quasi `N`-tight. -/
theorem IsRelEssentiallyTight.isRelQuasiTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelEssentiallyTight R M N) : IsRelQuasiTight R M N := by
  rw [isRelEssentiallyTight_def] at h; rw [isRelQuasiTight_def]
  exact fun hε K hf ↦ let ⟨g, hg⟩ := h hε K hf; ⟨g, hg.injective⟩

/-- Every essentially tight module is quasi tight (Corollary 4.4). -/
theorem IsEssentiallyTight.isQuasiTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsEssentiallyTight R M) : IsQuasiTight R M := by
  rw [isEssentiallyTight_def] at h; rw [isQuasiTight_def]
  exact fun N _ _ _ ↦ (h N).isRelQuasiTight

/-- Every weakly injective module is quasi tight (Corollary 4.5). -/
theorem IsWeaklyInjective.isQuasiTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsWeaklyInjective R M) : IsQuasiTight R M :=
  h.isTight.isQuasiTight

/-- Every literal minimally `N`-tight module is `N`-tight. -/
theorem IsRelMinimallyTight.isRelTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelMinimallyTight R M N) : IsRelTight R M N := by
  rw [isRelMinimallyTight_def] at h; rw [isRelTight_def]
  exact fun hε K hf ↦ let ⟨g, hg⟩ := h hε K hf; ⟨g, hg.injective⟩

/-- Every literal minimally `N`-tight module is essentially `N`-tight. -/
theorem IsRelMinimallyTight.isRelEssentiallyTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelMinimallyTight R M N) : IsRelEssentiallyTight R M N := by
  rw [isRelMinimallyTight_def] at h; rw [isRelEssentiallyTight_def]
  exact fun hε K ⟨f, hf⟩ ↦ h hε K ⟨f, hf.injective⟩

/-- Every literal minimally tight module is tight (Corollary 4.16). -/
theorem IsMinimallyTight.isTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsMinimallyTight R M) : IsTight R M := by
  rw [isMinimallyTight_def] at h; rw [isTight_def]; exact fun N _ _ _ ↦ (h N).isRelTight

/-- Every literal minimally tight module is essentially tight (Corollary 4.17). -/
theorem IsMinimallyTight.isEssentiallyTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsMinimallyTight R M) : IsEssentiallyTight R M := by
  rw [isMinimallyTight_def] at h; rw [isEssentiallyTight_def]
  exact fun N _ _ _ ↦ (h N).isRelEssentiallyTight

/-- Every nonzero-minimally `N`-tight module is `N`-tight. -/
theorem IsRelNonzeroMinimallyTight.isRelTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelNonzeroMinimallyTight R M N) : IsRelTight R M N := by
  rw [isRelNonzeroMinimallyTight_def] at h; rw [isRelTight_def]
  intro E _ _ ε hε K hf
  by_cases hK : K = ⊤
  · have : Subsingleton (N ⧸ K) := Submodule.Quotient.subsingleton_iff.mpr hK
    exact ⟨0, fun a b _ ↦ Subsingleton.elim a b⟩
  · obtain ⟨g, hg⟩ := h hε K hK hf
    exact ⟨g, hg.injective⟩

/-- Every nonzero-minimally `N`-tight module is essentially `N`-tight. -/
theorem IsRelNonzeroMinimallyTight.isRelEssentiallyTight {R : Type u} {M : Type v} {N : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelNonzeroMinimallyTight R M N) : IsRelEssentiallyTight R M N := by
  rw [isRelNonzeroMinimallyTight_def] at h; rw [isRelEssentiallyTight_def]
  intro E _ _ ε hε K ⟨f, hf⟩
  by_cases hK : K = ⊤
  · have : Subsingleton (N ⧸ K) := Submodule.Quotient.subsingleton_iff.mpr hK
    have hE_sub : Subsingleton E := by
      have hbot : LinearMap.range f = ⊥ := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
          fun hy ↦ ⟨0, by simp [hy]⟩⟩
      exact TauCeti.isEssential_bot_iff.mp (hbot ▸ hf.isEssential_range)
    have : Subsingleton M := Function.Injective.subsingleton hε.injective
    exact ⟨0, .mk (fun a b _ ↦ Subsingleton.elim a b)
      (by rw [TauCeti.isEssential_iff]; intro L _; exact Subsingleton.elim _ _)⟩
  · exact h hε K hK ⟨f, hf.injective⟩

/-- Every nonzero-minimally tight module is tight (Corollary 4.16, nonzero-quotient version). -/
theorem IsNonzeroMinimallyTight.isTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsNonzeroMinimallyTight R M) : IsTight R M := by
  rw [isNonzeroMinimallyTight_def] at h; rw [isTight_def]; exact fun N _ _ _ ↦ (h N).isRelTight

/-- Every nonzero-minimally tight module is essentially tight (Corollary 4.17, nonzero-quotient
version). -/
theorem IsNonzeroMinimallyTight.isEssentiallyTight {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : IsNonzeroMinimallyTight R M) : IsEssentiallyTight R M := by
  rw [isNonzeroMinimallyTight_def] at h; rw [isEssentiallyTight_def]
  exact fun N _ _ _ ↦ (h N).isRelEssentiallyTight

/-- Under literal Definition 4.14 (allowing `K = ⊤`), a module `M` is minimally `N`-tight if and
only if `M` is trivial (`Subsingleton M`). -/
theorem isRelMinimallyTight_iff_subsingleton {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsRelMinimallyTight R M N ↔ Subsingleton M := by
  rw [isRelMinimallyTight_def]
  constructor
  · intro h
    obtain ⟨E, _, _, ε, hε⟩ := exists_isInjectiveEnvelope_max R M
    have : Subsingleton (N ⧸ (⊤ : Submodule R N)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    obtain ⟨g, hg⟩ := h hε ⊤ ⟨0, fun a b _ ↦ Subsingleton.elim a b⟩
    have hbot : LinearMap.range g = ⊥ := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
        fun hy ↦ ⟨0, by simp [hy]⟩⟩
    exact TauCeti.isEssential_bot_iff.mp (hbot ▸ hg.isEssential_range)
  · intro hM E _ _ ε hε K ⟨f, hf⟩
    have : Subsingleton E := by
      have hbot : LinearMap.range ε = ⊥ := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
          fun hy ↦ ⟨0, by simp [hy]⟩⟩
      exact TauCeti.isEssential_bot_iff.mp (hbot ▸ hε.isEssential_range)
    have : Subsingleton (N ⧸ K) := Function.Injective.subsingleton hf
    exact ⟨0, .mk (fun a b _ ↦ Subsingleton.elim a b)
      (by rw [TauCeti.isEssential_iff]; intro L _; exact Subsingleton.elim _ _)⟩

/-- Under literal Definition 4.15, a module `M` is minimally tight iff `M` is trivial. -/
theorem isMinimallyTight_iff_subsingleton {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] : IsMinimallyTight R M ↔ Subsingleton M := by
  rw [isMinimallyTight_def]
  exact ⟨fun h ↦ (isRelMinimallyTight_iff_subsingleton (R := R) (M := M) (N := R)).mp (h R),
    fun h N _ _ _ ↦ (isRelMinimallyTight_iff_subsingleton (R := R) (M := M) (N := N)).mpr h⟩

/-! ### Invariance Under Linear Equivalences in `M` -/

theorem isWeaklyRelInjective_of_linearEquiv_left {R : Type u} {M₁ : Type v} {M₂ : Type v'}
    {N : Type w} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] (e : M₁ ≃ₗ[R] M₂) (h : IsWeaklyRelInjective R M₁ N) :
    IsWeaklyRelInjective R M₂ N := by
  have : Small.{max u v'} R := ⟨ULift.{v'} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isWeaklyRelInjective_def]
  intro E _ _ ε hε σ
  have hε₁ := hε.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨X, hX, ⟨eX⟩⟩ := (isWeaklyRelInjective_iff_of_isInjectiveEnvelope hε₁).mp h σ
  exact ⟨X, hX, ⟨eX.trans e⟩⟩

theorem isWeaklyInjective_of_linearEquiv {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (h : IsWeaklyInjective R M₁) : IsWeaklyInjective R M₂ := by
  rw [isWeaklyInjective_def] at h ⊢
  exact fun N _ _ _ ↦ isWeaklyRelInjective_of_linearEquiv_left e (h N)

theorem isRelTight_of_linearEquiv_left {R : Type u} {M₁ : Type v} {M₂ : Type v'} {N : Type w}
    [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] (e : M₁ ≃ₗ[R] M₂) (h : IsRelTight R M₁ N) :
    IsRelTight R M₂ N := by
  have : Small.{max u v'} R := ⟨ULift.{v'} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isRelTight_def]
  intro E _ _ ε hε K hf
  have hε₁ := hε.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨g, hg⟩ := (isRelTight_iff_of_isInjectiveEnvelope hε₁).mp h K hf
  exact ⟨e.toLinearMap ∘ₗ g, e.injective.comp hg⟩

theorem isTight_of_linearEquiv {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (h : IsTight R M₁) : IsTight R M₂ := by
  rw [isTight_def] at h ⊢
  exact fun N _ _ _ ↦ isRelTight_of_linearEquiv_left e (h N)

theorem isRelEssentiallyTight_of_linearEquiv_left {R : Type u} {M₁ : Type v} {M₂ : Type v'}
    {N : Type w} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] (e : M₁ ≃ₗ[R] M₂) (h : IsRelEssentiallyTight R M₁ N) :
    IsRelEssentiallyTight R M₂ N := by
  have : Small.{max u v'} R := ⟨ULift.{v'} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isRelEssentiallyTight_def]
  intro E _ _ ε hε K hf
  have hε₁ := hε.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨g, hg⟩ := (isRelEssentiallyTight_iff_of_isInjectiveEnvelope hε₁).mp h K hf
  exact ⟨e.toLinearMap ∘ₗ g, (isEssentialEmbedding_of_linearEquiv e).comp hg⟩

theorem isEssentiallyTight_of_linearEquiv {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (h : IsEssentiallyTight R M₁) : IsEssentiallyTight R M₂ := by
  rw [isEssentiallyTight_def] at h ⊢
  exact fun N _ _ _ ↦ isRelEssentiallyTight_of_linearEquiv_left e (h N)

theorem isRelQuasiTight_of_linearEquiv_left {R : Type u} {M₁ : Type v} {M₂ : Type v'} {N : Type w}
    [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] (e : M₁ ≃ₗ[R] M₂) (h : IsRelQuasiTight R M₁ N) :
    IsRelQuasiTight R M₂ N := by
  have : Small.{max u v'} R := ⟨ULift.{v'} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isRelQuasiTight_def]
  intro E _ _ ε hε K hf
  have hε₁ := hε.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨g, hg⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hε₁).mp h K hf
  exact ⟨e.toLinearMap ∘ₗ g, e.injective.comp hg⟩

theorem isQuasiTight_of_linearEquiv {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (h : IsQuasiTight R M₁) : IsQuasiTight R M₂ := by
  rw [isQuasiTight_def] at h ⊢
  exact fun N _ _ _ ↦ isRelQuasiTight_of_linearEquiv_left e (h N)

theorem isRelNonzeroMinimallyTight_of_linearEquiv_left {R : Type u} {M₁ : Type v} {M₂ : Type v'}
    {N : Type w} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] (e : M₁ ≃ₗ[R] M₂) (h : IsRelNonzeroMinimallyTight R M₁ N) :
    IsRelNonzeroMinimallyTight R M₂ N := by
  have : Small.{max u v'} R := ⟨ULift.{v'} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isRelNonzeroMinimallyTight_def]
  intro E _ _ ε hε K hK hf
  have hε₁ := hε.comp e.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨g, hg⟩ := (isRelNonzeroMinimallyTight_iff_of_isInjectiveEnvelope hε₁).mp h K hK hf
  exact ⟨e.toLinearMap ∘ₗ g, (isEssentialEmbedding_of_linearEquiv e).comp hg⟩

theorem isNonzeroMinimallyTight_of_linearEquiv {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (h : IsNonzeroMinimallyTight R M₁) : IsNonzeroMinimallyTight R M₂ := by
  rw [isNonzeroMinimallyTight_def] at h ⊢
  exact fun N _ _ _ ↦ isRelNonzeroMinimallyTight_of_linearEquiv_left e (h N)

/-! ### Essential Submodules, Product Envelopes, and Uniformity Transfer -/

/-- The product of two essential submodules is essential in the product module. -/
theorem isEssential_prod {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {A : Submodule R M₁} {B : Submodule R M₂}
    (hA : TauCeti.IsEssential A) (hB : TauCeti.IsEssential B) :
    TauCeti.IsEssential (A.prod B) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  rintro ⟨a, b⟩ hab
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun hb ↦ hab (Prod.ext rfl hb)
    obtain ⟨r, hrB, hr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hB) b hb
    exact ⟨r, ⟨by simp, hrB⟩, fun h0 ↦ hr0 (congrArg Prod.snd h0)⟩
  · obtain ⟨r, hrA, hr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hA) a ha
    by_cases hrb : r • b = 0
    · refine ⟨r, ⟨hrA, ?_⟩, fun h0 ↦ hr0 (congrArg Prod.fst h0)⟩
      change r • b ∈ B; rw [hrb]; exact B.zero_mem
    · obtain ⟨t, htB, ht0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hB) (r • b) hrb
      refine ⟨t * r, ⟨?_, ?_⟩, fun h0 ↦ ht0 ?_⟩
      · change (t * r) • a ∈ A; rw [mul_smul]; exact A.smul_mem t hrA
      · change (t * r) • b ∈ B; rw [mul_smul]; exact htB
      · have h2 := congrArg Prod.snd h0; simpa [mul_smul] using h2

/-- A binary product of injective modules (over a universe-small ring) is injective. -/
theorem injective_prod {R : Type u} {E₁ E₂ : Type v} [Ring R] [Small.{v} R]
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    [Module.Injective R E₁] [Module.Injective R E₂] : Module.Injective R (E₁ × E₂) := by
  rw [← Module.Baer.iff_injective]
  have h1 : Module.Baer R E₁ := Module.Baer.of_injective inferInstance
  have h2 : Module.Baer R E₂ := Module.Baer.of_injective inferInstance
  intro I g
  obtain ⟨h₁, hh₁⟩ := h1 I (LinearMap.fst R E₁ E₂ ∘ₗ g)
  obtain ⟨h₂, hh₂⟩ := h2 I (LinearMap.snd R E₁ E₂ ∘ₗ g)
  refine ⟨LinearMap.prod h₁ h₂, fun x hx ↦ Prod.ext (hh₁ x hx) (hh₂ x hx)⟩

/-- The product of two injective envelopes is an injective envelope of the product module. -/
theorem isInjectiveEnvelope_prodMap {R : Type u} {M₁ : Type v} {M₂ : Type v'} {E₁ E₂ : Type w}
    [Ring R] [Small.{w} R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    {ε₁ : M₁ →ₗ[R] E₁} {ε₂ : M₂ →ₗ[R] E₂}
    (h₁ : TauCeti.IsInjectiveEnvelope ε₁) (h₂ : TauCeti.IsInjectiveEnvelope ε₂) :
    TauCeti.IsInjectiveEnvelope (LinearMap.prodMap ε₁ ε₂) := by
  have : Module.Injective R E₁ := h₁.moduleInjective
  have : Module.Injective R E₂ := h₂.moduleInjective
  refine ⟨injective_prod, h₁.injective.prodMap h₂.injective, ?_⟩
  have hrange : LinearMap.range (LinearMap.prodMap ε₁ ε₂) =
      (LinearMap.range ε₁).prod (LinearMap.range ε₂) := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, Submodule.mem_prod, LinearMap.prodMap_apply, Prod.mk.injEq]
    exact ⟨fun ⟨⟨a, b⟩, h1, h2⟩ ↦ ⟨⟨a, h1⟩, ⟨b, h2⟩⟩,
      fun ⟨⟨a, h1⟩, ⟨b, h2⟩⟩ ↦ ⟨⟨a, b⟩, h1, h2⟩⟩
  rw [hrange]
  exact isEssential_prod h₁.isEssential_range h₂.isEssential_range

/-- Uniformity is preserved and reflected by essential embeddings. -/
theorem isUniform_iff_of_isEssentialEmbedding {R : Type u} {M : Type v} {E : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    {f : M →ₗ[R] E} (hf : IsEssentialEmbedding f) :
    Module.IsUniform R M ↔ Module.IsUniform R E := by
  rw [Module.isUniform_iff_inf_ne_bot, Module.isUniform_iff_inf_ne_bot]
  constructor
  · rintro ⟨hM_nt, hM_inf⟩
    refine ⟨Function.Injective.nontrivial hf.injective, fun A B hA hB hAB ↦ ?_⟩
    have hAf : A ⊓ LinearMap.range f ≠ ⊥ := fun h0 ↦
      hA ((TauCeti.isEssential_iff.mp hf.isEssential_range) A (by rwa [inf_comm]))
    have hBf : B ⊓ LinearMap.range f ≠ ⊥ := fun h0 ↦
      hB ((TauCeti.isEssential_iff.mp hf.isEssential_range) B (by rwa [inf_comm]))
    have hA' : A.comap f ≠ ⊥ := by
      intro h0; apply hAf; rw [eq_bot_iff]; rintro y ⟨hyA, ⟨x, rfl⟩⟩
      have hx : x ∈ A.comap f := hyA; rw [h0, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact Submodule.zero_mem _
    have hB' : B.comap f ≠ ⊥ := by
      intro h0; apply hBf; rw [eq_bot_iff]; rintro y ⟨hyB, ⟨x, rfl⟩⟩
      have hx : x ∈ B.comap f := hyB; rw [h0, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact Submodule.zero_mem _
    obtain ⟨x, hxAB, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hM_inf hA' hB')
    have hfx : f x ∈ A ⊓ B := hxAB
    rw [hAB, Submodule.mem_bot] at hfx
    exact hx0 (hf.injective (by simpa using hfx))
  · rintro ⟨hE_nt, hE_inf⟩
    have hM_nt : Nontrivial M := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      have hbot : LinearMap.range f = ⊥ := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
          fun hy ↦ ⟨0, by simp [hy]⟩⟩
      exact not_subsingleton E (TauCeti.isEssential_bot_iff.mp (hbot ▸ hf.isEssential_range))
    refine ⟨hM_nt, fun A B hA hB hAB ↦ ?_⟩
    have hAf : A.map f ≠ ⊥ := by
      intro h0; apply hA; rw [eq_bot_iff]; intro x hx
      have : f x ∈ A.map f := ⟨x, hx, rfl⟩; rw [h0, Submodule.mem_bot] at this
      exact hf.injective (by simpa using this)
    have hBf : B.map f ≠ ⊥ := by
      intro h0; apply hB; rw [eq_bot_iff]; intro x hx
      have : f x ∈ B.map f := ⟨x, hx, rfl⟩; rw [h0, Submodule.mem_bot] at this
      exact hf.injective (by simpa using this)
    obtain ⟨y, ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩, hy0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hE_inf hAf hBf)
    have hab : b = a := hf.injective hba; subst hab
    have hmem : b ∈ A ⊓ B := ⟨ha, hb⟩; rw [hAB, Submodule.mem_bot] at hmem
    exact hy0 (by rw [hmem, map_zero])

/-! ### Proposition 2.1 -/

private lemma quot_quot_equiv {R : Type u} {N : Type w} [Ring R] [AddCommGroup N] [Module R N]
    (K : Submodule R N) (L : Submodule R (N ⧸ K)) :
    Nonempty (((N ⧸ K) ⧸ L) ≃ₗ[R] (N ⧸ L.comap K.mkQ)) := by
  have hle : K ≤ L.comap K.mkQ := fun x hx ↦ by
    change K.mkQ x ∈ L
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact L.zero_mem
  have hmap : (L.comap K.mkQ).map K.mkQ = L :=
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K) L
  exact ⟨(Submodule.quotEquivOfEq L ((L.comap K.mkQ).map K.mkQ) hmap.symm).trans
    (Submodule.quotientQuotientEquivQuotient K (L.comap K.mkQ) hle)⟩

/-- **Proposition 2.1 (weakly `N`-injective part)** (`paper.tex` lines 76–84). -/
theorem prop_2_1_weaklyRelInjective_tfae {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    List.TFAE [
      IsWeaklyRelInjective R M N,
      ∀ K : Submodule R N, IsWeaklyRelInjective R M (N ⧸ K),
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ (K : Submodule R N) (h : (N ⧸ K) →ₗ[R] E), Function.Injective h →
            ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
              Function.Injective σ ∧ Function.Injective g ∧ σ ∘ₗ g = h
    ] := by
  tfae_have 1 → 2 := by
    intro h K; rw [isWeaklyRelInjective_def] at h ⊢; intro E _ _ ε hε σ
    obtain ⟨X, hX, hXM⟩ := h hε (σ ∘ₗ K.mkQ)
    refine ⟨X, ?_, hXM⟩
    rintro _ ⟨q, rfl⟩; obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q; exact hX ⟨n, rfl⟩
  tfae_have 2 → 1 := fun h ↦
    isWeaklyRelInjective_of_linearEquiv_right (Submodule.quotEquivOfEqBot ⊥ rfl) (h ⊥)
  tfae_have 1 → 3 := by
    intro h E _ _ ε hε K f hf; rw [isWeaklyRelInjective_def] at h
    obtain ⟨X, hX, ⟨eX⟩⟩ := h hε (f ∘ₗ K.mkQ)
    have hrange : LinearMap.range f ≤ X := by
      rintro _ ⟨q, rfl⟩; obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q; exact hX ⟨n, rfl⟩
    let fX : (N ⧸ K) →ₗ[R] X := f.codRestrict X fun q ↦ hrange ⟨q, rfl⟩
    refine ⟨X.subtype ∘ₗ eX.symm.toLinearMap, eX.toLinearMap ∘ₗ fX,
      X.subtype_injective.comp eX.symm.injective,
      eX.injective.comp fun _ _ hab ↦ hf (congrArg Subtype.val hab), by ext q; simp [fX]⟩
  tfae_have 3 → 1 := by
    intro h; rw [isWeaklyRelInjective_def]; intro E _ _ ε hε φ
    let K : Submodule R N := LinearMap.ker φ
    let f : (N ⧸ K) →ₗ[R] E := Submodule.liftQ K φ le_rfl
    have hf : Function.Injective f :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot K φ le_rfl le_rfl)
    obtain ⟨σ, g, hσ, _, hcomp⟩ := h hε K f hf
    refine ⟨LinearMap.range σ, ?_, ⟨(LinearEquiv.ofInjective σ hσ).symm⟩⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨g (K.mkQ n), by simpa [f] using LinearMap.congr_fun hcomp (K.mkQ n)⟩
  tfae_finish

/-- **Proposition 2.1 (essentially `N`-tight part)** (`paper.tex` lines 76–84). -/
theorem prop_2_1_essentiallyTight_tfae {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    List.TFAE [
      IsRelEssentiallyTight R M N,
      ∀ K : Submodule R N, IsRelEssentiallyTight R M (N ⧸ K),
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ (K : Submodule R N) (h : (N ⧸ K) →ₗ[R] E), IsEssentialEmbedding h →
            ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
              IsEssentialEmbedding σ ∧ IsEssentialEmbedding g ∧ σ ∘ₗ g = h
    ] := by
  tfae_have 1 → 2 := by
    intro h K; rw [isRelEssentiallyTight_def] at h ⊢; intro E _ _ ε hε L ⟨f, hf⟩
    obtain ⟨q⟩ := quot_quot_equiv K L
    obtain ⟨g, hg⟩ := h hε (L.comap K.mkQ)
      ⟨f ∘ₗ q.symm.toLinearMap, hf.comp (isEssentialEmbedding_of_linearEquiv q.symm)⟩
    exact ⟨g ∘ₗ q.toLinearMap, hg.comp (isEssentialEmbedding_of_linearEquiv q)⟩
  tfae_have 2 → 1 := fun h ↦
    isRelEssentiallyTight_of_linearEquiv_right (Submodule.quotEquivOfEqBot ⊥ rfl) (h ⊥)
  tfae_have 1 → 3 := by
    intro h E _ _ ε hε K f hf; rw [isRelEssentiallyTight_def] at h
    obtain ⟨g, hg⟩ := h hε K ⟨f, hf⟩
    have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
    obtain ⟨σ, hσ⟩ :=
      (Module.Baer.of_injective hε.moduleInjective).extension_property g hg.injective f
    have hσ_inj : Function.Injective σ :=
      hg.isEssential_range.injective_of_injective_comp (by rw [hσ]; exact hf.injective)
    have hσ_ess : TauCeti.IsEssential (LinearMap.range σ) :=
      hf.isEssential_range.mono (by rw [← hσ]; exact LinearMap.range_comp_le_range g σ)
    exact ⟨σ, g, .mk hσ_inj hσ_ess, hg, hσ⟩
  tfae_have 3 → 1 := by
    intro h; rw [isRelEssentiallyTight_def]; intro E _ _ ε hε K ⟨f, hf⟩
    obtain ⟨_, g, _, hg, _⟩ := h hε K f hf; exact ⟨g, hg⟩
  tfae_finish

/-! ### Proposition 3.5 (Uniform Modules) -/

/-- **Proposition 3.5** (`paper.tex` lines 162–169): for a uniform module `M`, `N`-tightness is
equivalent to essential `N`-tightness. -/
theorem prop_3_5_isRelTight_iff_isRelEssentiallyTight_of_isUniform
    {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : Module.IsUniform R M) :
    IsRelTight R M N ↔ IsRelEssentiallyTight R M N := by
  rw [isRelTight_def, isRelEssentiallyTight_def]
  constructor
  · intro h E _ _ ε hε K ⟨f, hf⟩
    have hE_unif : Module.IsUniform R E :=
      (isUniform_iff_of_isEssentialEmbedding (.mk hε.injective hε.isEssential_range)).mp hM
    have : Nontrivial E := hE_unif.nontrivial
    obtain ⟨g, hg⟩ := h hε K ⟨f, hf.injective⟩
    have hrange_ne : LinearMap.range g ≠ ⊥ := by
      intro hbot
      have : Subsingleton (N ⧸ K) := ⟨fun a b ↦ hg (by
        have ha : g a ∈ LinearMap.range g := ⟨a, rfl⟩
        have hb : g b ∈ LinearMap.range g := ⟨b, rfl⟩
        rw [hbot, Submodule.mem_bot] at ha hb; exact ha.trans hb.symm)⟩
      have hfbot : LinearMap.range f = ⊥ := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
          fun hy ↦ ⟨0, by simp [hy]⟩⟩
      exact not_subsingleton E (TauCeti.isEssential_bot_iff.mp (hfbot ▸ hf.isEssential_range))
    exact ⟨g, .mk hg (hM.isEssential_of_ne_bot hrange_ne)⟩
  · intro h E _ _ ε hε K ⟨f, hf⟩
    have hE_unif : Module.IsUniform R E :=
      (isUniform_iff_of_isEssentialEmbedding (.mk hε.injective hε.isEssential_range)).mp hM
    by_cases hK : K = ⊤
    · have : Subsingleton (N ⧸ K) := Submodule.Quotient.subsingleton_iff.mpr hK
      exact ⟨0, fun a b _ ↦ Subsingleton.elim a b⟩
    · have hrange_ne : LinearMap.range f ≠ ⊥ := by
        intro hbot; apply hK; rw [eq_top_iff]; intro n _
        have hfn : f (K.mkQ n) ∈ LinearMap.range f := ⟨K.mkQ n, rfl⟩
        rw [hbot, Submodule.mem_bot] at hfn
        exact (Submodule.Quotient.mk_eq_zero K).mp (hf (by simpa using hfn))
      obtain ⟨g, hg⟩ := h hε K ⟨f, .mk hf (hE_unif.isEssential_of_ne_bot hrange_ne)⟩
      exact ⟨g, hg.injective⟩

/-- Corollary of Proposition 3.5: a uniform module is tight iff it is essentially tight. -/
theorem prop_3_5_isTight_iff_isEssentiallyTight_of_isUniform
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) : IsTight R M ↔ IsEssentiallyTight R M := by
  rw [isTight_def, isEssentiallyTight_def]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    prop_3_5_isRelTight_iff_isRelEssentiallyTight_of_isUniform hM

/-! ### Theorem 4.8 (Quasi-Tight Transfer Properties) -/

/-- Generalization of **Theorem 4.8(1)** (`paper.tex` line 279): if `M` is quasi `N`-tight, then
`M` is quasi `K`-tight for every submodule `K ≤ N` (whether or not `K` is essential in `N`). -/
theorem isRelQuasiTight_of_submodule {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsRelQuasiTight R M N) (K : Submodule R N) : IsRelQuasiTight R M K := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isRelQuasiTight_def] at h ⊢
  intro E _ _ ε hε L ⟨f, hf⟩
  let L' : Submodule R N := L.map K.subtype
  have hle : L ≤ L'.comap K.subtype := Submodule.le_comap_map K.subtype L
  let ι : (K ⧸ L) →ₗ[R] (N ⧸ L') := Submodule.mapQ L L' K.subtype hle
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
    obtain ⟨y, hyL, hyx⟩ := (Submodule.Quotient.mk_eq_zero L').mp hq
    have hxy : y = x := Subtype.ext hyx; subst hxy
    exact (Submodule.Quotient.mk_eq_zero L).mpr hyL
  obtain ⟨F, hF⟩ := (Module.Baer.of_injective hε.moduleInjective).extension_property ι hι_inj f
  let J : Submodule R N := (LinearMap.ker F).comap L'.mkQ
  have hL'J : L' ≤ J := fun x hx ↦ by
    change F (L'.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L').mpr hx, map_zero]
  let Fbar : (N ⧸ J) →ₗ[R] E := Submodule.liftQ J (F ∘ₗ L'.mkQ) fun _ hx ↦ hx
  have hFbar_inj : Function.Injective Fbar := by
    rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective J q
    exact (Submodule.Quotient.mk_eq_zero J).mpr hq
  have hFbar_ess : TauCeti.IsEssential (LinearMap.range Fbar) := by
    refine hf.isEssential_range.mono ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
    refine ⟨J.mkQ (x : N), ?_⟩
    have hFx : F (L'.mkQ (x : N)) = f (L.mkQ x) := by
      simpa [ι] using LinearMap.congr_fun hF (L.mkQ x)
    exact hFx
  obtain ⟨g, hg⟩ := h hε J ⟨Fbar, .mk hFbar_inj hFbar_ess⟩
  let ψ : (K ⧸ L) →ₗ[R] (N ⧸ J) :=
    Submodule.mapQ L J K.subtype (le_trans hle (Submodule.comap_mono hL'J))
  have hψ_inj : Function.Injective ψ := by
    intro a b hab; apply hf.injective
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L b
    have hFx : F (L'.mkQ (x : N)) = f (L.mkQ x) := by
      simpa [ι] using LinearMap.congr_fun hF (L.mkQ x)
    have hFy : F (L'.mkQ (y : N)) = f (L.mkQ y) := by
      simpa [ι] using LinearMap.congr_fun hF (L.mkQ y)
    have hEq : F (L'.mkQ (x : N)) = F (L'.mkQ (y : N)) := congrArg Fbar hab
    exact hFx.symm.trans (hEq.trans hFy)
  exact ⟨g ∘ₗ ψ, hg.comp hψ_inj⟩

/-- **Theorem 4.8(2)** (`paper.tex` line 280): if `M` is quasi `N`-tight and `K ≃ₗ[R] N`, then `M`
is quasi `K`-tight. -/
theorem thm_4_8_2_of_linearEquiv {R : Type u} {M : Type v} {N : Type w} {K : Type v'} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    (h : IsRelQuasiTight R M N) (e : K ≃ₗ[R] N) : IsRelQuasiTight R M K :=
  isRelQuasiTight_of_linearEquiv_right e.symm h

/-- **Theorem 4.8(3)** (`paper.tex` line 281): if `M` is quasi `N`-tight and `L` is an essential
extension of `M`, then `L` is quasi `N`-tight. -/
theorem thm_4_8_3_of_isEssentialEmbedding {R : Type u} {M : Type v} {L : Type v'} {N : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
    [AddCommGroup N] [Module R N]
    (h : IsRelQuasiTight R M N) {j : M →ₗ[R] L} (hj : IsEssentialEmbedding j) :
    IsRelQuasiTight R L N := by
  have : Small.{max u v'} R := ⟨ULift.{v'} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isRelQuasiTight_def]
  intro E _ _ ε hε K hf
  have hεM : TauCeti.IsInjectiveEnvelope (ε ∘ₗ j) := hε.comp hj.injective hj.isEssential_range
  obtain ⟨g, hg⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hεM).mp h K hf
  exact ⟨j ∘ₗ g, hj.injective.comp hg⟩

/-! ### Theorem 4.9 (Direct Sums of Quasi Tight Modules) -/

/-- Generalization of **Theorem 4.9(1)** (`paper.tex` line 292): if `P` and `Q` are both quasi
`N`-tight, then `P × Q` is quasi `N`-tight (without requiring uniformity of `N`). -/
theorem isRelQuasiTight_prod {R : Type u} {P : Type v} {Q : Type v'} {N : Type w} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module R N]
    (hP : IsRelQuasiTight R P N) (hQ : IsRelQuasiTight R Q N) :
    IsRelQuasiTight R (P × Q) N := by
  have : Small.{max u (max v v')} R := ⟨ULift.{max v v'} R, ⟨Equiv.ulift.symm⟩⟩
  obtain ⟨EP, _, _, εP, hεP⟩ := exists_isInjectiveEnvelope_max R (ULift.{v'} P)
  obtain ⟨EQ, _, _, εQ, hεQ⟩ := exists_isInjectiveEnvelope_max R (ULift.{v} Q)
  let eP : P ≃ₗ[R] ULift.{v'} P := (ULift.moduleEquiv (R := R) (M := P)).symm
  let eQ : Q ≃ₗ[R] ULift.{v} Q := (ULift.moduleEquiv (R := R) (M := Q)).symm
  have hεP' : TauCeti.IsInjectiveEnvelope (εP ∘ₗ eP.toLinearMap) :=
    hεP.comp eP.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  have hεQ' : TauCeti.IsInjectiveEnvelope (εQ ∘ₗ eQ.toLinearMap) :=
    hεQ.comp eQ.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  have hεPQ : TauCeti.IsInjectiveEnvelope
      (LinearMap.prodMap (εP ∘ₗ eP.toLinearMap) (εQ ∘ₗ eQ.toLinearMap)) :=
    isInjectiveEnvelope_prodMap hεP' hεQ'
  rw [isRelQuasiTight_iff_of_isInjectiveEnvelope hεPQ]
  intro K ⟨f, hf⟩
  let φ₁ : N →ₗ[R] EP := LinearMap.fst R EP EQ ∘ₗ f ∘ₗ K.mkQ
  let φ₂ : N →ₗ[R] EQ := LinearMap.snd R EP EQ ∘ₗ f ∘ₗ K.mkQ
  let J₁ : Submodule R N := LinearMap.ker φ₁
  let J₂ : Submodule R N := LinearMap.ker φ₂
  let f₁ : (N ⧸ J₁) →ₗ[R] EP := Submodule.liftQ J₁ φ₁ le_rfl
  let f₂ : (N ⧸ J₂) →ₗ[R] EQ := Submodule.liftQ J₂ φ₂ le_rfl
  have hf₁_inj : Function.Injective f₁ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot J₁ φ₁ le_rfl le_rfl)
  have hf₂_inj : Function.Injective f₂ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot J₂ φ₂ le_rfl le_rfl)
  have hf₁_ess : TauCeti.IsEssential (LinearMap.range f₁) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro p hp
    have hp0 : (p, (0 : EQ)) ≠ 0 := fun h0 ↦ hp (congrArg Prod.fst h0)
    obtain ⟨r, ⟨q, hq⟩, hr0⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range) (p, 0) hp0
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q
    refine ⟨r, ⟨J₁.mkQ n, congrArg Prod.fst hq⟩, fun h0 ↦ hr0 (Prod.ext h0 (by simp))⟩
  have hf₂_ess : TauCeti.IsEssential (LinearMap.range f₂) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro q hq0
    have h0q : ((0 : EP), q) ≠ 0 := fun h0 ↦ hq0 (congrArg Prod.snd h0)
    obtain ⟨r, ⟨x, hx⟩, hr0⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range) (0, q) h0q
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K x
    refine ⟨r, ⟨J₂.mkQ n, congrArg Prod.snd hx⟩, fun h0 ↦ hr0 (Prod.ext (by simp) h0)⟩
  obtain ⟨g₁, hg₁⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hεP').mp hP J₁
    ⟨f₁, .mk hf₁_inj hf₁_ess⟩
  obtain ⟨g₂, hg₂⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hεQ').mp hQ J₂
    ⟨f₂, .mk hf₂_inj hf₂_ess⟩
  let ψ : N →ₗ[R] P × Q := LinearMap.prod (g₁ ∘ₗ J₁.mkQ) (g₂ ∘ₗ J₂.mkQ)
  have hKψ : K ≤ LinearMap.ker ψ := fun n hn ↦ by
    have hq0 : K.mkQ n = 0 := by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hn
    have hn1 : n ∈ J₁ := by change (f (K.mkQ n)).1 = 0; rw [hq0, map_zero]; rfl
    have hn2 : n ∈ J₂ := by change (f (K.mkQ n)).2 = 0; rw [hq0, map_zero]; rfl
    change (g₁ (J₁.mkQ n), g₂ (J₂.mkQ n)) = (0, 0)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero J₁).mpr hn1,
      (Submodule.Quotient.mk_eq_zero J₂).mpr hn2, map_zero, map_zero]
  refine ⟨Submodule.liftQ K ψ hKψ, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q
  have h1 : g₁ (J₁.mkQ n) = 0 := congrArg Prod.fst hq
  have h2 : g₂ (J₂.mkQ n) = 0 := congrArg Prod.snd hq
  have hn1 : (f (K.mkQ n)).1 = 0 := (Submodule.Quotient.mk_eq_zero J₁).mp (hg₁ (by simpa using h1))
  have hn2 : (f (K.mkQ n)).2 = 0 := (Submodule.Quotient.mk_eq_zero J₂).mp (hg₂ (by simpa using h2))
  exact hf.injective (by rw [map_zero]; exact Prod.ext hn1 hn2)

/-- **Theorem 4.9(2)** (`paper.tex` line 293): binary direct sums of quasi tight modules are quasi
tight. -/
theorem thm_4_9_2_prod {R : Type u} {P : Type v} {Q : Type v'} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (hP : IsQuasiTight R P) (hQ : IsQuasiTight R Q) : IsQuasiTight R (P × Q) := by
  rw [isQuasiTight_def] at hP hQ ⊢
  exact fun N _ _ _ ↦ isRelQuasiTight_prod (hP N) (hQ N)

/-- **Theorem 4.9(2) (finite direct sums)** (`paper.tex` line 293): any finite direct sum
`∀ i : Fin n, M i` of quasi tight modules is quasi tight. -/
theorem thm_4_9_2_pi_fin {R : Type u} [Ring R] :
    ∀ (n : ℕ) (M : Fin n → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      (∀ i, IsQuasiTight R (M i)) → IsQuasiTight R (∀ i : Fin n, M i)
  | 0, M, _, _, _ => by
    rw [isQuasiTight_def]
    intro N _ _ _
    rw [isRelQuasiTight_def]
    intro E _ _ ε hε K ⟨f, hf⟩
    have : Subsingleton (∀ i : Fin 0, M i) := inferInstance
    have hE : Subsingleton E := by
      have hbot : LinearMap.range ε = ⊥ := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
          fun hy ↦ ⟨0, by simp [hy]⟩⟩
      exact TauCeti.isEssential_bot_iff.mp (hbot ▸ hε.isEssential_range)
    have : Subsingleton (N ⧸ K) := Function.Injective.subsingleton hf.injective
    exact ⟨0, fun a b _ ↦ Subsingleton.elim a b⟩
  | n + 1, M, _, _, hM => by
    let e : (M 0 × (∀ i : Fin n, M i.succ)) ≃ₗ[R] (∀ i : Fin (n + 1), M i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have ih := thm_4_9_2_pi_fin n (fun i ↦ M i.succ) (fun i ↦ hM i.succ)
    exact isQuasiTight_of_linearEquiv e (thm_4_9_2_prod (hM 0) ih)

/-! ### Lemma 4.18 (Minimally Tight Quotient-Factorization Characterization) -/

/-- **Lemma 4.18 (literal version)** (`paper.tex` lines 378–385). -/
theorem lem_4_18_literal_tfae {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    List.TFAE [
      IsRelMinimallyTight R M N,
      ∀ K : Submodule R N, IsRelMinimallyTight R M (N ⧸ K),
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ (K : Submodule R N) (h : (N ⧸ K) →ₗ[R] E), Function.Injective h →
            ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
              Function.Injective σ ∧ IsEssentialEmbedding g ∧ σ ∘ₗ g = h
    ] := by
  tfae_have 1 → 2 := fun h _ ↦
    isRelMinimallyTight_iff_subsingleton.mpr (isRelMinimallyTight_iff_subsingleton.mp h)
  tfae_have 2 → 1 := fun h ↦
    isRelMinimallyTight_of_linearEquiv_right (Submodule.quotEquivOfEqBot ⊥ rfl) (h ⊥)
  tfae_have 1 → 3 := by
    intro h E _ _ ε hε K f hf; rw [isRelMinimallyTight_def] at h
    obtain ⟨g, hg⟩ := h hε K ⟨f, hf⟩
    have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
    obtain ⟨σ, hσ⟩ :=
      (Module.Baer.of_injective hε.moduleInjective).extension_property g hg.injective f
    exact ⟨σ, g, hg.isEssential_range.injective_of_injective_comp (by rw [hσ]; exact hf), hg, hσ⟩
  tfae_have 3 → 1 := by
    intro h; rw [isRelMinimallyTight_def]; intro E _ _ ε hε K ⟨f, hf⟩
    obtain ⟨_, g, _, hg, _⟩ := h hε K f hf; exact ⟨g, hg⟩
  tfae_finish

/-- **Lemma 4.18 (nonzero-quotient version)** (`paper.tex` lines 378–385). -/
theorem lem_4_18_nonzero_tfae {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    List.TFAE [
      IsRelNonzeroMinimallyTight R M N,
      ∀ K : Submodule R N, IsRelNonzeroMinimallyTight R M (N ⧸ K),
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ (K : Submodule R N), K ≠ ⊤ → ∀ (h : (N ⧸ K) →ₗ[R] E), Function.Injective h →
            ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
              Function.Injective σ ∧ IsEssentialEmbedding g ∧ σ ∘ₗ g = h
    ] := by
  tfae_have 1 → 2 := by
    intro h K; rw [isRelNonzeroMinimallyTight_def] at h ⊢; intro E _ _ ε hε L hL ⟨f, hf⟩
    have hL' : L.comap K.mkQ ≠ ⊤ := fun htop ↦ hL (by
      rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K) L, htop,
        Submodule.map_top, Submodule.range_mkQ])
    obtain ⟨q⟩ := quot_quot_equiv K L
    obtain ⟨g, hg⟩ := h hε (L.comap K.mkQ) hL' ⟨f ∘ₗ q.symm.toLinearMap, hf.comp q.symm.injective⟩
    exact ⟨g ∘ₗ q.toLinearMap, hg.comp (isEssentialEmbedding_of_linearEquiv q)⟩
  tfae_have 2 → 1 := fun h ↦
    isRelNonzeroMinimallyTight_of_linearEquiv_right (Submodule.quotEquivOfEqBot ⊥ rfl) (h ⊥)
  tfae_have 1 → 3 := by
    intro h E _ _ ε hε K hK f hf; rw [isRelNonzeroMinimallyTight_def] at h
    obtain ⟨g, hg⟩ := h hε K hK ⟨f, hf⟩
    have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
    obtain ⟨σ, hσ⟩ :=
      (Module.Baer.of_injective hε.moduleInjective).extension_property g hg.injective f
    exact ⟨σ, g, hg.isEssential_range.injective_of_injective_comp (by rw [hσ]; exact hf), hg, hσ⟩
  tfae_have 3 → 1 := by
    intro h; rw [isRelNonzeroMinimallyTight_def]; intro E _ _ ε hε K hK ⟨f, hf⟩
    obtain ⟨_, g, _, hg, _⟩ := h hε K hK f hf; exact ⟨g, hg⟩
  tfae_finish

end Papers.arxiv_2411_12410

end

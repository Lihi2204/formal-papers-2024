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

public import Papers.arxiv_2411_12410.Preliminaries

import PaperLib.Algebra.Module.BaerInjective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Equivalence of Tightness Notions Under Finite Goldie Dimension and Uniformity

Establishes the master four-way equivalence (`IsTight`, `IsWeaklyInjective`, `IsEssentiallyTight`,
`IsQuasiTight`) under finite Goldie dimension, the master five-way equivalence (including
`IsNonzeroMinimallyTight`) for uniform modules, all Section 3 equivalences (unconditional where
valid and sharply repaired with finite Goldie dimension otherwise), and Section 4 sharp repairs
for Remark 4.6, Lemma 4.7, Corollary 4.19, and Theorem 4.25 from Nasief Khlaif and Mohammad Saleh,
*Further Notes on Tightness* (`arXiv:2411.12410`), in both left-module (`[Module R M]`) and
right-module (`[Module Rᵐᵒᵖ M]`) forms.

## Main declarations

* Master finite-Goldie-dimension 4-way TFAE:
  `isWeaklyInjective_of_isQuasiTight_of_hasFiniteGoldieDim`, `tight_tfae_of_hasFiniteGoldieDim`,
  `tight_tfae_of_hasFiniteIndecomposableEnvelope` (and `*_right` counterparts).
* Master uniform 5-way TFAE: `hasFiniteGoldieDim_of_isUniform`,
  `isNonzeroMinimallyTight_of_isWeaklyInjective_of_isUniform`, `tight_tfae_of_isUniform` (and
  `*_right` counterparts).
* Section 3 results: `prop_3_1_repaired`, `cor_3_2_repaired`,
  `cor_3_2_of_isNoetherianRing_of_finite`, `cor_3_3_repaired`, `cor_3_4_repaired`,
  `cor_3_4_of_isNoetherianRing_of_finite`, `cor_3_6_tfae`, `thm_3_7_repaired`,
  `thm_3_7_of_isLeftQfd_of_finite`, `thm_3_8_repaired`, `thm_3_8_of_isLeftQfd_of_finite`,
  `cor_3_9_left`, `cor_3_10_left_tfae`, `thm_3_11_1`, `thm_3_11_2_repaired`, `thm_3_11_3_repaired`,
  `thm_3_11_4`, `thm_3_11_repaired` (and `*_right` counterparts).
* Section 4 sharp repairs: `rem_4_6_repaired`, `rem_4_6_of_isLeftQfd`, `IsRelQuasiTight.quotient`,
  `lem_4_7_1_iff_2`, `lem_4_7_3_imp_1`, `lem_4_7_tfae_of_isUniform`, `cor_4_19_repaired`,
  `cor_4_19_iff_repaired`, `thm_4_25_1_to_4_repaired`, `thm_4_25_of_isLeftQfd_of_finite`,
  `thm_4_25_tfae_of_isUniform` (and `*_right` counterparts).

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Section 3 (lines 125–222): Proposition 3.1, Corollaries 3.2–3.4, Corollary 3.6,
    Theorems 3.7–3.8, Corollaries 3.9–3.10, Theorem 3.11.
  * Section 4.1: Remark 4.6 (lines 257–259), Lemma 4.7 (lines 263–274).
  * Section 4.2: Corollary 4.19 (lines 387–389), Theorem 4.25 (lines 451–460).

## Formalization Notes

* Infinite-Goldie-dimension discrepancies in Section 3 (Proposition 3.1, Corollaries 3.2–3.4,
  Theorems 3.7–3.8, Theorem 3.11(2,3)) and Section 4 (Theorem 4.25(1)–(4)) are sharply repaired by
  adding `Module.HasFiniteGoldieDim` (or `[Module.Finite R M]` over Noetherian / q.f.d. rings, or
  `HasFiniteIndecomposableEnvelope`); Remark 4.6 additionally requires finite Goldie dimension;
  Lemma 4.7 `(1) ↔ (2)` and `(3) → (1)` hold unconditionally while `(1) → (3)` is sharply
  repaired under `Module.IsUniform`; Corollary 4.19 and the 5-way equivalence of Theorem 4.25
  are sharply repaired for uniform modules and `IsNonzeroMinimallyTight`.
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w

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

private lemma exists_fg_essential_submodule_of_hasFiniteGoldieDim {R : Type u} {E : Type w}
    [Ring R] [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hE : Module.HasFiniteGoldieDim R E) :
    ∃ S : Submodule R E, S.FG ∧ TauCeti.IsEssential S := by
  classical
  have hE_fin := isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mpr hE
  rw [isFiniteDirectSumOfIndecomposables_def] at hE_fin
  obtain ⟨n, F, hF_ind, hF_top, hF_indec⟩ := hE_fin
  have hne : ∀ k : Fin n, ∃ x : F k, x ≠ 0 := fun k ↦
    let : Nontrivial (F k) := (hF_indec k).nontrivial; exists_ne 0
  choose x₀ hx₀ using hne
  let L : Fin n → Submodule R E := fun k ↦ Submodule.span R {((x₀ k : F k) : E)}
  have hLF : ∀ k, L k ≤ F k := fun k ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr (x₀ k).2
  have hL_ess : ∀ k, TauCeti.IsEssential ((L k).comap (F k).subtype) := fun k ↦ by
    have hFk_compl : IsCompl (F k) (⨆ t ≠ k, F t) := ⟨hF_ind k, by
      rw [codisjoint_iff]
      refine top_unique (hF_top ▸ iSup_le fun t ↦ ?_)
      by_cases htk : t = k
      · subst htk; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le t htk le_rfl)⟩
    have : Module.Injective R (F k) := Module.Injective.of_isCompl hFk_compl
    have hUnif : Module.IsUniform R (F k) :=
      isUniform_of_injective_of_isIndecomposableModule (hF_indec k)
    refine hUnif.isEssential_of_ne_bot fun hbot ↦ hx₀ k ?_
    have hmem : x₀ k ∈ (L k).comap (F k).subtype :=
      Submodule.mem_span_singleton_self ((x₀ k : F k) : E)
    rwa [hbot, Submodule.mem_bot] at hmem
  let T : Finset E := Finset.univ.image fun k : Fin n ↦ ((x₀ k : F k) : E)
  refine ⟨Submodule.span R (T : Set E), Submodule.fg_span T.finite_toSet, ?_⟩
  refine (isEssential_fin_iSup n F L hF_ind hF_top hLF hL_ess).mono (iSup_le fun k ↦ ?_)
  rw [Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))

private lemma exists_submodule_le_and_equiv_of_fg_essential {R : Type u} {M : Type v}
    {E : Type (max u v)} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) (hE_dim : Module.HasFiniteGoldieDim R E)
    (hQT : IsQuasiTight R M) {S₀ : Submodule R E} (Y : Submodule R E) (hS₀Y : S₀ ≤ Y)
    (hY_fg : Y.FG) (hY_ess : TauCeti.IsEssential Y) :
    ∃ X : Submodule R E, S₀ ≤ X ∧ Nonempty (X ≃ₗ[R] M) := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  have : Module.Injective R E := hε.moduleInjective
  have : Module.Finite R Y := Module.Finite.iff_fg.mpr hY_fg
  let q : (Y ⧸ (⊥ : Submodule R Y)) ≃ₗ[R] Y := Submodule.quotEquivOfEqBot ⊥ rfl
  let f : (Y ⧸ (⊥ : Submodule R Y)) →ₗ[R] E := Y.subtype ∘ₗ q.toLinearMap
  have hf_range : LinearMap.range f = Y := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨g₀, hg₀⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hε).mp hQT.rel ⊥
    ⟨f, .mk (Y.injective_subtype.comp q.injective) (hf_range.symm ▸ hY_ess)⟩
  have hTop_dim : Module.HasFiniteGoldieDim R (⊤ : Submodule R E) :=
    (Submodule.topEquiv (R := R) (M := E)).hasFiniteGoldieDim_iff.mp hE_dim
  have : Module.Injective R (⊤ : Submodule R E) := Module.Injective.of_isCompl isCompl_top_bot
  have hTop_fin : IsFiniteDirectSumOfIndecomposables R (⊤ : Submodule R E) :=
    isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mpr hTop_dim
  obtain ⟨X, hYX, hXM⟩ := exists_submodule_le_and_equiv_of_injective_of_isCompl_finiteIndec
    hε isCompl_top_bot hTop_fin (le_top : Y ≤ ⊤) (hY_ess.comap (⊤ : Submodule R E).subtype)
    ⟨g₀ ∘ₗ q.symm.toLinearMap, hg₀.comp q.symm.injective⟩
  exact ⟨X, hS₀Y.trans hYX, hXM⟩

private lemma isTight_of_isQuasiTight_of_hasFiniteGoldieDim {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : Module.HasFiniteGoldieDim R M) (hQT : IsQuasiTight R M) :
    IsTight R M := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  rw [isTight_def]; intro N _ _ _; rw [isRelTight_def]; intro E _ _ ε hε K ⟨f, hf⟩
  have : Module.Injective R E := hε.moduleInjective
  have hE_dim : Module.HasFiniteGoldieDim R E :=
    (hasFiniteGoldieDim_iff_of_isEssentialEmbedding
      (.mk hε.injective hε.isEssential_range)).mp hM
  obtain ⟨S, hS_fg, hS_ess⟩ := exists_fg_essential_submodule_of_hasFiniteGoldieDim hE_dim
  have : Module.Finite R (N ⧸ K) := Module.Finite.quotient R K
  have hfg_range : (LinearMap.range f).FG := by
    rw [← Submodule.map_top f]; exact (Module.Finite.fg_top (R := R) (M := N ⧸ K)).map f
  let Y : Submodule R E := LinearMap.range f ⊔ S
  have : Module.Finite R Y := Module.Finite.iff_fg.mpr (Submodule.FG.sup hfg_range hS_fg)
  let q : (Y ⧸ (⊥ : Submodule R Y)) ≃ₗ[R] Y := Submodule.quotEquivOfEqBot ⊥ rfl
  let φ : (Y ⧸ (⊥ : Submodule R Y)) →ₗ[R] E := Y.subtype ∘ₗ q.toLinearMap
  have hφ_range : LinearMap.range φ = Y := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨g₀, hg₀⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hε).mp hQT.rel ⊥
    ⟨φ, .mk (Y.injective_subtype.comp q.injective) (hφ_range.symm ▸ (hS_ess.mono le_sup_right))⟩
  let ι : (N ⧸ K) →ₗ[R] Y := f.codRestrict Y fun x ↦ (le_sup_left : LinearMap.range f ≤ Y) ⟨x, rfl⟩
  exact ⟨g₀ ∘ₗ q.symm.toLinearMap ∘ₗ ι,
    hg₀.comp (q.symm.injective.comp fun _ _ hab ↦ hf (congrArg Subtype.val hab))⟩

/-! ### 1. Master Finite-Goldie-Dimension 4-Way TFAE -/

/-- If `M` has finite Goldie dimension and is quasi tight, then `M` is weakly injective (left
module version). -/
theorem isWeaklyInjective_of_isQuasiTight_of_hasFiniteGoldieDim {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : Module.HasFiniteGoldieDim R M) (hQT : IsQuasiTight R M) :
    IsWeaklyInjective R M := by
  refine isWeaklyInjective_of_forall_fg_range fun {E _ _ ε} hε {S₀} hfg ↦ ?_
  have : Module.Injective R E := hε.moduleInjective
  have hE_dim : Module.HasFiniteGoldieDim R E :=
    (hasFiniteGoldieDim_iff_of_isEssentialEmbedding
      (.mk hε.injective hε.isEssential_range)).mp hM
  obtain ⟨S, hS_fg, hS_ess⟩ := exists_fg_essential_submodule_of_hasFiniteGoldieDim hE_dim
  exact exists_submodule_le_and_equiv_of_fg_essential hε hE_dim hQT (S₀ ⊔ S) le_sup_left
    (Submodule.FG.sup hfg hS_fg) (hS_ess.mono le_sup_right)

/-- If a right `R`-module `M` has finite Goldie dimension and is quasi tight, then `M` is weakly
injective. -/
theorem isWeaklyInjective_of_isQuasiTight_of_hasFiniteGoldieDim_right {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M)
    (hQT : IsQuasiTight Rᵐᵒᵖ M) : IsWeaklyInjective Rᵐᵒᵖ M :=
  isWeaklyInjective_of_isQuasiTight_of_hasFiniteGoldieDim hM hQT

/-- **Master finite-Goldie-dimension 4-way TFAE (left-module version)**: for any module `M` of
finite Goldie dimension over any ring `R`, tightness, weak injectivity, essential tightness, and
quasi tightness are equivalent. -/
theorem tight_tfae_of_hasFiniteGoldieDim {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] (hM : Module.HasFiniteGoldieDim R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M, IsQuasiTight R M] := by
  tfae_have 2 → 1 := IsWeaklyInjective.isTight
  tfae_have 1 → 4 := IsTight.isQuasiTight
  tfae_have 2 → 3 := IsWeaklyInjective.isEssentiallyTight
  tfae_have 3 → 4 := IsEssentiallyTight.isQuasiTight
  tfae_have 4 → 2 := isWeaklyInjective_of_isQuasiTight_of_hasFiniteGoldieDim hM
  tfae_finish

/-- **Master finite-Goldie-dimension 4-way TFAE (right-module version)**. -/
theorem tight_tfae_of_hasFiniteGoldieDim_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    List.TFAE
      [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M, IsQuasiTight Rᵐᵒᵖ M] :=
  tight_tfae_of_hasFiniteGoldieDim hM

/-- **Master finite-indecomposable-envelope 4-way TFAE (left-module version)**. -/
theorem tight_tfae_of_hasFiniteIndecomposableEnvelope {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : HasFiniteIndecomposableEnvelope R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M, IsQuasiTight R M] :=
  tight_tfae_of_hasFiniteGoldieDim (hasFiniteIndecomposableEnvelope_iff_hasFiniteGoldieDim.mp hM)

/-- **Master finite-indecomposable-envelope 4-way TFAE (right-module version)**. -/
theorem tight_tfae_of_hasFiniteIndecomposableEnvelope_right {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : HasFiniteIndecomposableEnvelope Rᵐᵒᵖ M) :
    List.TFAE
      [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M, IsQuasiTight Rᵐᵒᵖ M] :=
  tight_tfae_of_hasFiniteIndecomposableEnvelope hM

/-! ### 2. Master Uniform 5-Way TFAE -/

/-- Every uniform module has finite Goldie dimension (uniform dimension `1`). -/
theorem hasFiniteGoldieDim_of_isUniform {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] (hM : Module.IsUniform R M) : Module.HasFiniteGoldieDim R M :=
  Module.hasFiniteGoldieDim_of_uniformDim_lt_top
    (by rw [(Module.uniformDim_eq_one_iff R M).mpr hM]; exact ENat.one_lt_top)

/-- Every uniform weakly injective left `R`-module is nonzero-minimally tight. -/
theorem isNonzeroMinimallyTight_of_isWeaklyInjective_of_isUniform {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (hM : Module.IsUniform R M)
    (hW : IsWeaklyInjective R M) : IsNonzeroMinimallyTight R M := by
  rw [isNonzeroMinimallyTight_def]; intro N _ _ _
  rw [isRelNonzeroMinimallyTight_def]; intro E _ _ ε hε K hK ⟨f, hf⟩
  obtain ⟨g, hg⟩ := (isRelTight_iff_of_isInjectiveEnvelope hε).mp hW.isTight.rel K ⟨f, hf⟩
  refine ⟨g, .mk hg (hM.isEssential_of_ne_bot fun hbot ↦ hK ?_)⟩
  rw [eq_top_iff]; intro n _
  have hn : g (K.mkQ n) ∈ LinearMap.range g := ⟨K.mkQ n, rfl⟩
  rw [hbot, Submodule.mem_bot] at hn
  exact (Submodule.Quotient.mk_eq_zero K).mp (hg (by simpa using hn))

/-- Every uniform weakly injective right `R`-module is nonzero-minimally tight. -/
theorem isNonzeroMinimallyTight_of_isWeaklyInjective_of_isUniform_right {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : Module.IsUniform Rᵐᵒᵖ M)
    (hW : IsWeaklyInjective Rᵐᵒᵖ M) : IsNonzeroMinimallyTight Rᵐᵒᵖ M :=
  isNonzeroMinimallyTight_of_isWeaklyInjective_of_isUniform hM hW

/-- **Master uniform 5-way TFAE (left-module version)**: for any uniform module `M` over any ring
`R`, tightness, weak injectivity, essential tightness, quasi tightness, and nonzero-minimally
tightness are equivalent. -/
theorem tight_tfae_of_isUniform {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M, IsQuasiTight R M,
      IsNonzeroMinimallyTight R M] := by
  have h4 := tight_tfae_of_hasFiniteGoldieDim (hasFiniteGoldieDim_of_isUniform hM)
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 3 ↔ 4 := h4.out 3 4
  tfae_have 2 → 5 := isNonzeroMinimallyTight_of_isWeaklyInjective_of_isUniform hM
  tfae_have 5 → 1 := IsNonzeroMinimallyTight.isTight
  tfae_finish

/-- **Master uniform 5-way TFAE (right-module version)**. -/
theorem tight_tfae_of_isUniform_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : Module.IsUniform Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M,
      IsQuasiTight Rᵐᵒᵖ M, IsNonzeroMinimallyTight Rᵐᵒᵖ M] :=
  tight_tfae_of_isUniform hM

/-! ### 3. Section 3 Propositions, Corollaries, and Theorems -/

/-- **Proposition 3.1 (repaired, left-module version)** (`paper.tex` lines 131–133): under
`HasFiniteIndecomposableEnvelope R M`, essential tightness is equivalent to weak injectivity. -/
theorem prop_3_1_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : HasFiniteIndecomposableEnvelope R M) : IsEssentiallyTight R M ↔ IsWeaklyInjective R M :=
  (tight_tfae_of_hasFiniteIndecomposableEnvelope hM).out 3 2

/-- **Proposition 3.1 (repaired, right-module version)** (`paper.tex` lines 131–133). -/
theorem prop_3_1_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : HasFiniteIndecomposableEnvelope Rᵐᵒᵖ M) :
    IsEssentiallyTight Rᵐᵒᵖ M ↔ IsWeaklyInjective Rᵐᵒᵖ M :=
  prop_3_1_repaired hM

/-- **Corollary 3.2 (repaired, left-module version)** (`paper.tex` lines 135–140): over a left
Noetherian ring `R`, a module `M` of finite Goldie dimension is weakly injective iff it is
essentially tight. -/
theorem cor_3_2_repaired {R : Type u} {M : Type v} [Ring R] [IsNoetherianRing R] [AddCommGroup M]
    [Module R M] (hM : Module.HasFiniteGoldieDim R M) :
    IsWeaklyInjective R M ↔ IsEssentiallyTight R M :=
  ⟨IsWeaklyInjective.isEssentiallyTight, fun hEss ↦
    thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd isLeftQfd_of_isNoetherianRing
      (isTight_of_isQuasiTight_of_hasFiniteGoldieDim hM hEss.isQuasiTight)⟩

/-- **Corollary 3.2 (repaired, right-module version)** (`paper.tex` lines 135–140). -/
theorem cor_3_2_repaired_right {R : Type u} {M : Type v} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    IsWeaklyInjective Rᵐᵒᵖ M ↔ IsEssentiallyTight Rᵐᵒᵖ M :=
  cor_3_2_repaired hM

/-- **Corollary 3.2 (f.g. left module over a Noetherian ring)** (`paper.tex` lines 135–140). -/
theorem cor_3_2_of_isNoetherianRing_of_finite {R : Type u} {M : Type v} [Ring R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsWeaklyInjective R M ↔ IsEssentiallyTight R M :=
  cor_3_2_repaired Module.hasFiniteGoldieDim_of_isNoetherian

/-- **Corollary 3.2 (f.g. right module over a Noetherian ring)** (`paper.tex` lines 135–140). -/
theorem cor_3_2_of_isNoetherianRing_of_finite_right {R : Type u} {M : Type v} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] :
    IsWeaklyInjective Rᵐᵒᵖ M ↔ IsEssentiallyTight Rᵐᵒᵖ M :=
  cor_3_2_of_isNoetherianRing_of_finite

/-- **Corollary 3.3 (repaired, left-module version)** (`paper.tex` lines 142–150): under
`HasFiniteIndecomposableEnvelope R M`, tightness, weak injectivity, and essential tightness agree.
-/
theorem cor_3_3_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : HasFiniteIndecomposableEnvelope R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] := by
  have h4 := tight_tfae_of_hasFiniteIndecomposableEnvelope hM
  tfae_have 1 ↔ 2 := h4.out 1 2; tfae_have 2 ↔ 3 := h4.out 2 3; tfae_finish

/-- **Corollary 3.3 (repaired, right-module version)** (`paper.tex` lines 142–150). -/
theorem cor_3_3_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : HasFiniteIndecomposableEnvelope Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] :=
  cor_3_3_repaired hM

/-- **Corollary 3.4 (repaired, left-module version)** (`paper.tex` lines 152–160): over a left
Noetherian ring `R`, for any module `M` of finite Goldie dimension, tightness, weak injectivity,
and essential tightness are equivalent. -/
theorem cor_3_4_repaired {R : Type u} {M : Type v} [Ring R] [IsNoetherianRing R] [AddCommGroup M]
    [Module R M] (hM : Module.HasFiniteGoldieDim R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] := by
  tfae_have 1 ↔ 2 := prop_2_2_isTight_iff_isWeaklyInjective
    rem_2_3_hasIndecomposableEnvelope_of_isNoetherianRing
  tfae_have 2 ↔ 3 := cor_3_2_repaired hM; tfae_finish

/-- **Corollary 3.4 (repaired, right-module version)** (`paper.tex` lines 152–160). -/
theorem cor_3_4_repaired_right {R : Type u} {M : Type v} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] :=
  cor_3_4_repaired hM

/-- **Corollary 3.4 (f.g. left module over a Noetherian ring)** (`paper.tex` lines 152–160). -/
theorem cor_3_4_of_isNoetherianRing_of_finite {R : Type u} {M : Type v} [Ring R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] :=
  cor_3_4_repaired Module.hasFiniteGoldieDim_of_isNoetherian

/-- **Corollary 3.4 (f.g. right module over a Noetherian ring)** (`paper.tex` lines 152–160). -/
theorem cor_3_4_of_isNoetherianRing_of_finite_right {R : Type u} {M : Type v} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] :=
  cor_3_4_of_isNoetherianRing_of_finite

/-- **Corollary 3.6 (unconditional, left-module version)** (`paper.tex` lines 170–178): for any
uniform left `R`-module `M`, tightness, weak injectivity, and essential tightness agree. -/
theorem cor_3_6_tfae {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] := by
  have h5 := tight_tfae_of_isUniform hM
  tfae_have 1 ↔ 2 := h5.out 1 2; tfae_have 2 ↔ 3 := h5.out 2 3; tfae_finish

/-- **Corollary 3.6 (unconditional, right-module version)** (`paper.tex` lines 170–178). -/
theorem cor_3_6_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hM : Module.IsUniform Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] :=
  cor_3_6_tfae hM

/-- **Theorem 3.7 (repaired, left-module version)** (`paper.tex` lines 183–185): over a left q.f.d.
ring `R`, every essentially tight module `M` of finite Goldie dimension is weakly injective. -/
theorem thm_3_7_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hR : IsLeftQfd R) (hM : Module.HasFiniteGoldieDim R M) (hEss : IsEssentiallyTight R M) :
    IsWeaklyInjective R M :=
  thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd hR
    (isTight_of_isQuasiTight_of_hasFiniteGoldieDim hM hEss.isQuasiTight)

/-- **Theorem 3.7 (repaired, right-module version)** (`paper.tex` lines 183–185). -/
theorem thm_3_7_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hR : IsRightQfd R) (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M)
    (hEss : IsEssentiallyTight Rᵐᵒᵖ M) : IsWeaklyInjective Rᵐᵒᵖ M :=
  thm_3_7_repaired ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR) hM hEss

/-- **Theorem 3.7 (f.g. left module over a left q.f.d. ring)** (`paper.tex` lines 183–185). -/
theorem thm_3_7_of_isLeftQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hR : IsLeftQfd R) (hEss : IsEssentiallyTight R M) :
    IsWeaklyInjective R M :=
  thm_3_7_repaired hR (hasFiniteGoldieDim_of_isLeftQfd_of_finite hR) hEss

/-- **Theorem 3.7 (f.g. right module over a right q.f.d. ring)** (`paper.tex` lines 183–185). -/
theorem thm_3_7_of_isRightQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (hR : IsRightQfd R)
    (hEss : IsEssentiallyTight Rᵐᵒᵖ M) : IsWeaklyInjective Rᵐᵒᵖ M :=
  thm_3_7_of_isLeftQfd_of_finite ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR) hEss

/-- **Theorem 3.8 (repaired, left-module version)** (`paper.tex` lines 187–195): over a left q.f.d.
ring `R`, for any module `M` of finite Goldie dimension, tightness, weak injectivity, and essential
tightness are equivalent. -/
theorem thm_3_8_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hR : IsLeftQfd R) (hM : Module.HasFiniteGoldieDim R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] := by
  tfae_have 1 → 2 := thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd hR
  tfae_have 2 → 1 := IsWeaklyInjective.isTight
  tfae_have 2 → 3 := IsWeaklyInjective.isEssentiallyTight
  tfae_have 3 → 2 := thm_3_7_repaired hR hM
  tfae_finish

/-- **Theorem 3.8 (repaired, right-module version)** (`paper.tex` lines 187–195). -/
theorem thm_3_8_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hR : IsRightQfd R) (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] :=
  thm_3_8_repaired ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR) hM

/-- **Theorem 3.8 (f.g. left module over a left q.f.d. ring)** (`paper.tex` lines 187–195). -/
theorem thm_3_8_of_isLeftQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hR : IsLeftQfd R) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] :=
  thm_3_8_repaired hR (hasFiniteGoldieDim_of_isLeftQfd_of_finite hR)

/-- **Theorem 3.8 (f.g. right module over a right q.f.d. ring)** (`paper.tex` lines 187–195). -/
theorem thm_3_8_of_isRightQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (hR : IsRightQfd R) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] :=
  thm_3_8_of_isLeftQfd_of_finite ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR)

/-- **Corollary 3.9 (unconditional, left-module version)** (`paper.tex` lines 197–199): over a
semiprime Goldie ring `R`, every nonsingular essentially tight left `R`-module is weakly injective.
Note that `prop_2_6_left` already yields weak injectivity without `IsEssentiallyTight R M`. -/
theorem cor_3_9_left {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M) :
    IsEssentiallyTight R M → IsWeaklyInjective R M :=
  fun _ ↦ prop_2_6_left hsp hG hM

/-- **Corollary 3.9 (unconditional, right-module version)** (`paper.tex` lines 197–199). Note that
`prop_2_6_right` already yields weak injectivity without `IsEssentiallyTight Rᵐᵒᵖ M`. -/
theorem cor_3_9_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M) :
    IsEssentiallyTight Rᵐᵒᵖ M → IsWeaklyInjective Rᵐᵒᵖ M :=
  fun _ ↦ prop_2_6_right hsp hG hM

/-- **Corollary 3.10 (unconditional, left-module version)** (`paper.tex` lines 201–209): for a
nonsingular left module `M` over a semiprime Goldie ring `R`, tightness, weak injectivity, and
essential tightness are equivalent (indeed all three hold unconditionally via `prop_2_6_left`). -/
theorem cor_3_10_left_tfae {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M] := by
  have hW : IsWeaklyInjective R M := prop_2_6_left hsp hG hM
  tfae_have 1 → 2 := fun _ ↦ hW; tfae_have 2 → 3 := IsWeaklyInjective.isEssentiallyTight
  tfae_have 3 → 1 := fun _ ↦ hW.isTight; tfae_finish

/-- **Corollary 3.10 (unconditional, right-module version)** (`paper.tex` lines 201–209). -/
theorem cor_3_10_right_tfae {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M] := by
  have hW : IsWeaklyInjective Rᵐᵒᵖ M := prop_2_6_right hsp hG hM
  tfae_have 1 → 2 := fun _ ↦ hW; tfae_have 2 → 3 := IsWeaklyInjective.isEssentiallyTight
  tfae_have 3 → 1 := fun _ ↦ hW.isTight; tfae_finish

/-- **Theorem 3.11(1) (unconditional, left-module version)** (`paper.tex` line 216): for a uniform
left `R`-module `M`, essential tightness is equivalent to tightness. -/
theorem thm_3_11_1 {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) : IsEssentiallyTight R M ↔ IsTight R M :=
  (prop_3_5_isTight_iff_isEssentiallyTight_of_isUniform hM).symm

/-- **Theorem 3.11(1) (unconditional, right-module version)** (`paper.tex` line 216). -/
theorem thm_3_11_1_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hM : Module.IsUniform Rᵐᵒᵖ M) : IsEssentiallyTight Rᵐᵒᵖ M ↔ IsTight Rᵐᵒᵖ M :=
  thm_3_11_1 hM

/-- **Theorem 3.11(2) (repaired, left-module version)** (`paper.tex` line 217): under
`HasFiniteIndecomposableEnvelope R M`, essential tightness is equivalent to tightness. -/
theorem thm_3_11_2_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : HasFiniteIndecomposableEnvelope R M) : IsEssentiallyTight R M ↔ IsTight R M :=
  (cor_3_3_repaired hM).out 3 1

/-- **Theorem 3.11(2) (repaired, right-module version)** (`paper.tex` line 217). -/
theorem thm_3_11_2_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : HasFiniteIndecomposableEnvelope Rᵐᵒᵖ M) :
    IsEssentiallyTight Rᵐᵒᵖ M ↔ IsTight Rᵐᵒᵖ M :=
  thm_3_11_2_repaired hM

/-- **Theorem 3.11(3) (repaired, left-module version)** (`paper.tex` line 218): over a left q.f.d.
ring `R`, for any module `M` of finite Goldie dimension, essential tightness is equivalent to
tightness. -/
theorem thm_3_11_3_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hR : IsLeftQfd R) (hM : Module.HasFiniteGoldieDim R M) :
    IsEssentiallyTight R M ↔ IsTight R M :=
  (thm_3_8_repaired hR hM).out 3 1

/-- **Theorem 3.11(3) (repaired, right-module version)** (`paper.tex` line 218). -/
theorem thm_3_11_3_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hR : IsRightQfd R) (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    IsEssentiallyTight Rᵐᵒᵖ M ↔ IsTight Rᵐᵒᵖ M :=
  thm_3_11_3_repaired ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR) hM

/-- **Theorem 3.11(3) (f.g. left module over a left q.f.d. ring)** (`paper.tex` line 218). -/
theorem thm_3_11_3_of_isLeftQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hR : IsLeftQfd R) : IsEssentiallyTight R M ↔ IsTight R M :=
  thm_3_11_3_repaired hR (hasFiniteGoldieDim_of_isLeftQfd_of_finite hR)

/-- **Theorem 3.11(3) (f.g. right module over a right q.f.d. ring)** (`paper.tex` line 218). -/
theorem thm_3_11_3_of_isRightQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (hR : IsRightQfd R) :
    IsEssentiallyTight Rᵐᵒᵖ M ↔ IsTight Rᵐᵒᵖ M :=
  thm_3_11_3_of_isLeftQfd_of_finite ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR)

/-- **Theorem 3.11(4) (unconditional, left-module version)** (`paper.tex` line 219): for a
nonsingular left module `M` over a semiprime Goldie ring `R`, essential tightness is equivalent to
tightness. -/
theorem thm_3_11_4 {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M) :
    IsEssentiallyTight R M ↔ IsTight R M :=
  (cor_3_10_left_tfae hsp hG hM).out 3 1

/-- **Theorem 3.11(4) (unconditional, right-module version)** (`paper.tex` line 219). -/
theorem thm_3_11_4_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M) :
    IsEssentiallyTight Rᵐᵒᵖ M ↔ IsTight Rᵐᵒᵖ M :=
  (cor_3_10_right_tfae hsp hG hM).out 3 1

/-- **Theorem 3.11 (combined repaired statement, left-module version)** (`paper.tex` lines
212–221): essential tightness is equivalent to tightness whenever `M` is uniform, has a finite
indecomposable injective envelope, has finite Goldie dimension over a left q.f.d. ring, or is
nonsingular over a semiprime Goldie ring. -/
theorem thm_3_11_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (h : Module.IsUniform R M ∨ HasFiniteIndecomposableEnvelope R M ∨
      (IsLeftQfd R ∧ Module.HasFiniteGoldieDim R M) ∨
      (IsSemiprimeRing R ∧ IsGoldieRing R ∧ Module.IsNonsingular R M)) :
    IsEssentiallyTight R M ↔ IsTight R M := by
  rcases h with h1 | h2 | ⟨hR, hM⟩ | ⟨hsp, hG, hM⟩
  · exact thm_3_11_1 h1
  · exact thm_3_11_2_repaired h2
  · exact thm_3_11_3_repaired hR hM
  · exact thm_3_11_4 hsp hG hM

/-- **Theorem 3.11 (combined repaired statement, right-module version)** (`paper.tex` lines
212–221). -/
theorem thm_3_11_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M]
    (h : Module.IsUniform Rᵐᵒᵖ M ∨ HasFiniteIndecomposableEnvelope Rᵐᵒᵖ M ∨
      (IsRightQfd R ∧ Module.HasFiniteGoldieDim Rᵐᵒᵖ M) ∨
      (IsSemiprimeRing R ∧ IsGoldieRing R ∧ Module.IsNonsingular Rᵐᵒᵖ M)) :
    IsEssentiallyTight Rᵐᵒᵖ M ↔ IsTight Rᵐᵒᵖ M := by
  rcases h with h1 | h2 | ⟨hR, hM⟩ | ⟨hsp, hG, hM⟩
  · exact thm_3_11_1_right h1
  · exact thm_3_11_2_repaired_right h2
  · exact thm_3_11_3_repaired_right hR hM
  · exact thm_3_11_4_right hsp hG hM

/-! ### 4. Section 4 Sharp Repairs (Remark 4.6, Lemma 4.7, Corollary 4.19, Theorem 4.25) -/

/-- **Remark 4.6 (repaired, left-module version)** (`paper.tex` lines 257–259): for a finitely
generated left `R`-module `M` of finite Goldie dimension, weak injectivity is equivalent to quasi
tightness. -/
theorem rem_4_6_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Module.HasFiniteGoldieDim R M) :
    IsWeaklyInjective R M ↔ IsQuasiTight R M := by
  refine ⟨IsWeaklyInjective.isQuasiTight, fun hQT ↦ ?_⟩
  refine isWeaklyInjective_of_forall_fg_range fun {E _ _ ε} hε {S₀} hfg ↦ ?_
  have : Module.Injective R E := hε.moduleInjective
  have hE_dim : Module.HasFiniteGoldieDim R E :=
    (hasFiniteGoldieDim_iff_of_isEssentialEmbedding
      (.mk hε.injective hε.isEssential_range)).mp hM
  have hε_fg : (LinearMap.range ε).FG := by
    rw [← Submodule.map_top ε]; exact (Module.Finite.fg_top (R := R) (M := M)).map ε
  exact exists_submodule_le_and_equiv_of_fg_essential hε hE_dim hQT
    (S₀ ⊔ LinearMap.range ε) le_sup_left (Submodule.FG.sup hfg hε_fg)
    (hε.isEssential_range.mono le_sup_right)

/-- **Remark 4.6 (repaired, right-module version)** (`paper.tex` lines 257–259). -/
theorem rem_4_6_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    IsWeaklyInjective Rᵐᵒᵖ M ↔ IsQuasiTight Rᵐᵒᵖ M :=
  rem_4_6_repaired hM

/-- **Remark 4.6 (f.g. left module over a left q.f.d. ring)** (`paper.tex` lines 257–259). -/
theorem rem_4_6_of_isLeftQfd {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hR : IsLeftQfd R) : IsWeaklyInjective R M ↔ IsQuasiTight R M :=
  rem_4_6_repaired (hasFiniteGoldieDim_of_isLeftQfd_of_finite hR)

/-- **Remark 4.6 (f.g. right module over a right q.f.d. ring)** (`paper.tex` lines 257–259). -/
theorem rem_4_6_of_isRightQfd {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Module.Finite Rᵐᵒᵖ M] (hR : IsRightQfd R) :
    IsWeaklyInjective Rᵐᵒᵖ M ↔ IsQuasiTight Rᵐᵒᵖ M :=
  rem_4_6_of_isLeftQfd ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR)

/-- If `M` is quasi `N`-tight, then `M` is quasi `(N ⧸ K)`-tight for every submodule `K ≤ N`. -/
theorem IsRelQuasiTight.quotient {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (h : IsRelQuasiTight R M N) (K : Submodule R N) :
    IsRelQuasiTight R M (N ⧸ K) := by
  rw [isRelQuasiTight_def] at h ⊢; intro E _ _ ε hε L ⟨f, hf⟩
  obtain ⟨q⟩ := quot_quot_equiv K L
  obtain ⟨g, hg⟩ := h hε (L.comap K.mkQ)
    ⟨f ∘ₗ q.symm.toLinearMap, hf.comp (isEssentialEmbedding_of_linearEquiv q.symm)⟩
  exact ⟨g ∘ₗ q.toLinearMap, hg.comp q.injective⟩

/-- **Lemma 4.7 `(1) ↔ (2)` (unconditional, left-module version)** (`paper.tex` lines 263–274):
`M` is quasi `N`-tight if and only if `M` is quasi `(N ⧸ K)`-tight for every `K ≤ N`. -/
theorem lem_4_7_1_iff_2 {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] :
    IsRelQuasiTight R M N ↔ ∀ K : Submodule R N, IsRelQuasiTight R M (N ⧸ K) :=
  ⟨fun h K ↦ h.quotient K,
    fun h ↦ isRelQuasiTight_of_linearEquiv_right (Submodule.quotEquivOfEqBot ⊥ rfl) (h ⊥)⟩

/-- **Lemma 4.7 `(1) ↔ (2)` (unconditional, right-module version)** (`paper.tex` lines 263–274). -/
theorem lem_4_7_1_iff_2_right {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N] :
    IsRelQuasiTight Rᵐᵒᵖ M N ↔ ∀ K : Submodule Rᵐᵒᵖ N, IsRelQuasiTight Rᵐᵒᵖ M (N ⧸ K) :=
  lem_4_7_1_iff_2

/-- **Lemma 4.7 `(3) → (1)` (unconditional, left-module version)** (`paper.tex` lines 263–274). -/
theorem lem_4_7_3_imp_1 {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N]
    (h₃ : ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
      TauCeti.IsInjectiveEnvelope ε →
        ∀ (K : Submodule R N) (h : (N ⧸ K) →ₗ[R] E), IsEssentialEmbedding h →
          ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
            IsEssentialEmbedding σ ∧ Function.Injective g ∧ σ ∘ₗ g = h) :
    IsRelQuasiTight R M N := by
  rw [isRelQuasiTight_def]; intro E _ _ ε hε K ⟨f, hf⟩
  obtain ⟨_, g, _, hg, _⟩ := h₃ hε K f hf; exact ⟨g, hg⟩

/-- **Lemma 4.7 `(3) → (1)` (unconditional, right-module version)** (`paper.tex` lines 263–274). -/
theorem lem_4_7_3_imp_1_right {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (h₃ : ∀ {E : Type (max u v)} [AddCommGroup E] [Module Rᵐᵒᵖ E] {ε : M →ₗ[Rᵐᵒᵖ] E},
      TauCeti.IsInjectiveEnvelope ε →
        ∀ (K : Submodule Rᵐᵒᵖ N) (h : (N ⧸ K) →ₗ[Rᵐᵒᵖ] E), IsEssentialEmbedding h →
          ∃ (σ : M →ₗ[Rᵐᵒᵖ] E) (g : (N ⧸ K) →ₗ[Rᵐᵒᵖ] M),
            IsEssentialEmbedding σ ∧ Function.Injective g ∧ σ ∘ₗ g = h) :
    IsRelQuasiTight Rᵐᵒᵖ M N :=
  lem_4_7_3_imp_1 h₃

/-- **Lemma 4.7 (sharp repair under uniformity, left-module version)** (`paper.tex` lines 263–274):
for a uniform module `M` and any module `N`, items (1), (2), and (3) of Lemma 4.7 are equivalent.
(In general, `(1) → (3)` fails for non-uniform `M`, as shown in `Counterexamples.lean`.) -/
theorem lem_4_7_tfae_of_isUniform {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (hM : Module.IsUniform R M) :
    List.TFAE [
      IsRelQuasiTight R M N,
      ∀ K : Submodule R N, IsRelQuasiTight R M (N ⧸ K),
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module R E] {ε : M →ₗ[R] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ (K : Submodule R N) (h : (N ⧸ K) →ₗ[R] E), IsEssentialEmbedding h →
            ∃ (σ : M →ₗ[R] E) (g : (N ⧸ K) →ₗ[R] M),
              IsEssentialEmbedding σ ∧ Function.Injective g ∧ σ ∘ₗ g = h
    ] := by
  tfae_have 1 ↔ 2 := lem_4_7_1_iff_2
  tfae_have 3 → 1 := lem_4_7_3_imp_1
  tfae_have 1 → 3 := by
    intro hQT E _ _ ε hε K h hh
    rw [isRelQuasiTight_def] at hQT
    obtain ⟨g, hg⟩ := hQT hε K ⟨h, hh⟩
    rcases subsingleton_or_nontrivial (N ⧸ K) with hSub | hNt
    · have hbot : LinearMap.range h = ⊥ := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
          fun hy ↦ ⟨0, by simp [hy]⟩⟩
      have hE_sub : Subsingleton E :=
        TauCeti.isEssential_bot_iff.mp (hbot ▸ hh.isEssential_range)
      exact ⟨ε, g, .mk hε.injective hε.isEssential_range, hg,
        LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    · obtain ⟨q, hq0⟩ := exists_ne (0 : N ⧸ K)
      have hg_ne : LinearMap.range g ≠ ⊥ := fun hbot ↦ hq0 (hg (by
        have hmem : g q ∈ LinearMap.range g := ⟨q, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem; exact hmem.trans (map_zero g).symm))
      have hg_ess : TauCeti.IsEssential (LinearMap.range g) := hM.isEssential_of_ne_bot hg_ne
      have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
      obtain ⟨σ, hσ⟩ := (Module.Baer.of_injective hε.moduleInjective).extension_property g hg h
      exact ⟨σ, g, .mk (hg_ess.injective_of_injective_comp (hσ.symm ▸ hh.injective))
        (hh.isEssential_range.mono (hσ ▸ LinearMap.range_comp_le_range g σ)), hg, hσ⟩
  tfae_finish

/-- **Lemma 4.7 (sharp repair under uniformity, right-module version)** (`paper.tex` lines
263–274). -/
theorem lem_4_7_tfae_of_isUniform_right {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (hM : Module.IsUniform Rᵐᵒᵖ M) :
    List.TFAE [
      IsRelQuasiTight Rᵐᵒᵖ M N,
      ∀ K : Submodule Rᵐᵒᵖ N, IsRelQuasiTight Rᵐᵒᵖ M (N ⧸ K),
      ∀ {E : Type (max u v)} [AddCommGroup E] [Module Rᵐᵒᵖ E] {ε : M →ₗ[Rᵐᵒᵖ] E},
        TauCeti.IsInjectiveEnvelope ε →
          ∀ (K : Submodule Rᵐᵒᵖ N) (h : (N ⧸ K) →ₗ[Rᵐᵒᵖ] E), IsEssentialEmbedding h →
            ∃ (σ : M →ₗ[Rᵐᵒᵖ] E) (g : (N ⧸ K) →ₗ[Rᵐᵒᵖ] M),
              IsEssentialEmbedding σ ∧ Function.Injective g ∧ σ ∘ₗ g = h
    ] :=
  lem_4_7_tfae_of_isUniform hM

/-- **Corollary 4.19 (repaired, left-module version)** (`paper.tex` lines 387–389): every uniform
weakly injective left `R`-module is nonzero-minimally tight. -/
theorem cor_4_19_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) (hW : IsWeaklyInjective R M) : IsNonzeroMinimallyTight R M :=
  isNonzeroMinimallyTight_of_isWeaklyInjective_of_isUniform hM hW

/-- **Corollary 4.19 (repaired, right-module version)** (`paper.tex` lines 387–389). -/
theorem cor_4_19_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : Module.IsUniform Rᵐᵒᵖ M) (hW : IsWeaklyInjective Rᵐᵒᵖ M) :
    IsNonzeroMinimallyTight Rᵐᵒᵖ M :=
  cor_4_19_repaired hM hW

/-- Equivalence form of **Corollary 4.19 (repaired, left-module version)**: for a uniform module
`M`, weak injectivity is equivalent to nonzero-minimally tightness. -/
theorem cor_4_19_iff_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) : IsWeaklyInjective R M ↔ IsNonzeroMinimallyTight R M :=
  (tight_tfae_of_isUniform hM).out 2 5

/-- Equivalence form of **Corollary 4.19 (repaired, right-module version)**. -/
theorem cor_4_19_iff_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : Module.IsUniform Rᵐᵒᵖ M) :
    IsWeaklyInjective Rᵐᵒᵖ M ↔ IsNonzeroMinimallyTight Rᵐᵒᵖ M :=
  cor_4_19_iff_repaired hM

/-- **Theorem 4.25(1)–(4) (repaired, left-module version)** (`paper.tex` lines 451–460): over a
left q.f.d. ring `R`, for any module `M` of finite Goldie dimension, tightness, weak injectivity,
essential tightness, and quasi tightness are equivalent. -/
theorem thm_4_25_1_to_4_repaired {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hR : IsLeftQfd R) (hM : Module.HasFiniteGoldieDim R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M, IsQuasiTight R M] := by
  tfae_have 1 → 2 := thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd hR
  tfae_have 2 → 1 := IsWeaklyInjective.isTight
  tfae_have 2 → 3 := IsWeaklyInjective.isEssentiallyTight
  tfae_have 3 → 4 := IsEssentiallyTight.isQuasiTight
  tfae_have 4 → 2 := isWeaklyInjective_of_isQuasiTight_of_hasFiniteGoldieDim hM
  tfae_finish

/-- **Theorem 4.25(1)–(4) (repaired, right-module version)** (`paper.tex` lines 451–460). -/
theorem thm_4_25_1_to_4_repaired_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hR : IsRightQfd R) (hM : Module.HasFiniteGoldieDim Rᵐᵒᵖ M) :
    List.TFAE
      [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M, IsQuasiTight Rᵐᵒᵖ M] :=
  thm_4_25_1_to_4_repaired ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR) hM

/-- **Theorem 4.25(1)–(4) (f.g. left module over a left q.f.d. ring)** (`paper.tex` lines
451–460). -/
theorem thm_4_25_of_isLeftQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hR : IsLeftQfd R) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M, IsQuasiTight R M] :=
  thm_4_25_1_to_4_repaired hR (hasFiniteGoldieDim_of_isLeftQfd_of_finite hR)

/-- **Theorem 4.25(1)–(4) (f.g. right module over a right q.f.d. ring)** (`paper.tex` lines
451–460). -/
theorem thm_4_25_of_isRightQfd_of_finite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] (hR : IsRightQfd R) :
    List.TFAE
      [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M,
        IsEssentiallyTight Rᵐᵒᵖ M, IsQuasiTight Rᵐᵒᵖ M] :=
  thm_4_25_of_isLeftQfd_of_finite ((isRightQfd_iff_isLeftQfd_mulOpposite R).mp hR)

/-- **Theorem 4.25(1)–(5) (repaired under uniformity, left-module version)** (`paper.tex` lines
451–460): for any uniform module `M` (unconditionally over any ring `R`, and in particular over any
left q.f.d. ring), all five notions (using `IsNonzeroMinimallyTight` for item (5)) agree. -/
theorem thm_4_25_tfae_of_isUniform {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsUniform R M) :
    List.TFAE [IsTight R M, IsWeaklyInjective R M, IsEssentiallyTight R M, IsQuasiTight R M,
      IsNonzeroMinimallyTight R M] :=
  tight_tfae_of_isUniform hM

/-- **Theorem 4.25(1)–(5) (repaired under uniformity, right-module version)** (`paper.tex` lines
451–460). -/
theorem thm_4_25_tfae_of_isUniform_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (hM : Module.IsUniform Rᵐᵒᵖ M) :
    List.TFAE [IsTight Rᵐᵒᵖ M, IsWeaklyInjective Rᵐᵒᵖ M, IsEssentiallyTight Rᵐᵒᵖ M,
      IsQuasiTight Rᵐᵒᵖ M, IsNonzeroMinimallyTight Rᵐᵒᵖ M] :=
  tight_tfae_of_isUniform_right hM

end Papers.arxiv_2411_12410

end

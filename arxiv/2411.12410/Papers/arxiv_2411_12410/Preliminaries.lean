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

public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Papers.arxiv_2411_12410.IndecomposableEnvelope

import PaperLib.Algebra.Module.BaerInjective
import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie
import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Preliminaries on Indecomposable Envelopes, q.f.d. Rings, and Semiprime Goldie Rings

Establishes Proposition 2.2, Remark 2.3 (Matlis--Papp), Camillo's finite Goldie dimension theorem
and Theorem 2.4 over q.f.d. rings, and Proposition 2.6 over semiprime Goldie rings from Section 2
of Nasief Khlaif and Mohammad Saleh, *Further Notes on Tightness* (`arXiv:2411.12410`).

## Main declarations

* **Proposition 2.2** (`prop_2_2_isTight_iff_isWeaklyInjective`, `prop_2_2_right`): over a direct
  sum of indecomposable injectives, tightness and weak injectivity coincide.
* **Remark 2.3 (Matlis--Papp)** (`rem_2_3_isDirectSumOfIndecomposables_of_isNoetherianRing`,
  `rem_2_3_hasIndecomposableEnvelope_of_isNoetherianRing`, `rem_2_3_right`): over a Noetherian
  ring, every injective module (and hence every injective envelope) is a direct sum of
  indecomposables.
* **Camillo's theorem and Theorem 2.4** (`isLeftQfd_of_isNoetherianRing`,
  `isRightQfd_of_isNoetherianRing_mulOpposite`, `hasFiniteGoldieDim_quotient_of_isLeftQfd`,
  `hasFiniteGoldieDim_of_isLeftQfd_of_finite`, `thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd`,
  `thm_2_4_isTight_iff_isWeaklyInjective_of_isLeftQfd`, `thm_2_4_right`): over a q.f.d. ring,
  every finitely generated module has finite Goldie dimension and every tight module is weakly
  injective.
* **Proposition 2.6** (`prop_2_6_left`, `prop_2_6_right`): every nonsingular module over a
  semiprime Goldie ring is weakly injective.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Proposition 2.2 (lines 88--90): `prop_2_2_isTight_iff_isWeaklyInjective`, `prop_2_2_right`.
  * Remark 2.3 (lines 92--94): `rem_2_3_isDirectSumOfIndecomposables_of_isNoetherianRing`,
    `rem_2_3_hasIndecomposableEnvelope_of_isNoetherianRing`, `rem_2_3_right`.
  * Section 2 q.f.d. discussion and Theorem 2.4 (lines 96--100):
    `isLeftQfd_of_isNoetherianRing`, `isRightQfd_of_isNoetherianRing_mulOpposite`,
    `hasFiniteGoldieDim_quotient_of_isLeftQfd`, `hasFiniteGoldieDim_of_isLeftQfd_of_finite`,
    `thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd`, `thm_2_4_right`.
  * Proposition 2.6 (lines 121--123): `prop_2_6_left`, `prop_2_6_right`.
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w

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

/-! ### Proposition 2.2 (Direct Sums of Indecomposables) -/

/-- **Proposition 2.2 (left-module version)** (`paper.tex` lines 88--90; Jain--López-Permouth 1995
Proposition 2.2): if `M` has an injective envelope decomposing as a direct sum of indecomposable
submodules, then `M` is tight if and only if `M` is weakly injective. -/
theorem prop_2_2_isTight_iff_isWeaklyInjective {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : HasIndecomposableEnvelope R M) :
    IsTight R M ↔ IsWeaklyInjective R M := by
  rw [hasIndecomposableEnvelope_def] at hM
  refine ⟨fun hTight ↦ ?_, fun hWeak ↦ hWeak.isTight⟩
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  refine isWeaklyInjective_of_forall_fg_range fun {E _ _ ε} hε {S₀} hfg ↦ ?_
  have : Module.Injective R E := hε.moduleInjective
  obtain ⟨E₁, E₂, Y, hCompl, hFin, hσY, hYE₁, hY_fg, hY_ess⟩ :=
    exists_isCompl_finiteIndec_and_fg_essential_of_isDirectSumOfIndecomposables (hM hε) hfg
  have : Module.Finite R Y := Module.Finite.iff_fg.mpr hY_fg
  obtain ⟨X, hYX, hXM⟩ := exists_submodule_le_and_equiv_of_isRelTight_of_isCompl_finiteIndec
    hε hCompl hFin hYE₁ hY_ess hTight.rel
  exact ⟨X, hσY.trans hYX, hXM⟩

/-- **Proposition 2.2 (right-module version)** (`paper.tex` lines 88--90): if a right `R`-module
`M` has an injective envelope decomposing as a direct sum of indecomposable submodules, then `M` is
tight if and only if `M` is weakly injective. -/
theorem prop_2_2_right {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (hM : HasIndecomposableEnvelope Rᵐᵒᵖ M) :
    IsTight Rᵐᵒᵖ M ↔ IsWeaklyInjective Rᵐᵒᵖ M :=
  prop_2_2_isTight_iff_isWeaklyInjective hM

/-! ### Remark 2.3 (Matlis--Papp Decomposition over Noetherian Rings) -/

/-- **Remark 2.3 (Matlis--Papp injective decomposition)** (`paper.tex` lines 92--94): over a left
Noetherian ring `R` (`[Small.{v} R]`), every injective left `R`-module `E : Type v` decomposes as a
direct sum of indecomposable submodules. -/
theorem rem_2_3_isDirectSumOfIndecomposables_of_isNoetherianRing {R : Type u} {E : Type v}
    [Ring R] [IsNoetherianRing R] [Small.{v} R] [AddCommGroup E] [Module R E]
    [Module.Injective R E] : IsDirectSumOfIndecomposables R E := by
  let P : Set (Set (Submodule R E)) :=
    {S | sSupIndep S ∧ ∀ D ∈ S, Module.Injective R D ∧ TauCeti.IsIndecomposableModule R D}
  have hchain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hc_chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases c.eq_empty_or_nonempty with rfl | hc_ne
      · simp [sSupIndep_empty]
      · have hdir : Directed (· ⊆ ·) (fun s : c ↦ (s : Set (Submodule R E))) := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          rcases hc_chain.total ha hb with hab | hba
          · exact ⟨⟨b, hb⟩, hab, Set.Subset.rfl⟩
          · exact ⟨⟨a, ha⟩, Set.Subset.rfl, hba⟩
        have heq : ⋃₀ c = ⋃ s : c, (s : Set (Submodule R E)) := Set.sUnion_eq_iUnion
        rw [heq]
        exact sSupIndep_iUnion_of_directed hdir fun s ↦ (hcP s.2).1
    · rintro D ⟨s, hs, hDs⟩
      exact (hcP hs).2 D hDs
  obtain ⟨S, hS_max⟩ := zorn_subset P hchain
  have hSP : S ∈ P := hS_max.prop
  let F : S → Submodule R E := Subtype.val
  have hF_ind : iSupIndep F := (sSupIndep_iff S).mp hSP.1
  have : ∀ d : S, Module.Injective R ↥(F d) := fun d ↦ (hSP.2 d.1 d.2).1
  let E₁ : Submodule R E := ⨆ d : S, F d
  have hE₁_eq : E₁ = sSup S :=
    le_antisymm (iSup_le fun d ↦ le_sSup d.2) (sSup_le fun D hD ↦ le_iSup F ⟨D, hD⟩)
  have hE₁_inj : Module.Injective R E₁ := hF_ind.moduleInjective_iSup
  obtain ⟨r, hr⟩ := hE₁_inj.out E₁.subtype E₁.injective_subtype LinearMap.id
  have hr_proj : ∀ x : E₁, r x = x := fun x ↦ hr x
  let K : Submodule R E := LinearMap.ker r
  have hCompl : IsCompl E₁ K := LinearMap.isCompl_of_proj hr_proj
  have hK_bot : K = ⊥ := by
    by_contra hK_ne
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    have : Module.Injective R K := Module.Injective.of_isCompl hCompl.symm
    let C : Submodule R K := Submodule.span R {(⟨k, hkK⟩ : K)}
    have hC_ne : C ≠ ⊥ := fun h0 ↦ hk0 (by
      have hmem : (⟨k, hkK⟩ : K) ∈ C := Submodule.mem_span_singleton_self _
      rw [h0, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem)
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC_ne
    have : IsNoetherian R C :=
      isNoetherian_of_fg_of_noetherian C (Submodule.fg_span_singleton _)
    have hC_dim : Module.HasFiniteGoldieDim R C := Module.hasFiniteGoldieDim_of_isNoetherian
    obtain ⟨U', _, hU'_unif⟩ := exists_isUniform_submodule_of_hasFiniteGoldieDim hC_dim
    let U : Submodule R K := U'.map C.subtype
    have hU_unif : Module.IsUniform R U :=
      (isUniform_iff_of_isEssentialEmbedding
        (isEssentialEmbedding_of_linearEquiv
          (U'.equivMapOfInjective C.subtype C.injective_subtype))).mp hU'_unif
    obtain ⟨D', K', hD'K', hUD', hU_ess⟩ :=
      (Module.isExtending_iff.mp (inferInstance : Module.IsExtending R K)) U
    let ιU : U →ₗ[R] D' := U.subtype.codRestrict D' fun u ↦ hUD' u.2
    have hιU_inj : Function.Injective ιU := fun a b hab ↦
      Subtype.ext (congrArg (fun z : D' ↦ (z : K)) hab)
    have hιU_range : LinearMap.range ιU = U.comap D'.subtype := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hxU ↦ ⟨⟨x, hxU⟩, rfl⟩⟩
      rw [Subtype.ext_iff] at hu
      have hux : (u : K) = x := by simpa [ιU] using hu
      exact hux ▸ u.2
    have hD'_unif : Module.IsUniform R D' :=
      (isUniform_iff_of_isEssentialEmbedding (.mk hιU_inj (hιU_range ▸ hU_ess))).mp hU_unif
    have hD'_indec : TauCeti.IsIndecomposableModule R D' :=
      isIndecomposableModule_of_isUniform hD'_unif
    have hD'_inj : Module.Injective R D' := Module.Injective.of_isCompl hD'K'
    let D : Submodule R E := D'.map K.subtype
    let eD : D' ≃ₗ[R] D := D'.equivMapOfInjective K.subtype K.injective_subtype
    have hD_inj : Module.Injective R D :=
      ⟨fun {_ _ _ _ _ _} g hg f ↦
        let ⟨h, hh⟩ := hD'_inj.out g hg (eD.symm.toLinearMap ∘ₗ f)
        ⟨eD.toLinearMap ∘ₗ h, fun x ↦ by simp [hh x]⟩⟩
    have hD_indec : TauCeti.IsIndecomposableModule R D := hD'_indec.of_linearEquiv eD
    have hDK_le : D ≤ K := Submodule.map_subtype_le K D'
    have hDE₁_disj : Disjoint D E₁ := hCompl.symm.disjoint.mono_left hDK_le
    have hD_notMem : D ∉ S := fun hDS ↦ by
      have hle : D ≤ D ⊓ E₁ := le_inf le_rfl (hE₁_eq ▸ le_sSup hDS)
      rw [hDE₁_disj.eq_bot, le_bot_iff] at hle
      have : Nontrivial D := hD_indec.nontrivial
      exact Submodule.nontrivial_iff_ne_bot.mp inferInstance hle
    have hins_ind : sSupIndep (insert D S) := by
      rw [sSupIndep_iff, iSupIndep_def]
      rintro ⟨X, hX⟩
      rcases Set.mem_insert_iff.mp hX with rfl | hXS
      · refine hDE₁_disj.mono_right (iSup₂_le fun Y hY ↦ ?_)
        rcases Set.mem_insert_iff.mp Y.2 with hYD | hYS
        · exact (hY (Subtype.ext hYD)).elim
        · exact hE₁_eq ▸ le_sSup hYS
      · rw [Submodule.disjoint_def]
        intro x hxX hxrest
        have hsub : (⨆ (Y : ↑(insert D S)) (_ : Y ≠ ⟨X, hX⟩), (Y : Submodule R E)) ≤
            D ⊔ ⨆ (Z : S) (_ : Z ≠ ⟨X, hXS⟩), F Z := by
          refine iSup₂_le fun Y hY ↦ ?_
          rcases Set.mem_insert_iff.mp Y.2 with hYD | hYS
          · exact le_sup_of_le_left (le_of_eq hYD)
          · exact le_sup_of_le_right
              (le_iSup₂_of_le ⟨Y.1, hYS⟩
                (fun h ↦ hY (Subtype.ext (congrArg (fun z : S ↦ (z : Submodule R E)) h)))
                le_rfl)
        obtain ⟨d, hdD, z, hz, hdz⟩ := Submodule.mem_sup.mp (hsub hxrest)
        have hd0 : d ∈ D ⊓ E₁ := ⟨hdD, by
          rw [show d = (d + z) - z by abel, hdz]
          exact sub_mem ((hE₁_eq ▸ le_sSup hXS) hxX)
            ((iSup₂_le fun Z _ ↦ le_iSup F Z) hz)⟩
        rw [hDE₁_disj.eq_bot, Submodule.mem_bot] at hd0
        rw [hd0, zero_add] at hdz
        exact Submodule.disjoint_def.mp (hF_ind ⟨X, hXS⟩) x hxX (hdz ▸ hz)
    have hins_P : insert D S ∈ P := ⟨hins_ind, fun X hX ↦ by
      rcases Set.mem_insert_iff.mp hX with rfl | hXS
      · exact ⟨hD_inj, hD_indec⟩
      · exact hSP.2 X hXS⟩
    have heq := hS_max.eq_of_subset hins_P (Set.subset_insert D S)
    exact hD_notMem (heq ▸ Set.mem_insert D S)
  have hE₁_top : E₁ = ⊤ := by
    have := hCompl.sup_eq_top
    rwa [hK_bot, sup_bot_eq] at this
  rw [isDirectSumOfIndecomposables_def]
  exact ⟨S, F, hF_ind, hE₁_top, fun d ↦ (hSP.2 d.1 d.2).2⟩

/-- **Remark 2.3 (left-module version)** (`paper.tex` lines 92--94): over a left Noetherian ring
`R`, every left `R`-module `M` has an injective envelope decomposing as a direct sum of
indecomposable submodules. -/
theorem rem_2_3_hasIndecomposableEnvelope_of_isNoetherianRing {R : Type u} {M : Type v}
    [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] :
    HasIndecomposableEnvelope R M := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  rw [hasIndecomposableEnvelope_def]
  intro E _ _ ε hε
  have : Module.Injective R E := hε.moduleInjective
  exact rem_2_3_isDirectSumOfIndecomposables_of_isNoetherianRing

/-- **Remark 2.3 (right-module version)** (`paper.tex` lines 92--94): over a right Noetherian ring
`R`, every right `R`-module `M` has an injective envelope decomposing as a direct sum of
indecomposable submodules. -/
theorem rem_2_3_right {R : Type u} {M : Type v} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] : HasIndecomposableEnvelope Rᵐᵒᵖ M :=
  rem_2_3_hasIndecomposableEnvelope_of_isNoetherianRing

/-! ### Camillo's Theorem and Theorem 2.4 (q.f.d. Rings) -/

/-- Every left Noetherian ring is left q.f.d. (`paper.tex` line 96). -/
theorem isLeftQfd_of_isNoetherianRing {R : Type u} [Ring R] [IsNoetherianRing R] :
    IsLeftQfd R := by
  rw [isLeftQfd_iff]
  intro I
  exact IsNoetherian.noetherian (TauCeti.socle R (R ⧸ I))

/-- Every right Noetherian ring is right q.f.d. (`paper.tex` line 96). -/
theorem isRightQfd_of_isNoetherianRing_mulOpposite {R : Type u} [Ring R] [IsNoetherianRing Rᵐᵒᵖ] :
    IsRightQfd R := by
  rw [isRightQfd_iff_isLeftQfd_mulOpposite]
  exact isLeftQfd_of_isNoetherianRing

private lemma exists_covBy_span_singleton {R : Type u} {Q : Type v} [Ring R]
    [AddCommGroup Q] [Module R Q] {x : Q} (hx : x ≠ 0) :
    ∃ M : Submodule R Q, M ⋖ Submodule.span R {x} := by
  let C : Submodule R Q := Submodule.span R {x}
  let S : Set (Submodule R Q) := {K | K ≤ C ∧ x ∉ K}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc_chain
    rcases c.eq_empty_or_nonempty with rfl | hc_ne
    · refine ⟨⊥, ⟨bot_le, ?_⟩, fun _ h ↦ h.elim⟩
      rw [Submodule.mem_bot]; exact hx
    · refine ⟨sSup c, ⟨sSup_le fun K hK ↦ (hcS hK).1, ?_⟩, fun K hK ↦ le_sSup hK⟩
      intro hx_sup
      obtain ⟨K, hKc, hxK⟩ :=
        (Submodule.mem_sSup_of_directed hc_ne hc_chain.directedOn).mp hx_sup
      exact (hcS hKc).2 hxK
  obtain ⟨M, hM_max⟩ := zorn_le₀ S hchain
  have hMS : M ∈ S := hM_max.prop
  refine ⟨M, lt_of_le_of_ne hMS.1 fun hMC ↦ hMS.2 (hMC ▸ Submodule.mem_span_singleton_self x),
    fun N hMN hNC ↦ ?_⟩
  by_cases hxN : x ∈ N
  · exact hNC.not_ge ((Submodule.span_singleton_le_iff_mem x N).mpr hxN)
  · exact hMN.not_ge (hM_max.2 ⟨hNC.le, hxN⟩ hMN.le)

/-- **Camillo's Theorem (cyclic modules)** (Camillo 1977; `paper.tex` line 96): over a left q.f.d.
ring `R`, every cyclic left `R`-module `R ⧸ I` has finite Goldie dimension. -/
theorem hasFiniteGoldieDim_quotient_of_isLeftQfd {R : Type u} [Ring R]
    (hR : IsLeftQfd R) (I : Ideal R) : Module.HasFiniteGoldieDim R (R ⧸ I) := by
  rw [Module.hasFiniteGoldieDim_iff]
  rintro ⟨U, hU_ne, hU_ind⟩
  have hex : ∀ n : ℕ, ∃ x ∈ U n, x ≠ 0 := fun n ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (hU_ne n)
  choose x hxU hx0 using hex
  let C : ℕ → Submodule R (R ⧸ I) := fun n ↦ Submodule.span R {x n}
  have hCU : ∀ n, C n ≤ U n := fun n ↦ (Submodule.span_singleton_le_iff_mem (x n) (U n)).mpr (hxU n)
  have hcov : ∀ n, ∃ M : Submodule R (R ⧸ I), M ⋖ C n := fun n ↦ exists_covBy_span_singleton (hx0 n)
  choose M hMC using hcov
  let L : Submodule R (R ⧸ I) := ⨆ n, M n
  let J : Ideal R := L.comap I.mkQ
  have hIJ : I ≤ J := fun r hr ↦ by
    change I.mkQ r ∈ L
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr hr]
    exact L.zero_mem
  have hmapJ : Submodule.map I.mkQ (J : Submodule R R) = L :=
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective I) L
  let eQ : ((R ⧸ I) ⧸ L) ≃ₗ[R] (R ⧸ J) :=
    (Submodule.quotEquivOfEq L (Submodule.map I.mkQ (J : Submodule R R)) hmapJ.symm).trans
      (Submodule.quotientQuotientEquivQuotient I J hIJ)
  have : Module.Finite R (TauCeti.socle R (R ⧸ J)) :=
    Module.Finite.iff_fg.mpr ((isLeftQfd_iff R).mp hR J)
  have : IsNoetherian R (TauCeti.socle R (R ⧸ J)) := inferInstance
  have hSocJ_dim : Module.HasFiniteGoldieDim R (TauCeti.socle R (R ⧸ J)) :=
    Module.hasFiniteGoldieDim_of_isNoetherian
  let SocL : Submodule R ((R ⧸ I) ⧸ L) := TauCeti.socle R ((R ⧸ I) ⧸ L)
  have hSoc_map : SocL.map eQ.toLinearMap ≤ TauCeti.socle R (R ⧸ J) := by
    refine Submodule.map_le_iff_le_comap.mpr (TauCeti.socle_le fun m hm ↦ ?_)
    rw [← Submodule.map_le_iff_le_comap]
    have hm' : IsSimpleModule R (m.map eQ.toLinearMap) :=
      IsSimpleModule.congr (eQ.submoduleMap m).symm
    exact TauCeti.le_socle hm'
  let fSoc : SocL →ₗ[R] TauCeti.socle R (R ⧸ J) :=
    (eQ.toLinearMap ∘ₗ SocL.subtype).codRestrict _ fun z ↦ hSoc_map ⟨z, z.2, rfl⟩
  have hfSoc_inj : Function.Injective fSoc := fun a b hab ↦
    SocL.injective_subtype (eQ.injective (congrArg Subtype.val hab))
  have hSocL_dim : Module.HasFiniteGoldieDim R SocL := hSocJ_dim.of_injective hfSoc_inj
  have hL_split : ∀ n, L = M n ⊔ ⨆ k ≠ n, M k := fun n ↦ by
    refine le_antisymm (iSup_le fun k ↦ ?_)
      (sup_le (le_iSup M n) (iSup₂_le fun k _ ↦ le_iSup M k))
    by_cases hkn : k = n
    · subst hkn; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le k hkn le_rfl)
  have hCL_eq : ∀ n, C n ⊓ L = M n := fun n ↦ by
    refine le_antisymm ?_ (le_inf (hMC n).le (le_iSup M n))
    intro c ⟨hcC, hcL⟩
    rw [hL_split n] at hcL
    obtain ⟨m, hmM, m', hm', rfl⟩ := Submodule.mem_sup.mp hcL
    have hm'_zero : m' ∈ U n ⊓ ⨆ k ≠ n, U k := ⟨by
      rw [show m' = (m + m') - m by abel]
      exact sub_mem (hCU n hcC) (hCU n ((hMC n).le hmM)),
      IsConcreteLE.le_iff.mp (iSup₂_mono fun k _ ↦ (hMC k).le.trans (hCU k)) hm'⟩
    rw [(hU_ind n).eq_bot, Submodule.mem_bot] at hm'_zero
    rwa [hm'_zero, add_zero]
  let S : ℕ → Submodule R ((R ⧸ I) ⧸ L) := fun n ↦ (C n).map L.mkQ
  have hS_simple : ∀ n, IsSimpleModule R (S n) := fun n ↦ by
    have hsimple_quot : IsSimpleModule R (C n ⧸ (M n).comap (C n).subtype) :=
      (covBy_iff_quot_is_simple (hMC n).le).mp (hMC n)
    let φn : C n →ₗ[R] (R ⧸ I) ⧸ L := L.mkQ ∘ₗ (C n).subtype
    have hker : LinearMap.ker φn = (M n).comap (C n).subtype := by
      ext ⟨c, hc⟩
      simp only [φn, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨fun hcL ↦ hCL_eq n ▸ ⟨hc, hcL⟩, fun hcM ↦ le_iSup M n hcM⟩
    have hrange : LinearMap.range φn = S n := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    let eS : (C n ⧸ (M n).comap (C n).subtype) ≃ₗ[R] S n :=
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange φn)).trans
        (LinearEquiv.ofEq _ _ hrange)
    exact IsSimpleModule.congr eS.symm
  have hS_le : ∀ n, S n ≤ SocL := fun n ↦ TauCeti.le_socle (hS_simple n)
  let V : ℕ → Submodule R SocL := fun n ↦ (S n).comap SocL.subtype
  have hV_map : ∀ n, (V n).map SocL.subtype = S n := fun n ↦ by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr (hS_le n)
  have hV_ne : ∀ n, V n ≠ ⊥ := fun n h0 ↦ by
    have : Nontrivial (S n) := (hS_simple n).nontrivial
    have hSn : S n ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp inferInstance
    exact hSn (by rw [← hV_map n, h0, Submodule.map_bot])
  have hV_ind : iSupIndep V := by
    rw [iSupIndep_def]; intro n; rw [Submodule.disjoint_def]; intro z hzn hzr
    have hz1 : (z : (R ⧸ I) ⧸ L) ∈ S n := hzn
    have hz2 : (z : (R ⧸ I) ⧸ L) ∈ (⨆ k ≠ n, C k).map L.mkQ := by
      have hmem : (z : (R ⧸ I) ⧸ L) ∈ (⨆ k ≠ n, V k).map SocL.subtype :=
        Submodule.mem_map_of_mem hzr
      rw [map_biSup, biSup_congr fun k _ ↦ hV_map k] at hmem
      rwa [← map_biSup] at hmem
    obtain ⟨c, hcC, hcz⟩ := Submodule.mem_map.mp hz1
    obtain ⟨d, hdC, hdz⟩ := Submodule.mem_map.mp hz2
    have hcd : c - d ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change L.mkQ (c - d) = 0
      rw [map_sub, hcz, hdz, sub_self]
    rw [hL_split n] at hcd
    obtain ⟨m, hmM, m', hm', hcd_eq⟩ := Submodule.mem_sup.mp hcd
    have hcm_eq : c - m = d + m' := by
      calc c - m = (c - d) - m + d := by abel
        _ = (m + m') - m + d := by rw [← hcd_eq]
        _ = d + m' := by abel
    have hcm_zero : c - m ∈ U n ⊓ ⨆ k ≠ n, U k := ⟨sub_mem (hCU n hcC) (hCU n ((hMC n).le hmM)), by
      rw [hcm_eq]
      exact add_mem (IsConcreteLE.le_iff.mp (iSup₂_mono fun k _ ↦ hCU k) hdC)
        (IsConcreteLE.le_iff.mp (iSup₂_mono fun k _ ↦ (hMC k).le.trans (hCU k)) hm')⟩
    rw [(hU_ind n).eq_bot, Submodule.mem_bot, sub_eq_zero] at hcm_zero
    have hcL : c ∈ L := hcm_zero ▸ le_iSup M n hmM
    have hz0 : (z : (R ⧸ I) ⧸ L) = 0 := by
      rw [← hcz, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hcL
    exact Subtype.ext hz0
  exact (Module.hasFiniteGoldieDim_iff.mp hSocL_dim) ⟨V, hV_ne, hV_ind⟩

private lemma hasFiniteGoldieDim_quotient_fin_pi {R : Type u} [Ring R] (hR : IsLeftQfd R) :
    ∀ (n : ℕ) (K : Submodule R (Fin n → R)), Module.HasFiniteGoldieDim R ((Fin n → R) ⧸ K)
  | 0, K => by
    have : Subsingleton ((Fin 0 → R) ⧸ K) := inferInstance
    exact Module.hasFiniteGoldieDim_of_uniformDim_lt_top (by simp)
  | n + 1, K => by
    let Q := (Fin (n + 1) → R) ⧸ K
    let ι₀ : R →ₗ[R] (Fin (n + 1) → R) :=
      { toFun := fun r ↦ Fin.cases r (fun _ ↦ 0)
        map_add' := fun r s ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
        map_smul' := fun r s ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    let f₀ : R →ₗ[R] Q := K.mkQ ∘ₗ ι₀
    let A : Submodule R Q := LinearMap.range f₀
    have hA_dim : Module.HasFiniteGoldieDim R A :=
      (LinearMap.quotKerEquivRange f₀).hasFiniteGoldieDim_iff.mpr
        (hasFiniteGoldieDim_quotient_of_isLeftQfd hR (LinearMap.ker f₀))
    let ι' : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) :=
      { toFun := fun g ↦ Fin.cases 0 g
        map_add' := fun f g ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
        map_smul' := fun r g ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    let π : (Fin n → R) →ₗ[R] (Q ⧸ A) := A.mkQ ∘ₗ K.mkQ ∘ₗ ι'
    have hπ_surj : Function.Surjective π := by
      intro z
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective A z
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K q
      refine ⟨fun i ↦ v i.succ, ?_⟩
      have hv : v = ι₀ (v 0) + ι' (fun i ↦ v i.succ) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [ι₀, ι']
      conv_rhs => rw [hv]
      change A.mkQ (K.mkQ (ι' (fun i ↦ v i.succ))) =
        A.mkQ (K.mkQ (ι₀ (v 0) + ι' (fun i ↦ v i.succ)))
      rw [map_add, map_add]
      have h0 : A.mkQ (f₀ (v 0)) = 0 :=
        (Submodule.Quotient.mk_eq_zero A).mpr ⟨v 0, rfl⟩
      change A.mkQ (K.mkQ (ι' (fun i ↦ v i.succ))) =
        A.mkQ (f₀ (v 0)) + A.mkQ (K.mkQ (ι' (fun i ↦ v i.succ)))
      rw [h0, zero_add]
    have hQA_dim : Module.HasFiniteGoldieDim R (Q ⧸ A) :=
      (LinearMap.quotKerEquivOfSurjective π hπ_surj).hasFiniteGoldieDim_iff.mpr
        (hasFiniteGoldieDim_quotient_fin_pi hR n (LinearMap.ker π))
    exact hasFiniteGoldieDim_of_le_of_quotient A hA_dim hQA_dim

/-- Over a left q.f.d. ring `R`, every finitely generated left `R`-module `N` (in any universe)
has finite Goldie dimension. -/
theorem hasFiniteGoldieDim_of_isLeftQfd_of_finite {R : Type u} {N : Type w} [Ring R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (hR : IsLeftQfd R) :
    Module.HasFiniteGoldieDim R N := by
  obtain ⟨n, K, ⟨e⟩⟩ := exists_linearEquiv_quotient_fin_pi (R := R) (N := N)
  exact e.hasFiniteGoldieDim_iff.mpr (hasFiniteGoldieDim_quotient_fin_pi hR n K)

/-- **Theorem 2.4 (left q.f.d. version)** (`paper.tex` lines 98--100; López-Permouth 1992 Theorem
3.1): over a left q.f.d. ring `R`, every tight left `R`-module is weakly injective. -/
theorem thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hR : IsLeftQfd R) (hM : IsTight R M) :
    IsWeaklyInjective R M := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  refine isWeaklyInjective_of_forall_fg_range fun {E _ _ ε} hε {Y} hY_fg ↦ ?_
  have : Module.Injective R E := hε.moduleInjective
  have : Module.Finite R Y := Module.Finite.iff_fg.mpr hY_fg
  have hY_dim : Module.HasFiniteGoldieDim R Y := hasFiniteGoldieDim_of_isLeftQfd_of_finite hR
  obtain ⟨E₁, E₂, hCompl, hYE₁, hY_ess⟩ :=
    (Module.isExtending_iff.mp (inferInstance : Module.IsExtending R E)) Y
  let ι : Y →ₗ[R] E₁ := Y.subtype.codRestrict E₁ fun y ↦ hYE₁ y.2
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (fun z : E₁ ↦ (z : E)) hab)
  have hι_range : LinearMap.range ι = Y.comap E₁.subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype, ι]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hxY ↦ ⟨⟨x, hxY⟩, rfl⟩⟩
    have hyx : (y : E) = x := congrArg (fun z : E₁ ↦ (z : E)) hy
    exact hyx ▸ y.2
  have hE₁_dim : Module.HasFiniteGoldieDim R E₁ :=
    (hasFiniteGoldieDim_iff_of_isEssentialEmbedding (.mk hι_inj (hι_range ▸ hY_ess))).mp hY_dim
  have : Module.Injective R E₁ := Module.Injective.of_isCompl hCompl
  have hFin : IsFiniteDirectSumOfIndecomposables R E₁ :=
    isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mpr hE₁_dim
  exact exists_submodule_le_and_equiv_of_isRelTight_of_isCompl_finiteIndec
    hε hCompl hFin hYE₁ hY_ess hM.rel

/-- Equivalence form of Theorem 2.4 over a left q.f.d. ring: `M` is tight iff `M` is weakly
injective. -/
theorem thm_2_4_isTight_iff_isWeaklyInjective_of_isLeftQfd {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hR : IsLeftQfd R) :
    IsTight R M ↔ IsWeaklyInjective R M :=
  ⟨thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd hR, fun h ↦ h.isTight⟩

/-- **Theorem 2.4 (right q.f.d. version)** (`paper.tex` lines 98--100): over a right q.f.d. ring
`R`, every tight right `R`-module is weakly injective. -/
theorem thm_2_4_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hR : IsRightQfd R) (hM : IsTight Rᵐᵒᵖ M) : IsWeaklyInjective Rᵐᵒᵖ M := by
  rw [isRightQfd_iff_isLeftQfd_mulOpposite] at hR
  exact thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd hR hM

/-! ### Proposition 2.6 (Nonsingular Modules over Semiprime Goldie Rings) -/

/-- **Proposition 2.6 (left modules)** (`paper.tex` lines 121--123; López-Permouth--Rizvi--Yousif
1993 Proposition 3.8): over a two-sided semiprime Goldie ring `R`, every nonsingular left `R`-module
is weakly injective. -/
theorem prop_2_6_left {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M) :
    IsWeaklyInjective R M :=
  isWeaklyInjective_of_forall_fg_range fun {_ _ _ _} hε {_} hfg ↦
    hM.exists_submodule_le_and_equiv_of_isInjectiveEnvelope hsp hG hε hfg

/-- **Proposition 2.6 (right modules)** (`paper.tex` lines 121--123): over a two-sided semiprime
Goldie ring `R`, every nonsingular right `R`-module is weakly injective. -/
theorem prop_2_6_right {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M) :
    IsWeaklyInjective Rᵐᵒᵖ M :=
  isWeaklyInjective_of_forall_fg_range fun {_ _ _ _} hε {_} hfg ↦
    Module.IsNonsingular.exists_submodule_op_le_and_equiv_of_isInjectiveEnvelope
      hsp hG hM hε hfg

end Papers.arxiv_2411_12410

end

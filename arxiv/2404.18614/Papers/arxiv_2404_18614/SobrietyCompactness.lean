module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.SpaceClasses
public import Papers.arxiv_2404_18614.StoneBaireExamples

import Mathlib.Topology.Category.TopCat.ULift

/-!
# Sobriety, Compactness, and Local Compactness under Projective Limits

This module formalizes Section 3 of Jean Goubault-Larrecq,
*"A Few Projective Classes of (Non-Hausdorff) Topological Spaces"*, `arXiv:2404.18614v2`:

1. Projectivity of sober spaces and of compact sober spaces.
2. Failure of $\omega$-projectivity (and hence projectivity) for compact spaces and Noetherian
   spaces via Stone's sequential counterexample, together with the
   characterizations of Noetherianity (`stoneSpace_noetherianSpace_eqv`).
3. Failure of $\omega$-projectivity (and hence projectivity) for locally compact, locally compact
   sober, stably locally compact, locally compact Hausdorff, compact locally compact, compact
   locally compact sober, and stably compact spaces via Baire space $\mathbb{N}^{\mathbb{N}}$ and
   its topological lifting $(\mathbb{N}^{\mathbb{N}})_\bot$.

## Main declarations

- `Papers.arxiv_2404_18614.isProjectiveClass_soberClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_soberClass`,
  `Papers.arxiv_2404_18614.isProjectiveClass_compactSoberClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_compactSoberClass`: sober spaces and compact
  sober spaces form projective (and $\omega$-projective) classes in every universe `u`.
- `Papers.arxiv_2404_18614.noetherianSpace_strictAnti_closed_iff`,
  `Papers.arxiv_2404_18614.stoneSpace_noetherianSpace_eqv`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactClass`,
  `Papers.arxiv_2404_18614.not_isProjectiveClass_compactClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_noetherianClass`,
  `Papers.arxiv_2404_18614.not_isProjectiveClass_noetherianClass`: characterization of
  Noetherianity on `StoneSpace n` and refutation of ($\omega$-)projectivity for `compactClass` and
  `noetherianClass`.
- `Papers.arxiv_2404_18614.hasCountableCofinal_finset_nat`,
  `Papers.arxiv_2404_18614.isLimitMapConeLiftFunctorOfIsConnected`,
  `Papers.arxiv_2404_18614.isLimitMapConeLiftFunctorOfProjective`: countable cofinality of
  `Finset ℕ` and connected/projective limit preservation for `TopCat.liftFunctor`.
- `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_locallyCompactClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_locallyCompactSoberClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_stablyLocallyCompactClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_locallyCompactHausdorffClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactLocallyCompactClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactLocallyCompactSoberClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_stablyCompactClass`: refutation of
  $\omega$-projectivity (together with `not_isProjectiveClass_*` corollaries) for all seven locally
  compact classes in every universe `u`.

## Source correspondence

Formalizes `projlim.tex` (`arXiv:2404.18614v2`), Section 3:

- `\label{sec:sobr-comp-local}` & `\label{fact:steenrod}`:
  `Papers.arxiv_2404_18614.isProjectiveClass_soberClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_soberClass`,
  `Papers.arxiv_2404_18614.isProjectiveClass_compactSoberClass`,
  `Papers.arxiv_2404_18614.isOmegaProjectiveClass_compactSoberClass`.
- `\label{exa:Stone}`:
  `Papers.arxiv_2404_18614.noetherianSpace_strictAnti_closed_iff`,
  `Papers.arxiv_2404_18614.stoneSpace_noetherianSpace_eqv`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactClass`,
  `Papers.arxiv_2404_18614.not_isProjectiveClass_compactClass`,
  `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_noetherianClass`,
  `Papers.arxiv_2404_18614.not_isProjectiveClass_noetherianClass`.
- `\label{prop:Baire}`, `\label{corl:Baire:lift}`:
  `Papers.arxiv_2404_18614.hasCountableCofinal_finset_nat`,
  `Papers.arxiv_2404_18614.isLimitMapConeLiftFunctorOfIsConnected`,
  `Papers.arxiv_2404_18614.isLimitMapConeLiftFunctorOfProjective`, and all seven
  `not_isOmegaProjectiveClass_*` / `not_isProjectiveClass_*` theorems.

## Formalization Notes

None (Section 3 narrative and proof notes on Stone's partition index and compact saturated subsets
of lifted Baire space are documented in `Papers/arxiv_2404_18614/StoneBaireExamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

universe w v u

/-! ### 1. Projectivity of Sober Spaces and Compact Sober Spaces -/

section SoberAndCompactSober

/-- Sober spaces form a projective class in `TopCat.{u}`. -/
theorem isProjectiveClass_soberClass : IsProjectiveClass soberClass.{u} :=
  fun _ _ _ _ ↦ inferInstance

/-- Sober spaces form an $\omega$-projective class in `TopCat.{u}`. -/
theorem isOmegaProjectiveClass_soberClass : IsOmegaProjectiveClass soberClass.{u} :=
  isProjectiveClass_soberClass.isOmegaProjectiveClass

/-- Compact sober spaces form a projective class in `TopCat.{u}`: sobriety is preserved by all
limits in `TopCat`, and compactness is preserved by projective limits of compact sober spaces by
Steenrod's theorem (`TopCat.compactSpace_of_isLimit_of_compact_sober`). -/
theorem isProjectiveClass_compactSoberClass : IsProjectiveClass compactSoberClass.{u} := by
  refine isProjectiveClass_iff.mpr fun I _ _ _ F c hc hF ↦ ?_
  have : ∀ i : Iᵒᵖ, CompactSpace (F.obj i) := fun i ↦ (hF i).1
  have : ∀ i : Iᵒᵖ, QuasiSober (F.obj i) := fun i ↦ (hF i).2.1
  have : ∀ i : Iᵒᵖ, T0Space (F.obj i) := fun i ↦ (hF i).2.2
  have hSober : soberClass c.pt :=
    isProjectiveClass_soberClass.prop_of_isLimit hc fun i ↦ (hF i).2
  exact ⟨TopCat.compactSpace_of_isLimit_of_compact_sober hc, hSober.1, hSober.2⟩

/-- Compact sober spaces form an $\omega$-projective class in `TopCat.{u}`. -/
theorem isOmegaProjectiveClass_compactSoberClass : IsOmegaProjectiveClass compactSoberClass.{u} :=
  isProjectiveClass_compactSoberClass.isOmegaProjectiveClass

end SoberAndCompactSober

/-! ### 2. Stone's Counterexample: Compact and Noetherian Spaces -/

section StoneNoetherian

/-- A topological space $X$ is Noetherian if and only if it admits no infinite strictly decreasing
sequence $C_0 \supsetneq C_1 \supsetneq \cdots$ of closed subsets. -/
theorem noetherianSpace_strictAnti_closed_iff {X : Type*} [TopologicalSpace X] :
    NoetherianSpace X ↔ ¬ ∃ C : ℕ → Set X, (∀ k, IsClosed (C k)) ∧ StrictAnti C := by
  have h15 := (noetherianSpace_seq_tfae (X := X)).out 1 5
  rw [h15]
  refine ⟨fun hstab ⟨C, hC_cl, hC_anti⟩ ↦ ?_, fun hno C hC_cl hC_anti ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hstab C hC_cl hC_anti.antitone
    exact (hC_anti (Nat.lt_succ_self k)).ne' (hk (k + 1) (Nat.le_succ k))
  · by_contra! hnot
    have hstep : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ C m ⊂ C k := fun k ↦ by
      obtain ⟨m, hkm, hne⟩ := hnot k
      exact ⟨m, hkm, ssubset_of_subset_of_ne (hC_anti hkm) hne.symm⟩
    let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
    have hstrict : StrictAnti (fun r ↦ C (idx r)) :=
      strictAnti_nat_of_succ_lt fun r ↦ (hstep (idx r)).choose_spec.2
    exact hno ⟨fun r ↦ C (idx r), fun r ↦ hC_cl (idx r), hstrict⟩

/-- Every stage `StoneSpace n` of Stone's counterexample satisfies all equivalent characterizations
of Noetherianity (`NoetherianSpace`, compactness of open subsets, hereditary compactness,
stabilization of ascending open chains, stabilization of descending closed chains, and absence of
infinite strictly decreasing closed sequences). -/
theorem stoneSpace_noetherianSpace_eqv (n : ℕ) :
    List.TFAE
        [NoetherianSpace (StoneSpace n),
          ∀ U : Set (StoneSpace n), IsOpen U → IsCompact U,
          ∀ A : Set (StoneSpace n), IsCompact A,
          ∀ U : ℕ → Set (StoneSpace n),
            (∀ k, IsOpen (U k)) → Monotone U → ∃ k, ∀ m, k ≤ m → U k = U m,
          ∀ C : ℕ → Set (StoneSpace n),
            (∀ k, IsClosed (C k)) → Antitone C → ∃ k, ∀ m, k ≤ m → C k = C m] ∧
      (∀ A : Set (StoneSpace n), IsCompact A) ∧
      (∀ U : Set (StoneSpace n), IsOpen U → IsCompact U) ∧
      (∀ U : ℕ → Set (StoneSpace n),
        (∀ k, IsOpen (U k)) → Monotone U → ∃ k, ∀ m, k ≤ m → U k = U m) ∧
      ¬ ∃ C : ℕ → Set (StoneSpace n), (∀ k, IsClosed (C k)) ∧ StrictAnti C := by
  have hTFAE := noetherianSpace_seq_tfae (X := StoneSpace n)
  have hN : NoetherianSpace (StoneSpace n) := inferInstance
  exact ⟨hTFAE, (hTFAE.out 1 3).mp hN, (hTFAE.out 1 2).mp hN, (hTFAE.out 1 4).mp hN,
    noetherianSpace_strictAnti_closed_iff.mp hN⟩

private lemma not_isOmegaProjectiveClass_of_topCatZero
    {P : ObjectProperty TopCat.{u}} {P₀ : ObjectProperty TopCat.{0}}
    (hiff : ∀ X : TopCat.{0}, P (TopCat.uliftFunctor.{u, 0}.obj X) ↔ P₀ X)
    {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I] (hI : HasCountableCofinal I)
    {F : Iᵒᵖ ⥤ TopCat.{0}} {c : Cone F} (hc : IsLimit c)
    (hstages : ∀ i : I, P₀ (F.obj (op i))) (hnot : ¬ P₀ c.pt) :
    ¬ IsOmegaProjectiveClass P :=
  not_isOmegaProjectiveClass_of_small_index (I := I) hI
    (F := F ⋙ TopCat.uliftFunctor.{u, 0})
    (c := TopCat.uliftFunctor.{u, 0}.mapCone c)
    (isLimitOfPreserves TopCat.uliftFunctor.{u, 0} hc)
    (fun i ↦ (hiff (F.obj (op i))).mpr (hstages i))
    (fun h ↦ hnot ((hiff c.pt).mp h))

/-- Compact spaces do not form an $\omega$-projective class in `TopCat.{u}`, witnessed by Stone's
sequential projective system whose stages `StoneSpace n` are compact while their projective limit
is discrete `ℕ`. -/
theorem not_isOmegaProjectiveClass_compactClass : ¬ IsOmegaProjectiveClass compactClass.{u} := by
  refine not_isOmegaProjectiveClass_of_topCatZero (P₀ := compactClass.{0})
    (fun X ↦ ⟨fun h ↦ by have : CompactSpace _ := h; exact X.uliftFunctorObjHomeo.symm.compactSpace,
      fun h ↦ by have : CompactSpace _ := h; exact X.uliftFunctorObjHomeo.compactSpace⟩)
    (HasCountableCofinal.of_countable ℕ) isLimitStoneCone
    (fun n ↦ ?_) (fun h ↦ not_compactSpace_nat h)
  change CompactSpace (StoneSpace n)
  infer_instance

/-- Compact spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_compactClass : ¬ IsProjectiveClass compactClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_compactClass h.isOmegaProjectiveClass

/-- Noetherian spaces do not form an $\omega$-projective class in `TopCat.{u}`, witnessed by
Stone's sequential projective system of Noetherian spaces `StoneSpace n` with non-compact limit
`ℕ`. -/
theorem not_isOmegaProjectiveClass_noetherianClass :
    ¬ IsOmegaProjectiveClass noetherianClass.{u} := by
  refine not_isOmegaProjectiveClass_of_topCatZero (P₀ := noetherianClass.{0})
    (fun X ↦ (noetherianSpace_iff_of_homeomorph X.uliftFunctorObjHomeo).symm)
    (HasCountableCofinal.of_countable ℕ) isLimitStoneCone
    (fun n ↦ ?_) (fun h ↦ ?_)
  · change NoetherianSpace (StoneSpace n)
    infer_instance
  · have : NoetherianSpace ℕ := h
    exact not_compactSpace_nat inferInstance

/-- Noetherian spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_noetherianClass : ¬ IsProjectiveClass noetherianClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_noetherianClass h.isOmegaProjectiveClass

end StoneNoetherian

/-! ### 3. Lifting Preserves Connected & Projective Limits -/

section LiftingLimits

/-- Explicit limit-cone preservation by `TopCat.liftFunctor` over any connected index category `J`:
if `c` is a limit cone for `F : J ⥤ TopCat.{u}`, then `TopCat.liftFunctor.mapCone c` is a limit
cone for `F ⋙ TopCat.liftFunctor`. -/
noncomputable def isLimitMapConeLiftFunctorOfIsConnected {J : Type v} [Category.{w} J]
    [IsConnected J] {F : J ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c) :
    IsLimit (TopCat.liftFunctor.mapCone c) :=
  isLimitOfPreserves TopCat.liftFunctor hc

/-- Explicit limit-cone preservation by `TopCat.liftFunctor` for projective systems indexed by
`Iᵒᵖ` over any nonempty directed preorder `I`. -/
noncomputable def isLimitMapConeLiftFunctorOfProjective {I : Type v} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] {F : Iᵒᵖ ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c) :
    IsLimit (TopCat.liftFunctor.mapCone c) := by
  have := TopCat.preservesLimitsOfShape_op_liftFunctor.{v, u} I
  exact isLimitOfPreserves TopCat.liftFunctor hc

end LiftingLimits

/-! ### 4. Locally Compact Classes via Baire Space and its Lifting -/

section LocallyCompactRefutations

/-- The directed poset `Finset ℕ` of finite subsets of `ℕ` admits a countable cofinal subset,
witnessed by the monotone sequence `n ↦ Finset.range n`. -/
theorem hasCountableCofinal_finset_nat : HasCountableCofinal (Finset ℕ) := by
  refine exists_monotone_cofinal_nat.mpr ⟨Finset.range, Finset.range_mono, fun K ↦ ?_⟩
  refine ⟨Finset.range (K.sup id + 1), ⟨K.sup id + 1, rfl⟩, fun m hm ↦ Finset.mem_range.mpr ?_⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)

private lemma not_isOmegaProjectiveClass_of_baire {P₀ : ObjectProperty TopCat.{0}}
    {P : ObjectProperty TopCat.{u}}
    (hiff : ∀ X : TopCat.{0}, P (TopCat.uliftFunctor.{u, 0}.obj X) ↔ P₀ X)
    (hstage : ∀ K : Finset ℕ, P₀ (TopCat.of (K → ℕ)))
    (hlim : ¬ P₀ (TopCat.of (ℕ → ℕ))) :
    ¬ IsOmegaProjectiveClass P :=
  not_isOmegaProjectiveClass_of_topCatZero hiff hasCountableCofinal_finset_nat
    (isLimitFinsetPiCone (fun _ : ℕ ↦ TopCat.of ℕ)) hstage hlim

private lemma not_isOmegaProjectiveClass_of_liftedBaire {P₀ : ObjectProperty TopCat.{0}}
    {P : ObjectProperty TopCat.{u}}
    (hiff : ∀ X : TopCat.{0}, P (TopCat.uliftFunctor.{u, 0}.obj X) ↔ P₀ X)
    (hstage : ∀ K : Finset ℕ, P₀ (TopCat.of (TopLift (K → ℕ))))
    (hlim : ¬ P₀ (TopCat.of (TopLift (ℕ → ℕ)))) :
    ¬ IsOmegaProjectiveClass P :=
  not_isOmegaProjectiveClass_of_topCatZero hiff hasCountableCofinal_finset_nat
    (isLimitLiftFinsetPiCone (fun _ : ℕ ↦ TopCat.of ℕ)) hstage hlim

private lemma homeo_locallyCompact_iff {A : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    LocallyCompactSpace B ↔ LocallyCompactSpace A :=
  e.locallyCompactSpace_iff.symm

private lemma homeo_sober_iff {A : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    (QuasiSober B ∧ T0Space B) ↔ (QuasiSober A ∧ T0Space A) :=
  ⟨fun ⟨hq, ht0⟩ ↦
    by have := hq; have := ht0; exact ⟨e.isOpenEmbedding.quasiSober, e.isEmbedding.t0Space⟩,
   fun ⟨hq, ht0⟩ ↦
    by have := hq; have := ht0
       exact ⟨e.symm.isOpenEmbedding.quasiSober, e.symm.isEmbedding.t0Space⟩⟩

private lemma homeo_t2_iff {A : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    T2Space B ↔ T2Space A :=
  ⟨fun h ↦ by have := h; exact e.isEmbedding.t2Space,
   fun h ↦ by have := h; exact e.symm.isEmbedding.t2Space⟩

private lemma homeo_compact_iff {A : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    CompactSpace B ↔ CompactSpace A :=
  ⟨fun h ↦ by have := h; exact e.symm.compactSpace,
   fun h ↦ by have := h; exact e.compactSpace⟩

/-- Locally compact spaces do not form an $\omega$-projective class in `TopCat.{u}`, since every
finite discrete power `K → ℕ` (`K : Finset ℕ`) is locally compact whereas Baire space `ℕ → ℕ` is
not. -/
theorem not_isOmegaProjectiveClass_locallyCompactClass :
    ¬ IsOmegaProjectiveClass locallyCompactClass.{u} :=
  not_isOmegaProjectiveClass_of_baire (P₀ := locallyCompactClass.{0})
    (fun X ↦ homeo_locallyCompact_iff X.uliftFunctorObjHomeo)
    (fun K ↦ (stablyLocallyCompactSpace_finset_nat_pi K).toLocallyCompactSpace)
    not_locallyCompactSpace_nat_pi

/-- Locally compact spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_locallyCompactClass :
    ¬ IsProjectiveClass locallyCompactClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_locallyCompactClass h.isOmegaProjectiveClass

/-- Locally compact sober spaces do not form an $\omega$-projective class in `TopCat.{u}`. -/
theorem not_isOmegaProjectiveClass_locallyCompactSoberClass :
    ¬ IsOmegaProjectiveClass locallyCompactSoberClass.{u} :=
  not_isOmegaProjectiveClass_of_baire (P₀ := locallyCompactSoberClass.{0})
    (fun X ↦ by
      simp only [locallyCompactSoberClass_apply]
      exact and_congr (homeo_locallyCompact_iff X.uliftFunctorObjHomeo)
        (homeo_sober_iff X.uliftFunctorObjHomeo))
    (fun K ↦
      let h := stablyLocallyCompactSpace_finset_nat_pi K
      ⟨h.toLocallyCompactSpace, h.toQuasiSober, h.toT0Space⟩)
    (fun h ↦ not_locallyCompactSpace_nat_pi h.1)

/-- Locally compact sober spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_locallyCompactSoberClass :
    ¬ IsProjectiveClass locallyCompactSoberClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_locallyCompactSoberClass h.isOmegaProjectiveClass

/-- Stably locally compact spaces do not form an $\omega$-projective class in `TopCat.{u}`. -/
theorem not_isOmegaProjectiveClass_stablyLocallyCompactClass :
    ¬ IsOmegaProjectiveClass stablyLocallyCompactClass.{u} :=
  not_isOmegaProjectiveClass_of_baire (P₀ := stablyLocallyCompactClass.{0})
    (fun X ↦ (stablyLocallyCompactSpace_congr X.uliftFunctorObjHomeo).symm)
    stablyLocallyCompactSpace_finset_nat_pi
    not_stablyLocallyCompactSpace_nat_pi

/-- Stably locally compact spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_stablyLocallyCompactClass :
    ¬ IsProjectiveClass stablyLocallyCompactClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_stablyLocallyCompactClass h.isOmegaProjectiveClass

/-- Locally compact Hausdorff spaces do not form an $\omega$-projective class in `TopCat.{u}`. -/
theorem not_isOmegaProjectiveClass_locallyCompactHausdorffClass :
    ¬ IsOmegaProjectiveClass locallyCompactHausdorffClass.{u} :=
  not_isOmegaProjectiveClass_of_baire (P₀ := locallyCompactHausdorffClass.{0})
    (fun X ↦ by
      simp only [locallyCompactHausdorffClass_apply]
      exact and_congr (homeo_locallyCompact_iff X.uliftFunctorObjHomeo)
        (homeo_t2_iff X.uliftFunctorObjHomeo))
    (fun K ↦ ⟨(stablyLocallyCompactSpace_finset_nat_pi K).toLocallyCompactSpace,
      show T2Space (K → ℕ) from inferInstance⟩)
    (fun h ↦ not_locallyCompactSpace_nat_pi h.1)

/-- Locally compact Hausdorff spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_locallyCompactHausdorffClass :
    ¬ IsProjectiveClass locallyCompactHausdorffClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_locallyCompactHausdorffClass h.isOmegaProjectiveClass

/-- Compact locally compact spaces do not form an $\omega$-projective class in `TopCat.{u}`,
witnessed by the lifted Baire system `TopLift (K → ℕ)` (`K : Finset ℕ`) with limit
`TopLift (ℕ → ℕ)`. -/
theorem not_isOmegaProjectiveClass_compactLocallyCompactClass :
    ¬ IsOmegaProjectiveClass compactLocallyCompactClass.{u} :=
  not_isOmegaProjectiveClass_of_liftedBaire (P₀ := compactLocallyCompactClass.{0})
    (fun X ↦ by
      simp only [compactLocallyCompactClass_apply]
      exact and_congr (homeo_compact_iff X.uliftFunctorObjHomeo)
        (homeo_locallyCompact_iff X.uliftFunctorObjHomeo))
    (fun K ↦
      let h := stablyCompactSpace_topLift_finset_nat_pi K
      ⟨h.toCompactSpace, h.toStablyLocallyCompactSpace.toLocallyCompactSpace⟩)
    (fun h ↦ not_locallyCompactSpace_topLift_nat_pi h.2)

/-- Compact locally compact spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_compactLocallyCompactClass :
    ¬ IsProjectiveClass compactLocallyCompactClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_compactLocallyCompactClass h.isOmegaProjectiveClass

/-- Compact locally compact sober spaces do not form an $\omega$-projective class in
`TopCat.{u}`. -/
theorem not_isOmegaProjectiveClass_compactLocallyCompactSoberClass :
    ¬ IsOmegaProjectiveClass compactLocallyCompactSoberClass.{u} :=
  not_isOmegaProjectiveClass_of_liftedBaire (P₀ := compactLocallyCompactSoberClass.{0})
    (fun X ↦ by
      simp only [compactLocallyCompactSoberClass_apply]
      exact and_congr (homeo_compact_iff X.uliftFunctorObjHomeo)
        (and_congr (homeo_locallyCompact_iff X.uliftFunctorObjHomeo)
          (homeo_sober_iff X.uliftFunctorObjHomeo)))
    (fun K ↦
      let h := stablyCompactSpace_topLift_finset_nat_pi K
      let hsl := h.toStablyLocallyCompactSpace
      ⟨h.toCompactSpace, hsl.toLocallyCompactSpace, hsl.toQuasiSober, hsl.toT0Space⟩)
    (fun h ↦ not_locallyCompactSpace_topLift_nat_pi h.2.1)

/-- Compact locally compact sober spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_compactLocallyCompactSoberClass :
    ¬ IsProjectiveClass compactLocallyCompactSoberClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_compactLocallyCompactSoberClass h.isOmegaProjectiveClass

/-- Stably compact spaces do not form an $\omega$-projective class in `TopCat.{u}`, since every
`TopLift (K → ℕ)` (`K : Finset ℕ`) is stably compact whereas their projective limit
`TopLift (ℕ → ℕ)` is not locally compact and hence not stably compact. -/
theorem not_isOmegaProjectiveClass_stablyCompactClass :
    ¬ IsOmegaProjectiveClass stablyCompactClass.{u} :=
  not_isOmegaProjectiveClass_of_liftedBaire (P₀ := stablyCompactClass.{0})
    (fun X ↦ (stablyCompactSpace_congr X.uliftFunctorObjHomeo).symm)
    stablyCompactSpace_topLift_finset_nat_pi
    not_stablyCompactSpace_topLift_nat_pi

/-- Stably compact spaces do not form a projective class in `TopCat.{u}`. -/
theorem not_isProjectiveClass_stablyCompactClass :
    ¬ IsProjectiveClass stablyCompactClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_stablyCompactClass h.isOmegaProjectiveClass

end LocallyCompactRefutations

end Papers.arxiv_2404_18614

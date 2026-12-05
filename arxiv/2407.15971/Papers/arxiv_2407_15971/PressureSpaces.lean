/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Tominec, Josefin Ahlkrona, Malte
   Braack, "Well-posedness of the Stokes problem under modified pressure Dirichlet boundary
   conditions", arXiv:2407.15971, https://arxiv.org/abs/2407.15971, DOI:
   https://doi.org/10.1007/s10543-025-01068-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vanishing-Band Pressure Spaces and Essential Support

Canonical formalization of Section 2.1, Section 2.3, and the $L^2_\Delta(\Omega)$ completeness
argument in Section 3.1 of Tominec--Ahlkrona--Braack (`arXiv:2407.15971`).

## Main declarations

* `Papers.«arxiv-2407.15971».l2VanishingOnSubmodule`: closed Hilbert subspace
  $L^2_\Delta(\Omega)$ of functions in $L^2(\Omega)$ vanishing Lebesgue-a.e. on
  $\Omega \cap \Delta$.
* `Papers.«arxiv-2407.15971».isClosed_l2VanishingOnSubmodule`,
  `Papers.«arxiv-2407.15971».instCompleteSpaceL2VanishingOnSubmodule`: closedness and Hilbert
  completeness of $L^2_\Delta(\Omega)$.
* `Papers.«arxiv-2407.15971».l2VanishingOnEquivL2Diff`: linear isometric equivalence
  $L^2_\Delta(\Omega) \simeq_{\ell_i} L^2(\Omega \setminus \Delta)$ via restriction and extension
  by zero.
* `Papers.«arxiv-2407.15971».essSupp`: essential support in $\Omega$.
* `Papers.«arxiv-2407.15971».mem_l2VanishingOnSubmodule_iff_essSupp_subset`: characterization
  $q \in L^2_\Delta(\Omega) \iff \mathrm{ess\,supp}(q) \subseteq \overline{\Omega \setminus \Delta}$
  for open $\Delta \subseteq \Omega$.
* `Papers.«arxiv-2407.15971».const_mem_l2VanishingOn_iff`,
  `Papers.«arxiv-2407.15971».eq_zero_of_const_mem_l2VanishingOn`,
  `Papers.«arxiv-2407.15971».const_mem_l2VanishingOn_frontier_ball`: elimination of nonzero
  constant pressures on positive-volume bands $\Delta$, contrasted with vanishing on the null
  boundary $\partial\Omega$.
* `Papers.«arxiv-2407.15971».not_l2VanishingOn_eq_exactEssSupp_disk`: counterexample showing that
  the literal equality condition $\mathrm{ess\,supp}(q) = \overline{\Omega \setminus \Delta}$
  excludes $0$ and strictly smaller-support nonzero functions in $L^2_\Delta(\Omega)$ on the unit
  disk.

## Source correspondence

* Section 2.1 (`\label{eq:essentially_supported_pressure_space}`, `\label{eq:essential_support}`):
  `l2VanishingOnSubmodule`, `essSupp`, `mem_l2VanishingOnSubmodule_iff_essSupp_subset`.
* Section 2.3 (`\label{sec:discussion_require_p_on_bnd}`): `const_mem_l2VanishingOn_iff`,
  `eq_zero_of_const_mem_l2VanishingOn`, `const_mem_l2VanishingOn_frontier_ball`.
* Section 3.1 (`\label{sec:theory_overview}`): `l2VanishingOnEquivL2Diff`,
  `instCompleteSpaceL2VanishingOnSubmodule`, `completeSpace_l2VanishingOnSubmodule`.

## Formalization notes

* In Section 2.1 (`\label{eq:essentially_supported_pressure_space}`), defining
  $L^2_\Delta(\Omega)$ via $\mathrm{ess\,supp}(q) = \overline{\Omega \setminus \Delta}$ rather than
  $\mathrm{ess\,supp}(q) \subseteq \overline{\Omega \setminus \Delta}$ excludes $q = 0$ as well as
  nonzero functions supported strictly inside $\Omega \setminus \Delta$
  (`not_l2VanishingOn_eq_exactEssSupp_disk`). Replacing `=` with `\subseteq` restores equivalence
  with vanishing a.e. on open $\Delta \subseteq \Omega$
  (`mem_l2VanishingOnSubmodule_iff_essSupp_subset`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. The Vanishing-Band Subspace $L^2_\Delta(\Omega)$ -/

section VanishingSubspace

variable {d : ℕ}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def restrictInterL (Ω : Opens (Euc d)) (Δ : Set (Euc d)) :
    Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω : Set (Euc d)) ∩ Δ)) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top (by
    simpa only [one_smul] using Measure.restrict_mono Set.inter_subset_left le_rfl)

private lemma restrictInterL_ae (Ω : Opens (Euc d)) (Δ : Set (Euc d))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
    (restrictInterL Ω Δ q : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)]
      (q : Euc d → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top _ q

/-- The closed linear subspace $L^2_\Delta(\Omega) \subseteq L^2(\Omega)$ consisting of
square-integrable functions on $\Omega$ that vanish Lebesgue-almost everywhere on
$\Omega \cap \Delta$. -/
def l2VanishingOnSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) |
    (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] 0}
  add_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
    change ((q₁ + q₂ : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) : Euc d → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] 0
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        (Lp.coeFn_add q₁ q₂), h₁, h₂] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply, hx₁, hx₂, Pi.zero_apply, add_zero]
  zero_mem' := by
    change ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) : Euc d → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] 0
    exact ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) (Lp.coeFn_zero ℝ 2 _)
  smul_mem' := fun c {q} hq ↦ by
    change ((c • q : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) : Euc d → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] 0
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        (Lp.coeFn_smul c q), hq] with x hsm hx
    rw [hsm, Pi.smul_apply, hx, Pi.zero_apply, smul_zero]

/-- Membership in `l2VanishingOnSubmodule Ω Δ` holds iff `q = 0` a.e. on `Ω ∩ Δ`. -/
@[simp, grind =]
theorem mem_l2VanishingOnSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Δ : Set (EuclideanSpace ℝ (Fin d))}
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ l2VanishingOnSubmodule Ω Δ ↔
      (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] 0 :=
  Iff.rfl

/-- Definitional unfolding of `l2VanishingOnSubmodule`. -/
theorem l2VanishingOnSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    (l2VanishingOnSubmodule Ω Δ :
        Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) =
      {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) |
        (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] 0} :=
  Set.ext fun _ ↦ mem_l2VanishingOnSubmodule_iff

/-- When `Δ ⊆ Ω`, membership in `l2VanishingOnSubmodule Ω Δ` holds iff `q = 0` a.e. on `Δ`. -/
theorem mem_l2VanishingOnSubmodule_iff_of_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ l2VanishingOnSubmodule Ω Δ ↔
      (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Δ] 0 := by
  rw [mem_l2VanishingOnSubmodule_iff, Set.inter_eq_right.mpr hΔ]

/-- Almost-everywhere indicator characterization of `l2VanishingOnSubmodule Ω Δ` for measurable
`Δ`. -/
theorem mem_l2VanishingOnSubmodule_iff_indicator {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ l2VanishingOnSubmodule Ω Δ ↔
      ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ).indicator
          (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (q : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [mem_l2VanishingOnSubmodule_iff]
  set f : Euc d → ℝ := (q : Euc d → ℝ)
  have hpart_meas :
      volume.restrict (Ω : Set (Euc d)) =
        volume.restrict (((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ)) :=
    congrArg volume.restrict (Set.sdiff_union_inter _ _).symm
  constructor
  · intro hq
    rw [hpart_meas]
    dsimp only [Filter.EventuallyEq]
    rw [ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · refine (ae_restrict_mem (Ω.isOpen.measurableSet.diff hΔ)).mono fun x hx ↦ ?_
      exact Set.indicator_of_mem hx f
    · filter_upwards [hq, ae_restrict_mem (Ω.isOpen.measurableSet.inter hΔ)] with x hqx hx
      have hnot : x ∉ (Ω : Set (Euc d)) \ Δ := fun hmem ↦ hmem.2 hx.2
      rw [Set.indicator_of_notMem hnot, hqx, Pi.zero_apply]
  · intro hind
    have hind' : (((Ω : Set (Euc d)) \ Δ).indicator f) =ᵐ[
        volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] f :=
      ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) hind
    filter_upwards [hind', ae_restrict_mem (Ω.isOpen.measurableSet.inter hΔ)] with x hx hmem
    have hnot : x ∉ (Ω : Set (Euc d)) \ Δ := fun hdiff ↦ hdiff.2 hmem.2
    rw [← hx, Set.indicator_of_notMem hnot, Pi.zero_apply]

/-- As the kernel of restriction to `Ω ∩ Δ`, `l2VanishingOnSubmodule Ω Δ` is closed in `L²(Ω)`. -/
theorem isClosed_l2VanishingOnSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (l2VanishingOnSubmodule Ω Δ :
      Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by
  have hpre : (l2VanishingOnSubmodule Ω Δ :
      Set (Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))))) = (restrictInterL Ω Δ) ⁻¹' {0} := by
    ext q
    simp only [SetLike.mem_coe, mem_l2VanishingOnSubmodule_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Lp.ext_iff]
    exact ⟨fun h ↦ (restrictInterL_ae Ω Δ q).trans (h.trans (Lp.coeFn_zero ℝ 2 _).symm),
      fun h ↦ (restrictInterL_ae Ω Δ q).symm.trans (h.trans (Lp.coeFn_zero ℝ 2 _))⟩
  rw [hpre]
  exact isClosed_singleton.preimage (restrictInterL Ω Δ).continuous

/-- Hilbert completeness of the closed subspace `l2VanishingOnSubmodule Ω Δ`. -/
instance instCompleteSpaceL2VanishingOnSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (l2VanishingOnSubmodule Ω Δ) :=
  (isClosed_l2VanishingOnSubmodule Ω Δ).completeSpace_coe

end VanishingSubspace

/-! ### 2. Isometric Isomorphism $L^2_\Delta(\Omega) \simeq L^2(\Omega \setminus \Delta)$ -/

section IsometricEquivalence

variable {d : ℕ}

private def restrictDiffL (Ω : Opens (Euc d)) (Δ : Set (Euc d)) :
    Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω : Set (Euc d)) \ Δ)) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top (by
    simpa only [one_smul] using Measure.restrict_mono Set.sdiff_subset le_rfl)

private lemma restrictDiffL_ae (Ω : Opens (Euc d)) (Δ : Set (Euc d))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
    (restrictDiffL Ω Δ q : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)]
      (q : Euc d → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top _ q

private def extendDiffL (Ω : Opens (Euc d)) {Δ : Set (Euc d)} (hΔ : MeasurableSet Δ) :
    Lp ℝ 2 (volume.restrict ((Ω : Set (Euc d)) \ Δ)) →ₗᵢ[ℝ] l2VanishingOnSubmodule Ω Δ where
  toFun g :=
    ⟨TauCeti.extendByZeroLpₗᵢ ℝ volume (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
      Set.sdiff_subset g, by
      rw [mem_l2VanishingOnSubmodule_iff]
      have hsub : volume.restrict ((Ω : Set (Euc d)) ∩ Δ) ≤ volume.restrict (Ω : Set (Euc d)) :=
        Measure.restrict_mono Set.inter_subset_left le_rfl
      filter_upwards [ae_mono hsub (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ
          (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet Set.sdiff_subset g),
        ae_restrict_mem (Ω.isOpen.measurableSet.inter hΔ)] with x hx hxmem
      exact hx fun hdiff ↦ hdiff.2 hxmem.2⟩
  map_add' g₁ g₂ := Subtype.ext (map_add
    (TauCeti.extendByZeroLpₗᵢ ℝ volume (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
      Set.sdiff_subset) g₁ g₂)
  map_smul' c g := Subtype.ext (map_smul
    (TauCeti.extendByZeroLpₗᵢ ℝ volume (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
      Set.sdiff_subset) c g)
  norm_map' g :=
    (TauCeti.extendByZeroLpₗᵢ ℝ volume (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
      Set.sdiff_subset).norm_map g

/-- Explicit linear isometric equivalence between $L^2_\Delta(\Omega)$ and
$L^2(\Omega \setminus \Delta)$, given forward by restriction and backward by extension by zero. -/
def l2VanishingOnEquivL2Diff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) :
    l2VanishingOnSubmodule Ω Δ ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      ((restrictDiffL Ω Δ).toLinearMap.comp (l2VanishingOnSubmodule Ω Δ).subtype)
      (extendDiffL Ω hΔ).toLinearMap
      (by
        refine LinearMap.ext fun g ↦ Lp.ext ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype,
          LinearIsometry.coe_toLinearMap]
        filter_upwards [restrictDiffL_ae Ω Δ (extendDiffL Ω hΔ g).1,
          MeasureTheory.ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)
            (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
              Set.sdiff_subset g),
          ae_restrict_mem (Ω.isOpen.measurableSet.diff hΔ)] with x h1 h2 hx
        change (restrictDiffL Ω Δ (extendDiffL Ω hΔ g).1 : Euc d → ℝ) x = g x
        rw [h1]
        exact h2.trans (Set.indicator_of_mem hx _))
      (by
        refine LinearMap.ext fun q ↦ Subtype.ext (Lp.ext ?_)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype,
          LinearIsometry.coe_toLinearMap]
        have hpart_meas :
            volume.restrict (Ω : Set (Euc d)) =
              volume.restrict (((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ)) :=
          congrArg volume.restrict (Set.sdiff_union_inter _ _).symm
        set f : Euc d → ℝ :=
          ((extendDiffL Ω hΔ (restrictDiffL Ω Δ q.1) : l2VanishingOnSubmodule Ω Δ).1 : Euc d → ℝ)
        set qf : Euc d → ℝ := (q.1 : Euc d → ℝ)
        change f =ᵐ[volume.restrict (Ω : Set (Euc d))] qf
        rw [hpart_meas]
        dsimp only [Filter.EventuallyEq]
        rw [ae_restrict_union_iff]
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)
              (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
                Set.sdiff_subset (restrictDiffL Ω Δ q.1)),
            restrictDiffL_ae Ω Δ q.1, ae_restrict_mem (Ω.isOpen.measurableSet.diff hΔ)]
            with x h1 h2 hx
          exact (h1.trans (Set.indicator_of_mem hx _)).trans h2
        · filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
              (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ
                (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
                Set.sdiff_subset (restrictDiffL Ω Δ q.1)),
            mem_l2VanishingOnSubmodule_iff.mp q.property,
            ae_restrict_mem (Ω.isOpen.measurableSet.inter hΔ)] with x h1 h2 hx
          have hnot : x ∉ (Ω : Set (Euc d)) \ Δ := fun hmem ↦ hmem.2 hx.2
          exact (h1 hnot).trans h2.symm)
    norm_map' := fun q ↦ by
      have hq_norm_sq : ‖q‖ ^ 2 = ‖restrictDiffL Ω Δ q.1‖ ^ 2 := by
        have hpart : (Ω : Set (Euc d)) = ((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ) :=
          (Set.sdiff_union_inter _ _).symm
        have hae : (fun x ↦ ‖(q.1 : Euc d → ℝ) x‖ ^ 2) =ᵐ[
            volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] fun _ ↦ (0 : ℝ) :=
          (mem_l2VanishingOnSubmodule_iff.mp q.property).mono fun x hx ↦ by
            change ‖(q.1 : Euc d → ℝ) x‖ ^ 2 = 0
            rw [hx, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
        rw [← Submodule.norm_coe q, ← Lp.integral_norm_sq_eq_norm_sq q.1,
          ← Lp.integral_norm_sq_eq_norm_sq (restrictDiffL Ω Δ q.1)]
        calc ∫ x in (Ω : Set (Euc d)), ‖(q.1 : Euc d → ℝ) x‖ ^ 2
            = ∫ x in ((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ),
                ‖(q.1 : Euc d → ℝ) x‖ ^ 2 := by
                rw [← hpart]
          _ = ∫ x in (Ω : Set (Euc d)) \ Δ, ‖(q.1 : Euc d → ℝ) x‖ ^ 2 :=
              integral_union_eq_left_of_ae hae
          _ = ∫ x in (Ω : Set (Euc d)) \ Δ, ‖(restrictDiffL Ω Δ q.1 : Euc d → ℝ) x‖ ^ 2 :=
              integral_congr_ae ((restrictDiffL_ae Ω Δ q.1).symm.mono fun x hx ↦ by
                dsimp only; rw [hx])
      exact le_antisymm (le_of_sq_le_sq hq_norm_sq.ge (norm_nonneg _))
        (le_of_sq_le_sq hq_norm_sq.le (norm_nonneg _)) }

/-- Definitional unfolding of `l2VanishingOnEquivL2Diff`. -/
theorem l2VanishingOnEquivL2Diff_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : l2VanishingOnSubmodule Ω Δ) :
    l2VanishingOnEquivL2Diff Ω hΔ q =
      Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top (by
        simpa only [one_smul] using Measure.restrict_mono Set.sdiff_subset le_rfl) q.1 := by
  rfl

/-- Almost everywhere on `Ω \ Δ`, `l2VanishingOnEquivL2Diff Ω hΔ q` equals `q`. -/
theorem l2VanishingOnEquivL2Diff_apply_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) (q : l2VanishingOnSubmodule Ω Δ) :
    (l2VanishingOnEquivL2Diff Ω hΔ q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)]
      (q.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  restrictDiffL_ae Ω Δ q.1

/-- The inverse of `l2VanishingOnEquivL2Diff` is `TauCeti.extendByZeroLpₗᵢ`. -/
@[simp, grind =]
theorem coe_l2VanishingOnEquivL2Diff_symm_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (g : Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ))) :
    (((l2VanishingOnEquivL2Diff Ω hΔ).symm g : l2VanishingOnSubmodule Ω Δ) :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      TauCeti.extendByZeroLpₗᵢ ℝ volume (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
        Set.sdiff_subset g := by
  rfl

/-- Completeness of `l2VanishingOnSubmodule Ω Δ` stated directly as a theorem (matching the
isometric isomorphism with $L^2(\Omega \setminus \Delta)$ when $\Delta$ is measurable). -/
theorem completeSpace_l2VanishingOnSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (l2VanishingOnSubmodule Ω Δ) :=
  inferInstance

end IsometricEquivalence

/-! ### 3. Essential Support Characterization and Section 2.1 Statement Discrepancy -/

section EssentialSupport

variable {d : ℕ}

/-- Essential support of `q ∈ L²(Ω)` relative to `Ω`: the closure of the complement in `Ω` of all
open balls `B ⊆ Ω` on which `q = 0` Lebesgue-almost everywhere. -/
def essSupp (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closure ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
    ⋃₀ {B : Set (EuclideanSpace ℝ (Fin d)) |
      ∃ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ B = Metric.ball x r ∧
        B ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B] 0})

/-- Definitional unfolding of `essSupp`. -/
theorem essSupp_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    essSupp Ω q = closure ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃₀ {B : Set (EuclideanSpace ℝ (Fin d)) |
        ∃ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ B = Metric.ball x r ∧
          B ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
          (q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B] 0}) := by rfl

/-- The essential support of `q ∈ L²(Ω)` is contained in `closure Ω`. -/
theorem essSupp_subset_closure (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    essSupp Ω q ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  closure_mono Set.sdiff_subset

/-- The zero function has empty essential support in `Ω`. -/
@[simp, grind =]
theorem essSupp_zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    essSupp Ω (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = ∅ := by
  rw [essSupp_def]
  have hcov : (Ω : Set (Euc d)) ⊆
      ⋃₀ {B : Set (Euc d) | ∃ (x : Euc d) (r : ℝ), 0 < r ∧ B = Metric.ball x r ∧
        B ⊆ (Ω : Set (Euc d)) ∧
        ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) : Euc d → ℝ) =ᵐ[
          volume.restrict B] 0} := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    refine Set.mem_sUnion.mpr ⟨Metric.ball x r, ⟨x, r, hr, rfl, hball, ?_⟩, Metric.mem_ball_self hr⟩
    exact ae_mono (Measure.restrict_mono hball le_rfl) (Lp.coeFn_zero ℝ 2 _)
  rw [Set.sdiff_eq_empty.mpr hcov, closure_empty]

/-- For an open band `Δ ⊆ Ω`, `q ∈ L²(Ω)` vanishes almost everywhere on `Δ` if and only if
`essSupp Ω q ⊆ closure (Ω \ Δ)`. -/
theorem mem_l2VanishingOnSubmodule_iff_essSupp_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔo : IsOpen Δ)
    (hΔ : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ l2VanishingOnSubmodule Ω Δ ↔
      essSupp Ω q ⊆ closure ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ) := by
  let S : Set (Set (Euc d)) :=
    {B : Set (Euc d) | ∃ (x : Euc d) (r : ℝ), 0 < r ∧ B = Metric.ball x r ∧
      B ⊆ (Ω : Set (Euc d)) ∧ (q : Euc d → ℝ) =ᵐ[volume.restrict B] 0}
  rw [mem_l2VanishingOnSubmodule_iff_of_subset hΔ, essSupp_def]
  refine ⟨fun hq ↦ closure_mono (Set.sdiff_subset_sdiff_right fun x hx ↦ ?_), fun hcl ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΔo x hx
    refine Set.mem_sUnion.mpr ⟨Metric.ball x r, ⟨x, r, hr, rfl, hball.trans hΔ, ?_⟩,
      Metric.mem_ball_self hr⟩
    exact ae_mono (Measure.restrict_mono hball le_rfl) hq
  · have hΔ_disj : Disjoint Δ (closure ((Ω : Set (Euc d)) \ Δ)) :=
      disjoint_sdiff_self_right.closure_right hΔo
    have hΔ_sub : Δ ⊆ ⋃₀ S := fun x hx ↦ by
      have hx_not_cl : x ∉ closure ((Ω : Set (Euc d)) \ ⋃₀ S) := fun hxS ↦
        Set.disjoint_left.mp hΔ_disj hx (hcl hxS)
      have hx_not_diff : x ∉ (Ω : Set (Euc d)) \ ⋃₀ S := fun hmem ↦ hx_not_cl (subset_closure hmem)
      exact by_contradiction fun hxS ↦ hx_not_diff ⟨hΔ hx, hxS⟩
    have hS_open : ∀ B ∈ S, IsOpen B := by
      rintro B ⟨x, r, _, rfl, -, -⟩
      exact Metric.isOpen_ball
    obtain ⟨T, hT_count, hT_sub, hT_eq⟩ := TopologicalSpace.isOpen_sUnion_countable S hS_open
    have hae_T : (q : Euc d → ℝ) =ᵐ[volume.restrict (⋃₀ T)] 0 := by
      rw [Set.sUnion_eq_biUnion, ae_eq_restrict_biUnion_iff (fun B ↦ B) hT_count]
      intro B hB
      rcases hT_sub hB with ⟨_, _, _, rfl, -, hBq⟩
      exact hBq
    exact ae_mono (Measure.restrict_mono (hΔ_sub.trans hT_eq.symm.subset) le_rfl) hae_T

end EssentialSupport

/-! ### 4. Constants, Null Boundaries vs Positive-Volume Bands, and Erratum 1 Disproof -/

section ConstantsAndWitnesses

variable {d : ℕ}

/-- A constant function `c ∈ L²(Ω)` (on a finite-measure open set `Ω`) belongs to
`l2VanishingOnSubmodule Ω Δ` for `Δ ⊆ Ω` iff `c = 0` or `volume Δ = 0`. -/
theorem const_mem_l2VanishingOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (c : ℝ) :
    let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa using hfin⟩
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c ∈
        l2VanishingOnSubmodule Ω Δ ↔
      c = 0 ∨ volume Δ = 0 := by
  dsimp only
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  rw [mem_l2VanishingOnSubmodule_iff_of_subset hΔ]
  have hconst : (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c : Euc d → ℝ) =ᵐ[
      volume.restrict Δ] fun _ ↦ c :=
    ae_mono (Measure.restrict_mono hΔ le_rfl) (Lp.coeFn_const 2 _ c)
  constructor
  · intro hq
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hae : (fun _ : Euc d ↦ c) =ᵐ[volume.restrict Δ] fun _ ↦ (0 : ℝ) :=
        hconst.symm.trans (hq.mono fun _ h ↦ h)
      have hnull := ae_iff.mp hae
      have hset : {a : Euc d | ¬ (fun _ : Euc d ↦ c) a = 0} = Set.univ :=
        Set.ext fun _ ↦ iff_of_true hc trivial
      rwa [hset, Measure.restrict_apply_univ] at hnull
  · rintro (rfl | hΔ0)
    · exact hconst.mono fun _ h ↦ h
    · rw [Measure.restrict_eq_zero.mpr hΔ0, ae_zero]
      exact Filter.eventually_bot

/-- On a positive-volume subset `Δ ⊆ Ω`, the only constant function in `l2VanishingOnSubmodule Ω Δ`
is `0`. -/
theorem eq_zero_of_const_mem_l2VanishingOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΔ_pos : 0 < volume Δ) (c : ℝ)
    (hc : let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hfin⟩
      Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c ∈
        l2VanishingOnSubmodule Ω Δ) :
    c = 0 :=
  ((const_mem_l2VanishingOn_iff hfin hΔ c).mp hc).resolve_right hΔ_pos.ne'

/-- On any Euclidean ball `Ω = B(x₀, R)` in dimension `d > 0`, `frontier Ω` is Lebesgue-null, so
every constant pressure belongs to `l2VanishingOnSubmodule Ω (frontier Ω)` (explaining why
pointwise-null boundary vanishing $p|_{\partial\Omega} = 0$ does not eliminate constants in
$L^2$). -/
theorem const_mem_l2VanishingOn_frontier_ball (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    (R c : ℝ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    have instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa only [Ω, Opens.coe_mk, Measure.restrict_apply_univ] using
        (measure_ball_lt_top : volume (Metric.ball x₀ R) < ⊤)⟩
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c ∈
      l2VanishingOnSubmodule Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro Ω instFin
  rw [mem_l2VanishingOnSubmodule_iff]
  have instNontriv : Nontrivial (Euc d) := ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congrArg (fun z : Euc d ↦ z ⟨0, hd⟩) h
    simp at h0⟩⟩
  have hfr_null : volume ((Ω : Set (Euc d)) ∩ frontier (Ω : Set (Euc d))) = 0 :=
    measure_mono_null (fun _ hy ↦ frontier_ball_subset_sphere hy.2)
      (Measure.addHaar_sphere volume x₀ R)
  rw [Measure.restrict_eq_zero.mpr hfr_null, ae_zero]
  exact Filter.eventually_bot

/-- Counterexample showing that replacing `⊆` with `=` in the essential-support characterization
fails on the unit disk `Ω = B(0, 1) ⊆ ℝ²` with open outer annulus
`Δ = B(0, 1) \ closedBall 0 (1 / 2)` (`0 < volume Δ` and `0 < volume (Ω \ Δ)`): both `q = 0` and
a nonzero inner-disk indicator `q₀ ∈ l2VanishingOnSubmodule Ω Δ` fail the literal equality
`essSupp Ω q = closure (Ω \ Δ)`. -/
theorem not_l2VanishingOn_eq_exactEssSupp_disk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)
    IsOpen Δ ∧ Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ 0 < volume Δ ∧
      0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Δ) ∧
      ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ∈
          l2VanishingOnSubmodule Ω Δ ∧
        essSupp Ω (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ≠
          closure ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Δ)) ∧
      ∃ q₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
        q₀ ≠ 0 ∧ q₀ ∈ l2VanishingOnSubmodule Ω Δ ∧
          essSupp Ω q₀ ≠ closure ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Δ) := by
  intro Ω Δ
  have hΔ_open : IsOpen Δ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hΔ_sub : Δ ⊆ (Ω : Set (Euc 2)) := Set.sdiff_subset
  have hΔ_ne : Δ.Nonempty := by
    refine ⟨EuclideanSpace.single 0 (3 / 4), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
      norm_num
    · rw [Metric.mem_closedBall, dist_zero_right, not_le, PiLp.norm_single,
        Real.norm_of_nonneg (by norm_num)]
      norm_num
  have hΔ_pos : 0 < volume Δ := hΔ_open.measure_pos volume hΔ_ne
  have hdiff_eq : (Ω : Set (Euc 2)) \ Δ = Metric.closedBall 0 (1 / 2) := by
    ext x
    change (x ∈ Metric.ball (0 : Euc 2) 1 ∧ ¬ (x ∈ Metric.ball (0 : Euc 2) 1 ∧
      x ∉ Metric.closedBall (0 : Euc 2) (1 / 2))) ↔ x ∈ Metric.closedBall (0 : Euc 2) (1 / 2)
    rw [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ by_contradiction fun h ↦ hx2 ⟨hx1, h⟩,
      fun hx ↦ ⟨lt_of_le_of_lt hx (by norm_num), fun ⟨_, h⟩ ↦ h hx⟩⟩
  have hdiff_pos : 0 < volume ((Ω : Set (Euc 2)) \ Δ) := by
    rw [hdiff_eq]
    exact (measure_ball_pos volume (0 : Euc 2) (by norm_num)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have h0_mem : (0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc 2)))) ∈ l2VanishingOnSubmodule Ω Δ :=
    Submodule.zero_mem _
  have h0_neq : essSupp Ω (0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc 2)))) ≠
      closure ((Ω : Set (Euc 2)) \ Δ) := by
    rw [essSupp_zero, hdiff_eq, Metric.isClosed_closedBall.closure_eq]
    intro heq
    have h0in : (0 : Euc 2) ∈ (∅ : Set (Euc 2)) := by
      rw [heq]
      exact Metric.mem_closedBall_self (by norm_num)
    exact h0in
  let B0 : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 / 4)
  have hB0_fin : (volume.restrict (Ω : Set (Euc 2))) B0 ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
  let q0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc 2))) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hB0_fin (1 : ℝ)
  have hq0_ne : q0 ≠ 0 := by
    intro hq
    have hint0 : ∫ x in B0, (q0 : Euc 2 → ℝ) x = 0 := by
      have hae : (q0 : Euc 2 → ℝ) =ᵐ[volume.restrict B0] fun _ ↦ (0 : ℝ) := by
        rw [hq]
        exact ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl)
          ((Lp.coeFn_zero ℝ 2 _).mono fun _ h ↦ h)
      rw [integral_congr_ae hae, integral_zero]
    have hsub_B0 : B0 ⊆ (Ω : Set (Euc 2)) := Metric.ball_subset_ball (by norm_num)
    have hq_B0 : (q0 : Euc 2 → ℝ) =ᵐ[volume.restrict B0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_B0 le_rfl)
          (indicatorConstLp_coeFn : (q0 : Euc 2 → ℝ) =ᵐ[_] _),
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx1 hxB0
      exact hx1.trans (Set.indicator_of_mem hxB0 _)
    have hint1 : ∫ x in B0, (q0 : Euc 2 → ℝ) x = volume.real B0 := by
      rw [integral_congr_ae hq_B0, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hB0_pos : 0 < volume.real B0 :=
      ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
    linarith
  have hq0_mem : q0 ∈ l2VanishingOnSubmodule Ω Δ := by
    rw [mem_l2VanishingOnSubmodule_iff_of_subset hΔ_sub]
    filter_upwards [ae_mono (Measure.restrict_mono hΔ_sub le_rfl)
        (indicatorConstLp_coeFn : (q0 : Euc 2 → ℝ) =ᵐ[_] _),
      ae_restrict_mem hΔ_open.measurableSet] with x hx1 hxΔ
    refine hx1.trans (Set.indicator_of_notMem (fun hxB0 ↦ hxΔ.2 ?_) _)
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hxB0)
  have hq0_neq : essSupp Ω q0 ≠ closure ((Ω : Set (Euc 2)) \ Δ) := by
    let z : Euc 2 := EuclideanSpace.single 0 (3 / 8 : ℝ)
    have hz_norm : ‖z‖ = 3 / 8 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    have hz_in : z ∈ closure ((Ω : Set (Euc 2)) \ Δ) := by
      refine subset_closure ?_
      rw [hdiff_eq, Metric.mem_closedBall, dist_zero_right, hz_norm]
      norm_num
    let B : Set (Euc 2) := Metric.ball z (1 / 8)
    have hB_sub : B ⊆ (Ω : Set (Euc 2)) := fun y hy ↦ by
      rw [Opens.coe_mk, Metric.mem_ball, dist_zero_right]
      have hdy := Metric.mem_ball.mp hy
      have htr : ‖y‖ ≤ dist y z + ‖z‖ := by
        simpa [dist_zero_right] using dist_triangle y z 0
      linarith
    have hB_disj : Disjoint B B0 := by
      rw [Set.disjoint_left]
      intro y hy hy0
      have hdy := Metric.mem_ball.mp hy
      rw [Metric.mem_ball, dist_zero_right] at hy0
      have htr : dist z 0 ≤ dist z y + ‖y‖ := by
        simpa [dist_zero_right] using dist_triangle z y 0
      rw [dist_zero_right, hz_norm, dist_comm z y] at htr
      linarith
    have hq0_B : (q0 : Euc 2 → ℝ) =ᵐ[volume.restrict B] 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono hB_sub le_rfl)
          (indicatorConstLp_coeFn : (q0 : Euc 2 → ℝ) =ᵐ[_] _),
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy1 hyB
      exact hy1.trans (Set.indicator_of_notMem (Set.disjoint_left.mp hB_disj hyB) _)
    have hz_notin : z ∉ essSupp Ω q0 := by
      rw [essSupp_def]
      intro hcl
      have hB_in : B ∈ {B : Set (Euc 2) | ∃ (x : Euc 2) (r : ℝ), 0 < r ∧ B = Metric.ball x r ∧
          B ⊆ (Ω : Set (Euc 2)) ∧ (q0 : Euc 2 → ℝ) =ᵐ[volume.restrict B] 0} :=
        ⟨z, 1 / 8, by norm_num, rfl, hB_sub, hq0_B⟩
      obtain ⟨y, hy_diff, hy_dist⟩ := Metric.mem_closure_iff.mp hcl (1 / 8) (by norm_num)
      rw [dist_comm] at hy_dist
      exact hy_diff.2 (Set.mem_sUnion.mpr ⟨B, hB_in, Metric.mem_ball.mpr hy_dist⟩)
    exact fun heq ↦ hz_notin (heq ▸ hz_in)
  exact ⟨hΔ_open, hΔ_sub, hΔ_pos, hdiff_pos, ⟨h0_mem, h0_neq⟩, ⟨q0, hq0_ne, hq0_mem, hq0_neq⟩⟩

end ConstantsAndWitnesses

end Papers.arxiv_2407_15971

end

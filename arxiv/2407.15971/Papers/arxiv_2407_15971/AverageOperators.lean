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

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2407_15971.PressureSpaces

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Projection and Average-Subtracting Operators on $L^2_\Delta(\Omega)$

Formalization of the operators $P : L^2(\Omega) \to L^2_\Delta(\Omega)$,
$M : L^2_\Delta(\Omega) \to L^2(\Omega)$, and $T : L^2_\Delta(\Omega) \to L^2_0(\Omega)$, their
continuity, injectivity for $|\Delta| > 0$ (and failure when $|\Omega \cap \Delta| = 0$), and
the Hilbert-space adjoint identity $T^* = P|_{L^2_0(\Omega)}$ from Section 3.2 of
Tominec--Ahlkrona--Braack (`arXiv:2407.15971`).

## Main declarations

* `Papers.«arxiv-2407.15971».projVanishingOnL`,
  `Papers.«arxiv-2407.15971».projVanishingOnFromZeroMeanL`: the orthogonal projection
  $P : L^2(\Omega) \to L^2_\Delta(\Omega)$ and its restriction to $L^2_0(\Omega)$.
* `Papers.«arxiv-2407.15971».avgRealL`, `Papers.«arxiv-2407.15971».avgMapL`,
  `Papers.«arxiv-2407.15971».avgVanishingOnL`: the scalar average functional and constant-average
  map $M$ on finite-measure domains.
* `Papers.«arxiv-2407.15971».subAvgOpL`: the average-subtracting operator
  $T : L^2_\Delta(\Omega) \to L^2_0(\Omega)$ given by $Tq = q - Mq$, together with its continuity
  (`norm_subAvgOpL_le`), injectivity (`subAvgOpL_injective`), sharpness when
  $|\Omega \cap \Delta| = 0$ (`not_subAvgOpL_injective_of_measure_zero`), and adjoint
  (`adjoint_subAvgOpL_eq`).

## Source correspondence

* Section 3.2 (`\label{section:operators_P_and_T}`, `\label{definition:operator_P}`,
  `\label{eq:operator_P}`, `\label{eq:operator_M}`, `\label{eq:operator_T}`):
  `projVanishingOnL`, `projVanishingOnFromZeroMeanL`, `avgRealL`, `avgMapL`, `avgVanishingOnL`,
  `subAvgOpL`.
* Lemma (`\label{lemma:T_continuous}`): `subAvgOpL`, `norm_subAvgOpL_le`, `subAvgOpL_injective`,
  `not_subAvgOpL_injective_of_measure_zero`, `adjoint_subAvgOpL_eq`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti.PDE MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Projection $P : L^2(\Omega) \to L^2_\Delta(\Omega)$ and $P|_{L^2_0(\Omega)}$ -/

section ProjectionOperator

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

private lemma norm_restrictDiffL_le (Ω : Opens (Euc d)) (Δ : Set (Euc d))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) : ‖restrictDiffL Ω Δ q‖ ≤ ‖q‖ := by
  have hle : ‖restrictDiffL Ω Δ‖ ≤ 1 := by
    rw [restrictDiffL]
    simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using Measure.restrict_mono Set.sdiff_subset le_rfl)
  exact ((restrictDiffL Ω Δ).le_opNorm q).trans
    ((mul_le_mul_of_nonneg_right hle (norm_nonneg q)).trans_eq (one_mul _))

private lemma ae_restrict_of_measureReal_eq_zero {Ω : Opens (Euc d)}
    (hfin : volume (Ω : Set (Euc d)) < ⊤) (hvol : volume.real (Ω : Set (Euc d)) = 0)
    {p : Euc d → Prop} : ∀ᵐ x ∂volume.restrict (Ω : Set (Euc d)), p x := by
  have hq0 : volume (Ω : Set (Euc d)) = 0 := by
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin.ne] at hvol
  exact ae_iff.mpr (measure_mono_null (Set.subset_univ _) (by rwa [Measure.restrict_apply_univ]))

private lemma ae_restrict_omega_of_diff_and_inter {Ω : Opens (Euc d)} (Δ : Set (Euc d))
    {f g : Euc d → ℝ}
    (hdiff : f =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] g)
    (hinter : f =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] g) :
    f =ᵐ[volume.restrict (Ω : Set (Euc d))] g := by
  have hpart : volume.restrict (Ω : Set (Euc d)) =
      volume.restrict (((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ)) :=
    congrArg volume.restrict (Set.sdiff_union_inter _ _).symm
  rw [hpart]; dsimp only [Filter.EventuallyEq]; rw [ae_restrict_union_iff]; exact ⟨hdiff, hinter⟩

/-- The projection operator $P : L^2(\Omega) \to L^2_\Delta(\Omega)$ obtained by restricting to
$\Omega \setminus \Delta$ and extending by zero onto $\Omega \cap \Delta$. -/
def projVanishingOnL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ : MeasurableSet Δ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      l2VanishingOnSubmodule Ω Δ :=
  (l2VanishingOnEquivL2Diff Ω hΔ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (restrictDiffL Ω Δ)

/-- Definitional expansion of `projVanishingOnL`. -/
theorem projVanishingOnL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ : MeasurableSet Δ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    projVanishingOnL Ω Δ hΔ q =
      (l2VanishingOnEquivL2Diff Ω hΔ).symm
        (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top (by
          simpa only [one_smul] using Measure.restrict_mono Set.sdiff_subset le_rfl) q) := by rfl

/-- Almost everywhere on `Ω \ Δ`, `projVanishingOnL Ω Δ hΔ q` agrees with `q`. -/
theorem projVanishingOnL_coe_ae_diff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((projVanishingOnL Ω Δ hΔ q).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)]
      (q : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hcoe :
      (((projVanishingOnL Ω Δ hΔ q).1 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
        Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)]
        ((TauCeti.extendByZeroLpₗᵢ ℝ volume (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
          Set.sdiff_subset
          (restrictDiffL Ω Δ q) : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) : Euc d → ℝ) :=
    Filter.EventuallyEq.of_eq <| congrArg (fun f : Lp ℝ 2 _ ↦ (f : Euc d → ℝ)) <|
      coe_l2VanishingOnEquivL2Diff_symm_apply Ω hΔ (restrictDiffL Ω Δ q)
  exact Filter.EventuallyEq.trans hcoe
    (Filter.EventuallyEq.trans
      (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ (Ω.isOpen.measurableSet.diff hΔ).nullMeasurableSet
        Set.sdiff_subset (restrictDiffL Ω Δ q))
      (restrictDiffL_ae Ω Δ q))

/-- Almost everywhere on `Ω ∩ Δ`, `projVanishingOnL Ω Δ hΔ q` vanishes. -/
theorem projVanishingOnL_coe_ae_inter (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((projVanishingOnL Ω Δ hΔ q).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] 0 :=
  mem_l2VanishingOnSubmodule_iff.mp (projVanishingOnL Ω Δ hΔ q).property

/-- Almost everywhere on `Ω`, `projVanishingOnL Ω Δ hΔ q` equals `(Ω \ Δ).indicator q`. -/
theorem projVanishingOnL_coe_ae_indicator (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((projVanishingOnL Ω Δ hΔ q).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ).indicator
        (q : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ae_restrict_omega_of_diff_and_inter Δ ?_ ?_
  · filter_upwards [projVanishingOnL_coe_ae_diff Ω hΔ q,
      ae_restrict_mem (Ω.isOpen.measurableSet.diff hΔ)] with x hx hmem
    rw [hx, Set.indicator_of_mem hmem]
  · filter_upwards [projVanishingOnL_coe_ae_inter Ω hΔ q,
      ae_restrict_mem (Ω.isOpen.measurableSet.inter hΔ)] with x hx hmem
    have hnot : x ∉ (Ω : Set (Euc d)) \ Δ := fun hdiff ↦ hdiff.2 hmem.2
    rw [hx, Pi.zero_apply, Set.indicator_of_notMem hnot]

/-- `projVanishingOnL` does not increase the `L²` norm. -/
theorem norm_projVanishingOnL_apply_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖projVanishingOnL Ω Δ hΔ q‖ ≤ ‖q‖ := by
  change ‖(l2VanishingOnEquivL2Diff Ω hΔ).symm (restrictDiffL Ω Δ q)‖ ≤ ‖q‖
  rw [LinearIsometryEquiv.norm_map]; exact norm_restrictDiffL_le Ω Δ q

/-- Operator norm bound `‖projVanishingOnL Ω Δ hΔ‖ ≤ 1`. -/
theorem norm_projVanishingOnL_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) :
    ‖projVanishingOnL Ω Δ hΔ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    simpa only [one_mul] using norm_projVanishingOnL_apply_le Ω hΔ q

@[simp, grind =]
theorem projVanishingOnL_coe_self (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : l2VanishingOnSubmodule Ω Δ) :
    projVanishingOnL Ω Δ hΔ q.1 = q := by
  rw [projVanishingOnL_def, ← l2VanishingOnEquivL2Diff_def Ω hΔ q,
    LinearIsometryEquiv.symm_apply_apply]

/-- As an operator into `L²(Ω)`, `projVanishingOnL Ω Δ hΔ` coincides with the Hilbert-space
orthogonal projection onto the closed subspace `l2VanishingOnSubmodule Ω Δ`. -/
theorem projVanishingOnL_coe_eq_starProjection (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (projVanishingOnL Ω Δ hΔ q).1 = (l2VanishingOnSubmodule Ω Δ).starProjection q := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (projVanishingOnL Ω Δ hΔ q).property fun w hw ↦ ?_
  rw [L2.inner_def]
  have hzero :
      (fun x ↦ inner ℝ ((q - (projVanishingOnL Ω Δ hΔ q).1 : Lp ℝ 2 _) x)
        ((w : Euc d → ℝ) x)) =ᵐ[volume.restrict (Ω : Set (Euc d))] 0 := by
    refine ae_restrict_omega_of_diff_and_inter Δ ?_ ?_
    · filter_upwards [ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)
          (Lp.coeFn_sub q (projVanishingOnL Ω Δ hΔ q).1),
        projVanishingOnL_coe_ae_diff Ω hΔ q] with x hxsub hxdiff
      simp only [Pi.zero_apply, hxsub, Pi.sub_apply, hxdiff, sub_self, inner_zero_left]
    · filter_upwards [mem_l2VanishingOnSubmodule_iff.mp hw] with x hwx
      simp only [Pi.zero_apply, hwx, inner_zero_right]
  rw [integral_congr_ae hzero]; simp only [Pi.zero_apply, integral_zero]

/-- Restriction of the vanishing-band projection $P$ to $L^2_0(\Omega) \to L^2_\Delta(\Omega)$. -/
def projVanishingOnFromZeroMeanL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ : MeasurableSet Δ) :
    l2ZeroMeanSubmodule Ω →L[ℝ] l2VanishingOnSubmodule Ω Δ :=
  (projVanishingOnL Ω Δ hΔ).comp (l2ZeroMeanSubmodule Ω).subtypeL

/-- Definitional unfolding of `projVanishingOnFromZeroMeanL`. -/
theorem projVanishingOnFromZeroMeanL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ : MeasurableSet Δ) :
    projVanishingOnFromZeroMeanL Ω Δ hΔ =
      (projVanishingOnL Ω Δ hΔ).comp (l2ZeroMeanSubmodule Ω).subtypeL := by rfl

@[simp, grind =]
theorem projVanishingOnFromZeroMeanL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ : MeasurableSet Δ) (q : l2ZeroMeanSubmodule Ω) :
    projVanishingOnFromZeroMeanL Ω Δ hΔ q = projVanishingOnL Ω Δ hΔ q.1 := by rfl

end ProjectionOperator

/-! ### 2. Average Map $M$ and Average-Subtracting Operator $T$ -/

section AverageAndSubtract

variable {d : ℕ}

private lemma norm_lpConst_sq (Ω : Opens (Euc d))
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] (c : ℝ) :
    ‖Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c‖ ^ 2 =
      c ^ 2 * volume.real (Ω : Set (Euc d)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ inner ℝ
        ((Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c : Euc d → ℝ) x)
        ((Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c : Euc d → ℝ) x)) =ᵐ[
      volume.restrict (Ω : Set (Euc d))] fun _ ↦ c ^ 2 := by
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) c] with x hx
    rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, ← sq]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
    mul_comm]

/-- Scalar domain average functional $q \mapsto |\Omega|^{-1} \int_\Omega q\,dx$ on $L^2(\Omega)$
for a finite-volume open domain $\Omega$ (returning `0` when $|\Omega| = 0$). -/
def avgRealL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  (volume.real (Ω : Set (Euc d)))⁻¹ •
    innerSL ℝ (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ))

/-- Definitional unfolding of `avgRealL`. -/
theorem avgRealL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    avgRealL Ω hfin =
      let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hfin⟩
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ •
        innerSL ℝ
          (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem avgRealL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    avgRealL Ω hfin q =
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (q : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  rw [avgRealL_def]; dsimp only
  rw [smul_apply, innerSL_apply_apply, smul_eq_mul, L2.inner_def]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ)] with x hx
  rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]

/-- Cauchy--Schwarz bound for the average functional:
$|M q| \sqrt{|\Omega|} \le \|q\|_{L^2(\Omega)}$. -/
theorem abs_avgRealL_mul_sqrt_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    |avgRealL Ω hfin q| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ‖q‖ := by
  by_cases hvol : volume.real (Ω : Set (Euc d)) = 0
  · simp [hvol]
  · have hpos : 0 < volume.real (Ω : Set (Euc d)) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol)
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
    let oneLp := Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ)
    have hcs : |∫ x in (Ω : Set (Euc d)), (q : Euc d → ℝ) x| ≤
        Real.sqrt (volume.real (Ω : Set (Euc d))) * ‖q‖ := by
      have hinner : ⟪oneLp, q⟫_ℝ = ∫ x in (Ω : Set (Euc d)), (q : Euc d → ℝ) x := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ)] with x hx
        rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
      have hone : ‖oneLp‖ = Real.sqrt (volume.real (Ω : Set (Euc d))) := by
        simpa only [oneLp, Real.sqrt_sq (norm_nonneg _), one_pow, one_mul] using
          congrArg Real.sqrt (norm_lpConst_sq Ω 1)
      simpa only [hinner, hone, Real.norm_eq_abs] using abs_real_inner_le_norm oneLp q
    rw [avgRealL_apply, abs_mul, abs_inv, abs_of_pos hpos]
    calc (volume.real (Ω : Set (Euc d)))⁻¹ * |∫ x in (Ω : Set (Euc d)), (q : Euc d → ℝ) x| *
          Real.sqrt (volume.real (Ω : Set (Euc d)))
        ≤ (volume.real (Ω : Set (Euc d)))⁻¹ *
            (Real.sqrt (volume.real (Ω : Set (Euc d))) * ‖q‖) *
            Real.sqrt (volume.real (Ω : Set (Euc d))) := by gcongr
      _ = ((Real.sqrt (volume.real (Ω : Set (Euc d))) *
            Real.sqrt (volume.real (Ω : Set (Euc d)))) *
            (volume.real (Ω : Set (Euc d)))⁻¹) * ‖q‖ := by ring
      _ = ‖q‖ := by rw [Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hvol, one_mul]

/-- The average operator $M : L^2(\Omega) \to L^2(\Omega)$ sending $q$ to the constant function
$|\Omega|^{-1} \int_\Omega q\,dx$. -/
def avgMapL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  (Lp.constL 2 (volume.restrict (Ω : Set (Euc d))) ℝ).comp (avgRealL Ω hfin)

/-- Definitional unfolding of `avgMapL`. -/
theorem avgMapL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    avgMapL Ω hfin =
      let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hfin⟩
      (Lp.constL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ℝ).comp
        (avgRealL Ω hfin) := by rfl

/-- Almost everywhere on `Ω`, `avgMapL Ω hfin q` equals the constant `avgRealL Ω hfin q`. -/
theorem avgMapL_apply_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (avgMapL Ω hfin q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ avgRealL Ω hfin q := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  rw [avgMapL_def]; dsimp only; rw [ContinuousLinearMap.comp_apply, Lp.constL_apply]
  exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) (avgRealL Ω hfin q)

/-- Exact squared $L^2(\Omega)$ norm of the constant average function $Mq$. -/
theorem norm_avgMapL_apply_sq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖avgMapL Ω hfin q‖ ^ 2 =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * (avgRealL Ω hfin q) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  rw [avgMapL_def]; dsimp only
  rw [ContinuousLinearMap.comp_apply, Lp.constL_apply, norm_lpConst_sq Ω, mul_comm]

/-- `avgMapL` does not increase the `L²` norm. -/
theorem norm_avgMapL_apply_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖avgMapL Ω hfin q‖ ≤ ‖q‖ := by
  have hsq : ‖avgMapL Ω hfin q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [norm_avgMapL_apply_sq,
      ← Real.sq_sqrt (measureReal_nonneg : 0 ≤ volume.real (Ω : Set (Euc d))), mul_comm]
    simpa only [mul_pow, sq_abs] using
      pow_le_pow_left₀ (by positivity) (abs_avgRealL_mul_sqrt_le Ω hfin q) 2
  exact le_of_sq_le_sq hsq (norm_nonneg q)

/-- Operator norm bound `‖avgMapL Ω hfin‖ ≤ 1`. -/
theorem norm_avgMapL_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    ‖avgMapL Ω hfin‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    simpa only [one_mul] using norm_avgMapL_apply_le Ω hfin q

/-- The average operator $M$ restricted to $L^2_\Delta(\Omega) \to L^2(\Omega)$. -/
def avgVanishingOnL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    l2VanishingOnSubmodule Ω Δ →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (avgMapL Ω hfin).comp (l2VanishingOnSubmodule Ω Δ).subtypeL

/-- Definitional unfolding of `avgVanishingOnL`. -/
theorem avgVanishingOnL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    avgVanishingOnL Ω hfin Δ =
      (avgMapL Ω hfin).comp (l2VanishingOnSubmodule Ω Δ).subtypeL := by rfl

@[simp, grind =]
theorem avgVanishingOnL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (q : l2VanishingOnSubmodule Ω Δ) :
    avgVanishingOnL Ω hfin Δ q = avgMapL Ω hfin q.1 := by rfl

/-- `avgVanishingOnL` does not increase the `L²` norm. -/
theorem norm_avgVanishingOnL_apply_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (q : l2VanishingOnSubmodule Ω Δ) :
    ‖avgVanishingOnL Ω hfin Δ q‖ ≤ ‖q‖ :=
  norm_avgMapL_apply_le Ω hfin q.1

private lemma sub_avgMapL_coe_ae (Ω : Opens (Euc d)) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
    ((q - avgMapL Ω hfin q : Lp ℝ 2 _) : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))]
      fun x ↦ (q : Euc d → ℝ) x - avgRealL Ω hfin q := by
  filter_upwards [Lp.coeFn_sub q (avgMapL Ω hfin q), avgMapL_apply_ae Ω hfin q] with x h1 h2
  rw [h1, Pi.sub_apply, h2]

/-- The fluctuation $q - M q$ is $L^2(\Omega)$-orthogonal to the constant average $M q$. -/
theorem inner_sub_avgMapL_avgMapL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪q - avgMapL Ω hfin q, avgMapL Ω hfin q⟫_ℝ = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  rw [L2.inner_def]
  have hae : (fun x ↦ inner ℝ ((q - avgMapL Ω hfin q : Lp ℝ 2 _) x)
        ((avgMapL Ω hfin q : Lp ℝ 2 _) x)) =ᵐ[volume.restrict (Ω : Set (Euc d))]
      fun x ↦ avgRealL Ω hfin q * ((q : Euc d → ℝ) x - avgRealL Ω hfin q) := by
    filter_upwards [avgMapL_apply_ae Ω hfin q, sub_avgMapL_coe_ae Ω hfin q] with x havg hsub
    rw [hsub, havg, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub ((Lp.memLp q).integrable one_le_two) (integrable_const _),
    setIntegral_const, smul_eq_mul, mul_comm]
  by_cases hvol : volume.real (Ω : Set (Euc d)) = 0
  · simp [avgRealL_apply, hvol]
  · rw [avgRealL_apply]; field_simp [hvol]; ring

/-- Subtracting its domain average sends any $q \in L^2(\Omega)$ into $L^2_0(\Omega)$. -/
theorem sub_avgMapL_mem_l2ZeroMeanSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    q - avgMapL Ω hfin q ∈ l2ZeroMeanSubmodule Ω := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin,
    integral_congr_ae (sub_avgMapL_coe_ae Ω hfin q),
    integral_sub ((Lp.memLp q).integrable one_le_two) (integrable_const _),
    setIntegral_const, smul_eq_mul, mul_comm]
  by_cases hvol : volume.real (Ω : Set (Euc d)) = 0
  · rw [integral_eq_zero_of_ae (ae_restrict_of_measureReal_eq_zero hfin hvol),
      avgRealL_apply, hvol]; simp
  · rw [avgRealL_apply]; field_simp [hvol]; ring

private lemma norm_sub_avgMapL_sq (Ω : Opens (Euc d)) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) :
    ‖q - avgMapL Ω hfin q‖ ^ 2 =
      ‖q‖ ^ 2 - volume.real (Ω : Set (Euc d)) * (avgRealL Ω hfin q) ^ 2 := by
  have hpyth := norm_add_sq_real (q - avgMapL Ω hfin q) (avgMapL Ω hfin q)
  rw [sub_add_cancel, inner_sub_avgMapL_avgMapL Ω hfin q, mul_zero, add_zero,
    norm_avgMapL_apply_sq] at hpyth
  linarith

private lemma norm_subAvgOpL_bound (Ω : Opens (Euc d)) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    (Δ : Set (Euc d)) (q : l2VanishingOnSubmodule Ω Δ) :
    ‖(⟨q.1 - avgVanishingOnL Ω hfin Δ q,
      sub_avgMapL_mem_l2ZeroMeanSubmodule Ω hfin q.1⟩ : l2ZeroMeanSubmodule Ω)‖ ≤ 1 * ‖q‖ := by
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg q)
  change ‖q.1 - avgMapL Ω hfin q.1‖ ^ 2 ≤ ‖q‖ ^ 2
  rw [norm_sub_avgMapL_sq Ω hfin q.1, Submodule.norm_coe]
  exact sub_le_self _ (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- The average-subtracting operator $T : L^2_\Delta(\Omega) \to L^2_0(\Omega)$ defined by
$Tq = q - Mq$. -/
def subAvgOpL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    l2VanishingOnSubmodule Ω Δ →L[ℝ] l2ZeroMeanSubmodule Ω :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ ⟨q.1 - avgVanishingOnL Ω hfin Δ q,
        sub_avgMapL_mem_l2ZeroMeanSubmodule Ω hfin q.1⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, avgVanishingOnL_apply, map_add]; abel
      map_smul' := fun c q ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, SetLike.val_smul, avgVanishingOnL_apply, map_smul,
          smul_sub] }
    1 (norm_subAvgOpL_bound Ω hfin Δ)

/-- Definitional unfolding of `subAvgOpL`. -/
theorem subAvgOpL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (q : l2VanishingOnSubmodule Ω Δ) :
    (subAvgOpL Ω hfin Δ q : l2ZeroMeanSubmodule Ω) =
      ⟨q.1 - avgVanishingOnL Ω hfin Δ q,
        (avgVanishingOnL_apply Ω hfin Δ q).symm ▸
          sub_avgMapL_mem_l2ZeroMeanSubmodule Ω hfin q.1⟩ := by rfl

@[simp, grind =]
theorem coe_subAvgOpL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (q : l2VanishingOnSubmodule Ω Δ) :
    (subAvgOpL Ω hfin Δ q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      q.1 - avgVanishingOnL Ω hfin Δ q := by rfl

end AverageAndSubtract

/-! ### 3. Continuity, Injectivity, and Adjoint of $T$ -/

section LemmaTProperties

variable {d : ℕ}

/-- Norm-squared decomposition
$\|Tf\|_{L^2(\Omega)}^2 = \|f\|_{L^2(\Omega)}^2 - |\Omega| |Mf|^2$. -/
theorem norm_subAvgOpL_sq_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (f : l2VanishingOnSubmodule Ω Δ) :
    ‖subAvgOpL Ω hfin Δ f‖ ^ 2 =
      ‖f‖ ^ 2 -
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * (avgRealL Ω hfin f.1) ^ 2 := by
  rw [← Submodule.norm_coe (subAvgOpL Ω hfin Δ f), coe_subAvgOpL_apply, avgVanishingOnL_apply,
    norm_sub_avgMapL_sq, Submodule.norm_coe]

/-- `subAvgOpL` is norm non-increasing: `‖T f‖ ≤ ‖f‖`. -/
theorem norm_subAvgOpL_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (f : l2VanishingOnSubmodule Ω Δ) :
    ‖subAvgOpL Ω hfin Δ f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f); rw [norm_subAvgOpL_sq_eq]
  exact sub_le_self _ (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- Operator norm bound `‖subAvgOpL Ω hfin Δ‖ ≤ 1`. -/
theorem opNorm_subAvgOpL_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    ‖subAvgOpL Ω hfin Δ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_subAvgOpL_le Ω hfin Δ f

/-- Whenever `Δ ⊆ Ω` has positive measure (`0 < volume Δ`),
`subAvgOpL Ω hfin Δ : L^2_Δ(Ω) → L^2_0(Ω)` is injective. -/
theorem subAvgOpL_injective (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΔ_pos : 0 < volume Δ) :
    Function.Injective (subAvgOpL Ω hfin Δ) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hcoe : q.1 = avgMapL Ω hfin q.1 := by
    simpa only [coe_subAvgOpL_apply, Submodule.coe_zero, sub_eq_zero, avgVanishingOnL_apply]
      using congrArg Subtype.val hq
  have hconst_eq : avgMapL Ω hfin q.1 =
      Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (avgRealL Ω hfin q.1) := by
    rw [avgMapL_def]; rfl
  have hmem : Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (avgRealL Ω hfin q.1) ∈
      l2VanishingOnSubmodule Ω Δ := by rw [← hconst_eq, ← hcoe]; exact q.property
  have hzero := eq_zero_of_const_mem_l2VanishingOn hfin hΔ_sub hΔ_pos (avgRealL Ω hfin q.1) hmem
  exact Subtype.ext (by rw [hcoe, hconst_eq, hzero, map_zero, Submodule.coe_zero])

/-- Sharpness of the positive-measure condition on `Δ`: on any open set `Ω` of positive finite
volume, if `volume (Ω ∩ Δ) = 0`, then `subAvgOpL Ω hfin Δ` is not injective (the nonzero constant
function `1` belongs to `l2VanishingOnSubmodule Ω Δ` and maps to `0`). -/
theorem not_subAvgOpL_injective_of_measure_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hpos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Δ : Set (EuclideanSpace ℝ (Fin d)))
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ) = 0) :
    ¬ Function.Injective (subAvgOpL Ω hfin Δ) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  let oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) := Lp.const 2 _ (1 : ℝ)
  have hmem : oneLp ∈ l2VanishingOnSubmodule Ω Δ := by
    rw [mem_l2VanishingOnSubmodule_iff, Measure.restrict_eq_zero.mpr hnull, ae_zero]
    exact Filter.eventually_bot
  let q₁ : l2VanishingOnSubmodule Ω Δ := ⟨oneLp, hmem⟩
  have hvol_pos : 0 < volume.real (Ω : Set (Euc d)) := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg (fun x : l2VanishingOnSubmodule Ω Δ ↦ ‖x‖ ^ 2) h0
    simp only [norm_zero, zero_pow two_ne_zero, ← Submodule.norm_coe] at hnorm
    change ‖oneLp‖ ^ 2 = 0 at hnorm
    rw [norm_lpConst_sq Ω 1, one_pow, one_mul] at hnorm; exact hvol_pos.ne' hnorm
  have havg1 : avgRealL Ω hfin oneLp = 1 := by
    rw [avgRealL_apply, integral_congr_ae (Lp.coeFn_const 2 _ (1 : ℝ))]
    simp only [Function.const_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hvol_pos.ne'
  have hmap1 : avgMapL Ω hfin oneLp = oneLp := by
    rw [avgMapL_def]; dsimp only; rw [ContinuousLinearMap.comp_apply, havg1, Lp.constL_apply]
  have hT0 : subAvgOpL Ω hfin Δ q₁ = 0 := Subtype.ext <| by
    rw [coe_subAvgOpL_apply, avgVanishingOnL_apply, hmap1, sub_self, Submodule.coe_zero]
  exact fun hinj ↦ hq₁_ne (hinj (hT0.trans (map_zero (subAvgOpL Ω hfin Δ)).symm))

/-- The Hilbert-space adjoint of `subAvgOpL Ω hfin Δ : L^2_Δ(Ω) → L^2_0(Ω)` is
`projVanishingOnFromZeroMeanL Ω Δ hΔ`. -/
theorem adjoint_subAvgOpL_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) :
    let : CompleteSpace (l2ZeroMeanSubmodule Ω) := completeSpace_l2ZeroMeanSubmodule hfin
    ContinuousLinearMap.adjoint (subAvgOpL Ω hfin Δ) = projVanishingOnFromZeroMeanL Ω Δ hΔ := by
  dsimp only
  have : CompleteSpace (l2ZeroMeanSubmodule Ω) := completeSpace_l2ZeroMeanSubmodule hfin
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hmean0 : ∫ x in (Ω : Set (Euc d)), (f.1 : Euc d → ℝ) x = 0 :=
    (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin f.1).mp f.property
  have hinner_avg : ⟪f.1, avgMapL Ω hfin g.1⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((f.1 : Euc d → ℝ) x) ((avgMapL Ω hfin g.1 : Lp ℝ 2 _) x)) =ᵐ[
        volume.restrict (Ω : Set (Euc d))]
        fun x ↦ avgRealL Ω hfin g.1 * (f.1 : Euc d → ℝ) x := by
      filter_upwards [avgMapL_apply_ae Ω hfin g.1] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hae, integral_const_mul, hmean0, mul_zero]
  have hrhs : ⟪f, subAvgOpL Ω hfin Δ g⟫_ℝ = ⟪f.1, g.1⟫_ℝ := by
    change ⟪f.1, (subAvgOpL Ω hfin Δ g).1⟫_ℝ = ⟪f.1, g.1⟫_ℝ
    rw [coe_subAvgOpL_apply, avgVanishingOnL_apply, inner_sub_right, hinner_avg, sub_zero]
  have hlhs : ⟪projVanishingOnFromZeroMeanL Ω Δ hΔ f, g⟫_ℝ = ⟪f.1, g.1⟫_ℝ := by
    change ⟪(projVanishingOnL Ω Δ hΔ f.1).1, g.1⟫_ℝ = ⟪f.1, g.1⟫_ℝ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae (ae_restrict_omega_of_diff_and_inter Δ ?_ ?_)
    · filter_upwards [projVanishingOnL_coe_ae_diff Ω hΔ f.1] with x hx; rw [hx]
    · filter_upwards [mem_l2VanishingOnSubmodule_iff.mp g.property] with x hx; simp [hx]
  exact hlhs.trans hrhs.symm

end LemmaTProperties

end Papers.arxiv_2407_15971

end

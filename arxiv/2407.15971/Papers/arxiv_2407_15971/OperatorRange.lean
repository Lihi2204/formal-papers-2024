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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2407_15971.AverageOperators
public import Papers.arxiv_2407_15971.PressureSpaces

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nullspace of $P$, Range of $T$, and Lower Bound $C_\Delta$

Nullspace and orthogonal complement of $P|_{L^2_0(\Omega)}$, range $R(T) = N(P)^\perp$, closedness
of $R(T)$, lower bound $\sqrt{|\Delta|/|\Omega|}\,\|f\|_{L^2(\Omega)} \le \|Tf\|_{L^2(\Omega)}$,
and erratum counterexample from Section 3.2 of Tominec--Ahlkrona--Braack (`arXiv:2407.15971`).

## Main declarations

* `Papers.«arxiv-2407.15971».mem_ker_projVanishingOnFromZeroMeanL_iff`,
  `Papers.«arxiv-2407.15971».mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff`
  (+ `_of_subset`): $N(P)$ and $N(P)^\perp$ in $L^2_0(\Omega)$.
* `Papers.«arxiv-2407.15971».mem_range_subAvgOpL_iff` (+ `_of_subset`),
  `Papers.«arxiv-2407.15971».range_subAvgOpL_eq_orthogonal_ker`,
  `Papers.«arxiv-2407.15971».isClosed_range_subAvgOpL`: closedness and $R(T) = N(P)^\perp$.
* `Papers.«arxiv-2407.15971».sqrt_div_mul_norm_le_subAvgOpL`,
  `Papers.«arxiv-2407.15971».exists_pos_subAvgOpL_lowerBound`:
  lower bound $(|\Delta|/|\Omega|)^{1/2} > 0$.
* `Papers.«arxiv-2407.15971».not_mean_bound_without_omega_sqrt`: erratum counterexample.

## Source correspondence

* Lemma (`\label{lemma:P_nullspace}`): `mem_ker_projVanishingOnFromZeroMeanL_iff`,
  `mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff` (+ `_of_subset`).
* Lemma (`\label{lemma:T_range_closed}`, `\label{eq:Tinvcontinuous}`): `mem_range_subAvgOpL_iff`
  (+ `_of_subset`), `range_subAvgOpL_eq_orthogonal_ker`, `isClosed_range_subAvgOpL`,
  `sqrt_div_mul_norm_le_subAvgOpL`, `exists_pos_subAvgOpL_lowerBound`.

## Formalization notes

* In `\label{lemma:T_range_closed}`, $|\Omega||Mf| \le (1 - |\Delta|/|\Omega|)^{1/2}\|f\|_2$
  drops $|\Omega|^{1/2}$ and fails for $|\Omega| > 1$ (`not_mean_bound_without_omega_sqrt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti.PDE MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 4. Nullspace of $P$ and Its Orthogonal Complement -/

section LemmaPNullspace

variable {d : ℕ}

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
  rw [show volume.restrict (Ω : Set (Euc d)) = volume.restrict
    (((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ)) from
      congrArg volume.restrict (Set.sdiff_union_inter _ _).symm]
  dsimp only [Filter.EventuallyEq]; rw [ae_restrict_union_iff]; exact ⟨hdiff, hinter⟩

private lemma integrableOn_of_mem_l2 {Ω : Opens (Euc d)} (hfin : volume (Ω : Set (Euc d)) < ⊤)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) {s : Set (Euc d)}
    (hs : s ⊆ (Ω : Set (Euc d))) : IntegrableOn (u : Euc d → ℝ) s volume :=
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  IntegrableOn.mono_set ((Lp.memLp u).integrable one_le_two) hs

private lemma setIntegral_split_diff_inter (Ω : Opens (Euc d)) {Δ : Set (Euc d)}
    (hΔ : MeasurableSet Δ) {f : Euc d → ℝ}
    (hf_diff : IntegrableOn f ((Ω : Set (Euc d)) \ Δ) volume)
    (hf_inter : IntegrableOn f ((Ω : Set (Euc d)) ∩ Δ) volume) :
    ∫ x in (Ω : Set (Euc d)), f x =
      (∫ x in (Ω : Set (Euc d)) \ Δ, f x) + ∫ x in (Ω : Set (Euc d)) ∩ Δ, f x := by
  simpa only [Set.sdiff_union_inter] using setIntegral_union
    (disjoint_sdiff_self_left.mono_right Set.inter_subset_right) (Ω.isOpen.measurableSet.inter hΔ)
    hf_diff hf_inter

private def cutSubConstLp {Ω : Opens (Euc d)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] {s : Set (Euc d)}
    (hs : MeasurableSet s) (g : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) (C : ℝ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) :=
  (((Lp.memLp g).sub (memLp_const C)).indicator hs.nullMeasurableSet).toLp _

private lemma cutSubConstLp_ae {Ω : Opens (Euc d)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] {s : Set (Euc d)}
    (hs : MeasurableSet s) (g : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) (C : ℝ) :
    (cutSubConstLp hs g C : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))]
      s.indicator (fun x ↦ (g : Euc d → ℝ) x - C) :=
  (((Lp.memLp g).sub (memLp_const C)).indicator hs.nullMeasurableSet).coeFn_toLp

private lemma cutSubConstLp_ae_disjoint {Ω : Opens (Euc d)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Euc d)))] {s t : Set (Euc d)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t)
    (ht_sub : t ⊆ (Ω : Set (Euc d))) (g : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) (C : ℝ) :
    (cutSubConstLp hs g C : Euc d → ℝ) =ᵐ[volume.restrict t] 0 := by
  filter_upwards [ae_mono (Measure.restrict_mono ht_sub le_rfl) (cutSubConstLp_ae hs g C),
    ae_restrict_mem ht] with x hx hm
  rw [hx, Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hm), Pi.zero_apply]

private lemma mem_range_subAvgOpL_of_ae_const (Ω : Opens (Euc d))
    (hfin : volume (Ω : Set (Euc d)) < ⊤) {Δ : Set (Euc d)} (hΔ : MeasurableSet Δ)
    {g : l2ZeroMeanSubmodule Ω} (C : ℝ)
    (hgC : (g.1 : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] fun _ ↦ C) :
    g ∈ (subAvgOpL Ω hfin Δ).range := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hS_inter : MeasurableSet ((Ω : Set (Euc d)) ∩ Δ) := Ω.isOpen.measurableSet.inter hΔ
  have hS_diff : MeasurableSet ((Ω : Set (Euc d)) \ Δ) := Ω.isOpen.measurableSet.diff hΔ
  have hdisj : Disjoint ((Ω : Set (Euc d)) \ Δ) ((Ω : Set (Euc d)) ∩ Δ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  let fLp : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) := cutSubConstLp hS_diff g.1 C
  have hf_diff : (fLp : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)]
      fun x ↦ (g.1 : Euc d → ℝ) x - C := by
    filter_upwards [ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)
      (cutSubConstLp_ae hS_diff g.1 C), ae_restrict_mem hS_diff] with x hx hm
    rw [hx, Set.indicator_of_mem hm]
  have hf_inter : (fLp : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] 0 :=
    cutSubConstLp_ae_disjoint hS_diff hS_inter hdisj Set.inter_subset_left g.1 C
  let f₀ : l2VanishingOnSubmodule Ω Δ := ⟨fLp, mem_l2VanishingOnSubmodule_iff.mpr hf_inter⟩
  have hsub_eq : ((subAvgOpL Ω hfin Δ f₀ : l2ZeroMeanSubmodule Ω) :
      Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) = fLp - avgMapL Ω hfin fLp := by
    rw [coe_subAvgOpL_apply, avgVanishingOnL_apply]
  refine ⟨f₀, Subtype.ext (hsub_eq.trans (Lp.ext ?_))⟩
  by_cases hvol : volume.real (Ω : Set (Euc d)) = 0
  · exact ae_restrict_of_measureReal_eq_zero hfin hvol
  · have hf_int : ∫ x in (Ω : Set (Euc d)), (fLp : Euc d → ℝ) x =
        -C * volume.real (Ω : Set (Euc d)) := by
      have hg_sub (s : Set (Euc d)) (hs : s ⊆ (Ω : Set (Euc d))) :
          IntegrableOn (fun x ↦ (g.1 : Euc d → ℝ) x - C) s volume :=
        (integrableOn_of_mem_l2 hfin g.1 hs).sub
          (integrableOn_const (hs := ((measure_mono hs).trans_lt hfin).ne))
      have hg_split := setIntegral_split_diff_inter Ω hΔ
        (hg_sub _ Set.sdiff_subset) (hg_sub _ Set.inter_subset_left)
      have hg_inter0 : ∫ x in (Ω : Set (Euc d)) ∩ Δ, ((g.1 : Euc d → ℝ) x - C) = 0 :=
        integral_eq_zero_of_ae (hgC.mono fun _ hx ↦ sub_eq_zero.mpr hx)
      have hg_sub_int : ∫ x in (Ω : Set (Euc d)), ((g.1 : Euc d → ℝ) x - C) =
          -C * volume.real (Ω : Set (Euc d)) := by
        rw [integral_sub ((Lp.memLp g.1).integrable one_le_two) (integrable_const _),
          (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin g.1).mp g.property, zero_sub,
          setIntegral_const, smul_eq_mul, mul_comm, neg_mul]
      rw [integral_congr_ae (cutSubConstLp_ae hS_diff g.1 C), setIntegral_indicator hS_diff,
        Set.inter_eq_right.mpr Set.sdiff_subset]; linarith
    have havg : avgRealL Ω hfin fLp = -C := by
      rw [avgRealL_apply, hf_int, mul_comm, mul_assoc, mul_inv_cancel₀ hvol, mul_one]
    have hsub_ae : ((fLp - avgMapL Ω hfin fLp : Lp ℝ 2 _) : Euc d → ℝ) =ᵐ[
        volume.restrict (Ω : Set (Euc d))] fun x ↦ (fLp : Euc d → ℝ) x + C := by
      filter_upwards [Lp.coeFn_sub fLp (avgMapL Ω hfin fLp), avgMapL_apply_ae Ω hfin fLp]
        with x h1 h2; rw [h1, Pi.sub_apply, h2, havg, sub_neg_eq_add]
    refine hsub_ae.trans (ae_restrict_omega_of_diff_and_inter Δ ?_ ?_)
    · filter_upwards [hf_diff] with x hx; rw [hx, sub_add_cancel]
    · filter_upwards [hf_inter, hgC] with x hfx hgx; rw [hfx, Pi.zero_apply, zero_add, hgx]

/-- Nullspace characterization of `projVanishingOnFromZeroMeanL`: for $f \in L^2_0(\Omega)$,
$P f = 0$ if and only if $f = 0$ almost everywhere on $\Omega \setminus \Delta$. -/
theorem mem_ker_projVanishingOnFromZeroMeanL_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) (f : l2ZeroMeanSubmodule Ω) :
    f ∈ LinearMap.ker (projVanishingOnFromZeroMeanL Ω Δ hΔ).toLinearMap ↔
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)] 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, projVanishingOnFromZeroMeanL_apply]
  constructor
  · intro hf
    exact (projVanishingOnL_coe_ae_diff Ω hΔ f.1).symm.trans (by
      rw [show (projVanishingOnL Ω Δ hΔ f.1).1 = 0 from congrArg Subtype.val hf]
      exact ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl) (Lp.coeFn_zero ℝ 2 _))
  · intro hdiff; refine Subtype.ext (Lp.ext ?_); rw [Submodule.coe_zero]
    exact (ae_restrict_omega_of_diff_and_inter Δ ((projVanishingOnL_coe_ae_diff Ω hΔ f.1).trans
      hdiff) (projVanishingOnL_coe_ae_inter Ω hΔ f.1)).trans (Lp.coeFn_zero ℝ 2 _).symm

/-- Orthogonal complement of the nullspace of `projVanishingOnFromZeroMeanL`:
$g \in N(P)^\perp$ inside $L^2_0(\Omega)$ if and only if $g$ is almost everywhere constant on
$\Omega \cap \Delta$. -/
theorem mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) (g : l2ZeroMeanSubmodule Ω) :
    g ∈ (LinearMap.ker (projVanishingOnFromZeroMeanL Ω Δ hΔ).toLinearMap)ᗮ ↔
      ∃ C : ℝ, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] fun _ ↦ C := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hS_inter : MeasurableSet ((Ω : Set (Euc d)) ∩ Δ) := Ω.isOpen.measurableSet.inter hΔ
  have hS_diff : MeasurableSet ((Ω : Set (Euc d)) \ Δ) := Ω.isOpen.measurableSet.diff hΔ
  have hdisj : Disjoint ((Ω : Set (Euc d)) ∩ Δ) ((Ω : Set (Euc d)) \ Δ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  constructor
  · intro hg
    by_cases hnull : volume ((Ω : Set (Euc d)) ∩ Δ) = 0
    · exact ⟨0, by rw [Measure.restrict_eq_zero.mpr hnull, ae_zero]; exact Filter.eventually_bot⟩
    · have hpos : 0 < volume.real ((Ω : Set (Euc d)) ∩ Δ) :=
        ENNReal.toReal_pos hnull ((measure_mono Set.inter_subset_left).trans_lt hfin).ne
      let C : ℝ := (volume.real ((Ω : Set (Euc d)) ∩ Δ))⁻¹ *
        ∫ x in (Ω : Set (Euc d)) ∩ Δ, (g.1 : Euc d → ℝ) x
      let wLp : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) := cutSubConstLp hS_inter g.1 C
      have hw_diff : (wLp : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] 0 :=
        cutSubConstLp_ae_disjoint hS_inter hS_diff hdisj Set.sdiff_subset g.1 C
      have hw_inter : (wLp : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)]
          fun x ↦ (g.1 : Euc d → ℝ) x - C := by
        filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
          (cutSubConstLp_ae hS_inter g.1 C), ae_restrict_mem hS_inter] with x hx hm
        rw [hx, Set.indicator_of_mem hm]
      have hint_w : ∫ x in (Ω : Set (Euc d)), (wLp : Euc d → ℝ) x = 0 := by
        rw [integral_congr_ae (cutSubConstLp_ae hS_inter g.1 C), setIntegral_indicator hS_inter,
          Set.inter_eq_right.mpr Set.inter_subset_left,
          integral_sub (integrableOn_of_mem_l2 hfin g.1 Set.inter_subset_left)
            (integrableOn_const (hs := ((measure_mono Set.inter_subset_left).trans_lt hfin).ne)),
          setIntegral_const, smul_eq_mul]
        dsimp only [C]; field_simp [hpos.ne']; ring
      let w₀ : l2ZeroMeanSubmodule Ω :=
        ⟨wLp, (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin wLp).mpr hint_w⟩
      have hw_g : ⟪wLp, g.1⟫_ℝ = 0 := (Submodule.mem_orthogonal _ g).mp hg w₀
        ((mem_ker_projVanishingOnFromZeroMeanL_iff Ω hΔ w₀).mpr hw_diff)
      let cLp : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) := Lp.const 2 _ C
      have hw_c : ⟪wLp, cLp⟫_ℝ = 0 := by
        rw [L2.inner_def, integral_congr_ae (by
          filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) C] with x hx
          rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial]),
          integral_const_mul, hint_w, mul_zero]
      have hw_self : ⟪wLp, wLp⟫_ℝ = ⟪wLp, g.1 - cLp⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae (ae_restrict_omega_of_diff_and_inter Δ ?_ ?_)
        · filter_upwards [hw_diff] with x hx
          rw [hx, Pi.zero_apply, inner_zero_left, inner_zero_left]
        · filter_upwards [hw_inter, ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
              (Lp.coeFn_sub g.1 cLp), ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
              (Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) C)] with x hwx hsub hc
          rw [hwx, hsub, Pi.sub_apply, hc, Function.const_apply]
      have hw0 : wLp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [← real_inner_self_eq_norm_sq, hw_self, inner_sub_right, hw_g, hw_c, sub_zero]))
      exact ⟨C, (hw_inter.symm.trans (by
        rw [hw0]; exact ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
          (Lp.coeFn_zero ℝ 2 _))).mono fun _ hx ↦ sub_eq_zero.mp hx⟩
  · rintro ⟨C, hgC⟩
    rcases mem_range_subAvgOpL_of_ae_const Ω hfin hΔ C hgC with ⟨u, hu⟩
    have : CompleteSpace (l2ZeroMeanSubmodule Ω) := completeSpace_l2ZeroMeanSubmodule hfin
    rw [Submodule.mem_orthogonal]; intro f hf
    rw [← hu, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_subAvgOpL_eq Ω hfin hΔ, show projVanishingOnFromZeroMeanL Ω Δ hΔ f = 0 from hf,
      inner_zero_left]

/-- Subset form of `mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff` when `Δ ⊆ Ω`. -/
theorem mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff_of_subset
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (g : l2ZeroMeanSubmodule Ω) :
    g ∈ (LinearMap.ker (projVanishingOnFromZeroMeanL Ω Δ hΔ).toLinearMap)ᗮ ↔
      ∃ C : ℝ, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Δ] fun _ ↦ C := by
  rw [mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff Ω hfin hΔ g,
    Set.inter_eq_right.mpr hΔ_sub]

end LemmaPNullspace

/-! ### 5. Range of $T$, Closedness, and Lower Bound $C_\Delta$ -/

section RangeAndLowerBound

variable {d : ℕ}

/-- Range characterization of `subAvgOpL`: $g \in R(T)$ inside $L^2_0(\Omega)$ if and only if
$g$ is almost everywhere constant on $\Omega \cap \Delta$. -/
theorem mem_range_subAvgOpL_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) (g : l2ZeroMeanSubmodule Ω) :
    g ∈ (subAvgOpL Ω hfin Δ).range ↔
      ∃ C : ℝ, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)] fun _ ↦ C := by
  constructor
  · rintro ⟨f, rfl⟩; refine ⟨-(avgRealL Ω hfin f.1), ?_⟩
    rw [ContinuousLinearMap.coe_coe, coe_subAvgOpL_apply, avgVanishingOnL_apply]
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        (Lp.coeFn_sub f.1 (avgMapL Ω hfin f.1)),
      ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        (avgMapL_apply_ae Ω hfin f.1), mem_l2VanishingOnSubmodule_iff.mp f.property]
      with x hxsub hxavg hfx
    rw [hxsub, Pi.sub_apply, hxavg, hfx, Pi.zero_apply, zero_sub]
  · rintro ⟨C, hgC⟩; exact mem_range_subAvgOpL_of_ae_const Ω hfin hΔ C hgC

/-- Subset form of `mem_range_subAvgOpL_iff` when `Δ ⊆ Ω`. -/
theorem mem_range_subAvgOpL_iff_of_subset (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (g : l2ZeroMeanSubmodule Ω) :
    g ∈ (subAvgOpL Ω hfin Δ).range ↔
      ∃ C : ℝ, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Δ] fun _ ↦ C := by
  rw [mem_range_subAvgOpL_iff Ω hfin hΔ g, Set.inter_eq_right.mpr hΔ_sub]

/-- The range of `subAvgOpL Ω hfin Δ` coincides with the orthogonal complement of the nullspace
of `projVanishingOnFromZeroMeanL Ω Δ hΔ`. -/
theorem range_subAvgOpL_eq_orthogonal_ker (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) :
    (subAvgOpL Ω hfin Δ).range =
      (LinearMap.ker (projVanishingOnFromZeroMeanL Ω Δ hΔ).toLinearMap)ᗮ :=
  Submodule.ext fun g ↦ (mem_range_subAvgOpL_iff Ω hfin hΔ g).trans
    (mem_orthogonal_ker_projVanishingOnFromZeroMeanL_iff Ω hfin hΔ g).symm

/-- The range of `subAvgOpL Ω hfin Δ` is closed in `l2ZeroMeanSubmodule Ω`. -/
theorem isClosed_range_subAvgOpL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ) :
    IsClosed ((subAvgOpL Ω hfin Δ).range : Set (l2ZeroMeanSubmodule Ω)) := by
  rw [range_subAvgOpL_eq_orthogonal_ker Ω hfin hΔ]; exact Submodule.isClosed_orthogonal _

/-- Lower bound for `subAvgOpL`: for measurable `Δ ⊆ Ω` and every $f \in L^2_\Delta(\Omega)$,
$\sqrt{|\Delta| / |\Omega|} \, \|f\|_{L^2(\Omega)} \le \|Tf\|_{L^2(\Omega)}$. -/
theorem sqrt_div_mul_norm_le_subAvgOpL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (f : l2VanishingOnSubmodule Ω Δ) :
    Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖f‖ ≤
      ‖subAvgOpL Ω hfin Δ f‖ := by
  by_cases hvol : volume.real (Ω : Set (Euc d)) = 0
  · exact (Subtype.ext (Lp.ext (ae_restrict_of_measureReal_eq_zero hfin hvol)) : f = 0) ▸ by simp
  · have hpos : 0 < volume.real (Ω : Set (Euc d)) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol)
    let chi : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) := indicatorConstLp 2
      (Ω.isOpen.measurableSet.diff hΔ) ((Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono Set.sdiff_subset).trans_lt hfin)).ne (1 : ℝ)
    have hint_eq : ∫ x in (Ω : Set (Euc d)), (f.1 : Euc d → ℝ) x = ⟪chi, f.1⟫_ℝ := by
      rw [L2.inner_def]; refine (integral_congr_ae
          (ae_restrict_omega_of_diff_and_inter Δ ?_ ?_)).symm
      · filter_upwards [ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)
            (indicatorConstLp_coeFn : (chi : Euc d → ℝ) =ᵐ[_] _),
          ae_restrict_mem (Ω.isOpen.measurableSet.diff hΔ)] with x hx hmem
        rw [hx, Set.indicator_of_mem hmem, RCLike.inner_apply, conj_trivial, mul_one]
      · filter_upwards [mem_l2VanishingOnSubmodule_iff.mp f.property] with x hfx
        rw [hfx, Pi.zero_apply, inner_zero_right]
    have hchi_norm : ‖chi‖ = Real.sqrt (volume.real ((Ω : Set (Euc d)) \ Δ)) := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
        ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Measure.real_def,
        Measure.restrict_apply (Ω.isOpen.measurableSet.diff hΔ),
        Set.inter_eq_left.mpr Set.sdiff_subset, ← Measure.real_def]
    have hint_sq : (∫ x in (Ω : Set (Euc d)), (f.1 : Euc d → ℝ) x) ^ 2 ≤
        volume.real ((Ω : Set (Euc d)) \ Δ) * ‖f‖ ^ 2 := by
      have hcs : |∫ x in (Ω : Set (Euc d)), (f.1 : Euc d → ℝ) x| ≤
          Real.sqrt (volume.real ((Ω : Set (Euc d)) \ Δ)) * ‖f‖ := by
        rw [hint_eq, ← hchi_norm, ← Submodule.norm_coe f]
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm chi f.1
      simpa only [sq_abs, mul_pow, Real.sq_sqrt measureReal_nonneg] using
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hmeas_diff : volume.real ((Ω : Set (Euc d)) \ Δ) =
        volume.real (Ω : Set (Euc d)) - volume.real Δ := by
      rw [Measure.real_def, Measure.real_def, Measure.real_def, measure_sdiff hΔ_sub
        hΔ.nullMeasurableSet ((measure_mono hΔ_sub).trans_lt hfin).ne,
        ENNReal.toReal_sub_of_le (measure_mono hΔ_sub) hfin.ne]
    have havg_sq : volume.real (Ω : Set (Euc d)) * (avgRealL Ω hfin f.1) ^ 2 ≤
        (volume.real ((Ω : Set (Euc d)) \ Δ) / volume.real (Ω : Set (Euc d))) * ‖f‖ ^ 2 := by
      rw [avgRealL_apply, mul_pow, inv_pow, ← mul_assoc,
        show volume.real (Ω : Set (Euc d)) * (volume.real (Ω : Set (Euc d)) ^ 2)⁻¹ =
          (volume.real (Ω : Set (Euc d)))⁻¹ by field_simp [hpos.ne'],
        div_mul_eq_mul_div, ← inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_left hint_sq (inv_nonneg.mpr hpos.le)
    have hsq_bound : (volume.real Δ / volume.real (Ω : Set (Euc d))) * ‖f‖ ^ 2 ≤
        ‖subAvgOpL Ω hfin Δ f‖ ^ 2 := by
      rw [norm_subAvgOpL_sq_eq]
      have hdiff_div : 1 - volume.real ((Ω : Set (Euc d)) \ Δ) / volume.real (Ω : Set (Euc d)) =
          volume.real Δ / volume.real (Ω : Set (Euc d)) := by
        rw [hmeas_diff]; field_simp [hpos.ne']; ring
      nlinarith [sq_nonneg ‖f‖]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg measureReal_nonneg
      measureReal_nonneg)] using Real.sqrt_le_sqrt hsq_bound

/-- Positive lower bound constant: for any measurable `Δ ⊆ Ω` with positive measure
(`0 < volume Δ`), there exists `C_Δ > 0` satisfying `√(|Δ| / |Ω|) ≤ C_Δ` and
`C_Δ * ‖f‖ ≤ ‖T f‖` for all `f ∈ L²_Δ(Ω)`. -/
theorem exists_pos_subAvgOpL_lowerBound (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hΔ_pos : 0 < volume Δ) :
    ∃ C_Δ : ℝ,
      Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ C_Δ ∧
      0 < C_Δ ∧
      ∀ f : l2VanishingOnSubmodule Ω Δ, C_Δ * ‖f‖ ≤ ‖subAvgOpL Ω hfin Δ f‖ :=
  ⟨Real.sqrt (volume.real Δ / volume.real (Ω : Set (Euc d))), le_rfl,
    Real.sqrt_pos.mpr (div_pos
      (ENNReal.toReal_pos hΔ_pos.ne' ((measure_mono hΔ_sub).trans_lt hfin).ne)
      (ENNReal.toReal_pos (hΔ_pos.trans_le (measure_mono hΔ_sub)).ne' hfin.ne)),
    fun f ↦ sqrt_div_mul_norm_le_subAvgOpL Ω hfin hΔ hΔ_sub f⟩

/-- Counterexample showing that the intermediate mean bound
$|\Omega| |Mf| \le (1 - |\Delta|/|\Omega|)^{1/2} \|f\|_{L^2(\Omega)}$ (omitting $|\Omega|^{1/2}$)
fails on $\Omega = B(0, 2) \subseteq \mathbb{R}^2$ with $\Delta = B(0, 2) \setminus
\overline{B}(0, 1)$ and $f = \mathbf{1}_{\overline{B}(0, 1)}$. -/
theorem not_mean_bound_without_omega_sqrt :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2 \ Metric.closedBall 0 1
    IsOpen Δ ∧ Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ 0 < volume Δ ∧
      0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Δ) ∧
      ∃ f : l2VanishingOnSubmodule Ω Δ,
        Real.sqrt (1 - volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
            ‖f‖ <
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) *
            |avgRealL Ω measure_ball_lt_top f.1| := by
  intro Ω Δ
  have hΔo : IsOpen Δ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hΔ : MeasurableSet Δ := hΔo.measurableSet
  have hdiff_eq : (Ω : Set (Euc 2)) \ Δ = Metric.closedBall 0 1 := by
    ext x; simp only [Ω, Δ, Opens.coe_mk, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun hx ↦ ⟨Metric.closedBall_subset_ball (by norm_num) hx,
      fun _ ↦ hx⟩⟩
  have hΔ_pos : 0 < volume Δ := hΔo.measure_pos volume ⟨EuclideanSpace.single 0 (3 / 2 : ℝ), by
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]; constructor <;> norm_num⟩
  have hdiff_pos : 0 < volume ((Ω : Set (Euc 2)) \ Δ) := hdiff_eq ▸
    (measure_ball_pos volume (0 : Euc 2) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let f : l2VanishingOnSubmodule Ω Δ :=
    projVanishingOnL Ω Δ hΔ (Lp.const 2 (volume.restrict (Ω : Set (Euc 2))) (1 : ℝ))
  have hf_ae : (f.1 : Euc 2 → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc 2))]
      ((Ω : Set (Euc 2)) \ Δ).indicator (fun _ ↦ (1 : ℝ)) := by
    refine (projVanishingOnL_coe_ae_indicator Ω hΔ _).trans ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc 2))) (1 : ℝ)] with x hx
    by_cases hmem : x ∈ (Ω : Set (Euc 2)) \ Δ
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hx, Function.const_apply]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hind_int {φ : Euc 2 → ℝ} (hφ : φ =ᵐ[volume.restrict (Ω : Set (Euc 2))]
      ((Ω : Set (Euc 2)) \ Δ).indicator (fun _ ↦ (1 : ℝ))) :
      ∫ x in (Ω : Set (Euc 2)), φ x = volume.real ((Ω : Set (Euc 2)) \ Δ) := by
    rw [integral_congr_ae hφ, setIntegral_indicator (Ω.isOpen.measurableSet.diff hΔ),
      Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  have hf_norm_sq : ‖f‖ ^ 2 = volume.real ((Ω : Set (Euc 2)) \ Δ) := by
    rw [← Submodule.norm_coe f, ← Lp.integral_norm_sq_eq_norm_sq f.1]
    exact hind_int (hf_ae.mono fun x hx ↦ by
      dsimp only; rw [hx]; by_cases hmem : x ∈ (Ω : Set (Euc 2)) \ Δ <;> simp [hmem])
  have hΩ_gt : 1 < volume.real (Ω : Set (Euc 2)) := by
    rw [Measure.real_def, show (Ω : Set (Euc 2)) = Metric.ball 0 2 from rfl,
      EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal Real.pi_nonneg]
    linarith [Real.two_le_pi]
  have hdiff_real_pos : 0 < volume.real ((Ω : Set (Euc 2)) \ Δ) :=
    ENNReal.toReal_pos hdiff_pos.ne'
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hmeas_diff : volume.real ((Ω : Set (Euc 2)) \ Δ) =
      volume.real (Ω : Set (Euc 2)) - volume.real Δ := by
    have hsub : Δ ⊆ (Ω : Set (Euc 2)) := Set.sdiff_subset
    rw [Measure.real_def, Measure.real_def, Measure.real_def, measure_sdiff hsub
      hΔ.nullMeasurableSet ((measure_mono hsub).trans_lt measure_ball_lt_top).ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne]
  have hlhs : volume.real (Ω : Set (Euc 2)) * |avgRealL Ω measure_ball_lt_top f.1| =
      volume.real ((Ω : Set (Euc 2)) \ Δ) := by
    rw [avgRealL_apply, hind_int hf_ae, abs_mul, abs_inv, abs_of_pos (by linarith),
      abs_of_pos hdiff_real_pos, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  have hrhs : Real.sqrt (1 - volume.real Δ / volume.real (Ω : Set (Euc 2))) * ‖f‖ =
      volume.real ((Ω : Set (Euc 2)) \ Δ) / Real.sqrt (volume.real (Ω : Set (Euc 2))) := by
    have hdiv : 1 - volume.real Δ / volume.real (Ω : Set (Euc 2)) =
        volume.real ((Ω : Set (Euc 2)) \ Δ) / volume.real (Ω : Set (Euc 2)) := by
      rw [hmeas_diff]; field_simp [(by linarith : volume.real (Ω : Set (Euc 2)) ≠ 0)]
    have hnorm : ‖f‖ = Real.sqrt (volume.real ((Ω : Set (Euc 2)) \ Δ)) := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hf_norm_sq
    rw [hdiv, hnorm, Real.sqrt_div measureReal_nonneg, div_mul_eq_mul_div,
      Real.mul_self_sqrt hdiff_real_pos.le]
  refine ⟨hΔo, Set.sdiff_subset, hΔ_pos, hdiff_pos, f, ?_⟩
  rw [hlhs, hrhs]
  exact div_lt_self hdiff_real_pos (by simpa using Real.sqrt_lt_sqrt (by norm_num) hΩ_gt)

end RangeAndLowerBound

end Papers.arxiv_2407_15971

end

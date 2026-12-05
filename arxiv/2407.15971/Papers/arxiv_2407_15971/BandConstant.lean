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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2407_15971.AverageOperators
public import Papers.arxiv_2407_15971.OperatorRange
public import Papers.arxiv_2407_15971.PressureSpaces

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Exact Lower Bound Constant $C_\Delta$ and Piecewise-Constant Realizations

Formalization of the sharp lower-bound constant
$C_\Delta := \inf_{p \in L^2_\Delta(\Omega) \setminus \{0\}}
  \|Tp\|_{L^2(\Omega)} / \|p\|_{L^2(\Omega)}$,
its exact value $C_\Delta = (|\Delta| / |\Omega|)^{1/2}$, its vanishing (`sInf ∅ = 0`) guard when
$|\Omega \setminus \Delta| = 0$, its attainment by nonzero piecewise constants
$P(c) = c \, \mathbf{1}_{\Omega \setminus \Delta}$ (including $q_1 \equiv 10^6$ and
$q_2 \equiv 10^{-6}$), and the concentric unit-disk annulus scaling $C_\Delta = \sqrt{1 - r^2}$
from Section 4.1 of Tominec--Ahlkrona--Braack (`arXiv:2407.15971`).

## Main declarations

* `Papers.«arxiv-2407.15971».cDeltaInf`: the infimum constant $C_\Delta$ of `subAvgOpL Ω hfin Δ`.
* `Papers.«arxiv-2407.15971».cDeltaInf_mul_norm_le`,
  `Papers.«arxiv-2407.15971».sqrt_div_le_cDeltaInf`: lower-bound inequality and sharp lower bound
  $\sqrt{|\Delta| / |\Omega|} \le C_\Delta$.
* `Papers.«arxiv-2407.15971».cDeltaInf_eq_zero_of_measure_diff_zero`: totalized `sInf ∅ = 0`
  behavior when $|\Omega \setminus \Delta| = 0$.
* `Papers.«arxiv-2407.15971».norm_subAvgOpL_proj_const_eq`: exact scaling
  $\|T(P(c))\|_{L^2(\Omega)} = \sqrt{|\Delta| / |\Omega|} \|P(c)\|_{L^2(\Omega)}$ for any
  constant $c \in \mathbb{R}$.
* `Papers.«arxiv-2407.15971».cDeltaInf_eq_sqrt_div`,
  `Papers.«arxiv-2407.15971».subAvgOpL_const_attains_cDeltaInf`: exact equality
  $C_\Delta = \sqrt{|\Delta| / |\Omega|}$ attained on $P(c)$ for $c \neq 0$.
* `Papers.«arxiv-2407.15971».cDeltaInf_unitDisk_annulus`: exact annulus evaluation
  $C_\Delta = \sqrt{1 - r^2}$ on $B(0, 1) \subseteq \mathbb{R}^2$.

## Source correspondence

* Section 4.1 (`C_\Delta` and `\label{eq:experiments:constant:pressure_functions}`): `cDeltaInf`,
  `cDeltaInf_mul_norm_le`, `sqrt_div_le_cDeltaInf`, `cDeltaInf_eq_zero_of_measure_diff_zero`,
  `norm_subAvgOpL_proj_const_eq`, `cDeltaInf_eq_sqrt_div`, `subAvgOpL_const_attains_cDeltaInf`,
  `cDeltaInf_unitDisk_annulus`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti.PDE MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section BandConstant

variable {d : ℕ}

/-- Optimal lower-bound constant $C_\Delta$ of $T : L^2_\Delta(\Omega) \to L^2_0(\Omega)$:
$C_\Delta := \inf_{p \in L^2_\Delta(\Omega) \setminus \{0\}} \|Tp\| / \|p\|$ (defaulting to
`0` via `Real.sInf_empty` when $L^2_\Delta(\Omega) = \{0\}$). -/
def cDeltaInf (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun f : {f : l2VanishingOnSubmodule Ω Δ // f ≠ 0} ↦
    ‖subAvgOpL Ω hfin Δ f.1‖ / ‖f.1‖) '' Set.univ)

/-- Definitional unfolding of `cDeltaInf`. -/
theorem cDeltaInf_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    cDeltaInf Ω hfin Δ =
      sInf ((fun f : {f : l2VanishingOnSubmodule Ω Δ // f ≠ 0} ↦
        ‖subAvgOpL Ω hfin Δ f.1‖ / ‖f.1‖) '' Set.univ) := by
  rfl

/-- `cDeltaInf` is always nonnegative. -/
theorem cDeltaInf_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ cDeltaInf Ω hfin Δ := by
  rw [cDeltaInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨f, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Totalized `sInf ∅ = 0` guard: when `volume (Ω \ Δ) = 0`, `l2VanishingOnSubmodule Ω Δ` is
trivial so the infimum set is empty and `cDeltaInf Ω hfin Δ = 0`. -/
theorem cDeltaInf_eq_zero_of_measure_diff_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))}
    (hdiff : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ) = 0) :
    cDeltaInf Ω hfin Δ = 0 := by
  have hempty :
      ((fun f : {f : l2VanishingOnSubmodule Ω Δ // f ≠ 0} ↦
        ‖subAvgOpL Ω hfin Δ f.1‖ / ‖f.1‖) '' Set.univ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨⟨f, hfne⟩, _, rfl⟩
    refine hfne (Subtype.ext (Lp.ext ?_))
    rw [Submodule.coe_zero]
    have hae_diff : (f.1 : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] 0 := by
      rw [Measure.restrict_eq_zero.mpr hdiff, ae_zero]
      exact Filter.eventually_bot
    have hae_inter : (f.1 : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] 0 :=
      mem_l2VanishingOnSubmodule_iff.mp f.property
    have hae_omega : (f.1 : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))] 0 := by
      have hu : (f.1 : Euc d → ℝ) =ᵐ[
          volume.restrict (((Ω : Set (Euc d)) \ Δ) ∪ ((Ω : Set (Euc d)) ∩ Δ))] 0 := by
        dsimp only [Filter.EventuallyEq]
        rw [ae_restrict_union_iff]
        exact ⟨hae_diff, hae_inter⟩
      rwa [Set.sdiff_union_inter] at hu
    exact hae_omega.trans (Lp.coeFn_zero ℝ 2 _).symm
  rw [cDeltaInf_def, hempty, Real.sInf_empty]

/-- `cDeltaInf` is a valid lower bound constant for `subAvgOpL Ω hfin Δ`. -/
theorem cDeltaInf_mul_norm_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (f : l2VanishingOnSubmodule Ω Δ) :
    cDeltaInf Ω hfin Δ * ‖f‖ ≤ ‖subAvgOpL Ω hfin Δ f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hbdd :
        BddBelow ((fun g : {g : l2VanishingOnSubmodule Ω Δ // g ≠ 0} ↦
          ‖subAvgOpL Ω hfin Δ g.1‖ / ‖g.1‖) '' Set.univ) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact div_nonneg (norm_nonneg _) (norm_nonneg _)⟩
    have hle : cDeltaInf Ω hfin Δ ≤ ‖subAvgOpL Ω hfin Δ f‖ / ‖f‖ :=
      csInf_le hbdd ⟨⟨f, hf⟩, Set.mem_univ _, rfl⟩
    exact (le_div_iff₀ hfnorm).mp hle

private lemma proj_const_ae (Ω : Opens (Euc d)) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    {Δ : Set (Euc d)} (hΔ : MeasurableSet Δ) (c : ℝ) :
    let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
    let p : l2VanishingOnSubmodule Ω Δ :=
      projVanishingOnL Ω Δ hΔ (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c)
    (p.1 : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))]
      ((Ω : Set (Euc d)) \ Δ).indicator (fun _ ↦ c) := by
  intro instFin p
  refine (projVanishingOnL_coe_ae_indicator Ω hΔ _).trans ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) c] with x hx
  by_cases hx_mem : x ∈ (Ω : Set (Euc d)) \ Δ
  · rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hx_mem, hx, Function.const_apply]
  · rw [Set.indicator_of_notMem hx_mem, Set.indicator_of_notMem hx_mem]

private lemma proj_const_ne_zero (Ω : Opens (Euc d)) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    {Δ : Set (Euc d)} (hΔ : MeasurableSet Δ)
    (hdiff_pos : 0 < volume ((Ω : Set (Euc d)) \ Δ)) {c : ℝ} (hc : c ≠ 0) :
    let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
    projVanishingOnL Ω Δ hΔ (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c) ≠ 0 := by
  intro instFin h0
  have hint0 :
      ∫ x in (Ω : Set (Euc d)),
          ((projVanishingOnL Ω Δ hΔ
              (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c)).1 : Euc d → ℝ) x = 0 := by
    have hae0 :
        ((projVanishingOnL Ω Δ hΔ
            (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c)).1 : Euc d → ℝ) =ᵐ[
          volume.restrict (Ω : Set (Euc d))] 0 := by
      have hp_val :
          (projVanishingOnL Ω Δ hΔ
            (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c)).1 = 0 :=
        congrArg Subtype.val h0
      rw [hp_val]
      exact Lp.coeFn_zero ℝ 2 _
    rw [integral_congr_ae hae0]
    simp only [Pi.zero_apply, integral_zero]
  have hintc :
      ∫ x in (Ω : Set (Euc d)),
          ((projVanishingOnL Ω Δ hΔ
              (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c)).1 : Euc d → ℝ) x =
        c * volume.real ((Ω : Set (Euc d)) \ Δ) := by
    rw [integral_congr_ae (proj_const_ae Ω hfin hΔ c),
      setIntegral_indicator (Ω.isOpen.measurableSet.diff hΔ),
      Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, Measure.real_def,
      mul_comm]
  have hdiff_real_pos : 0 < volume.real ((Ω : Set (Euc d)) \ Δ) :=
    ENNReal.toReal_pos hdiff_pos.ne' ((measure_mono Set.sdiff_subset).trans_lt hfin).ne
  have hmul0 : c * volume.real ((Ω : Set (Euc d)) \ Δ) = 0 := hintc.symm.trans hint0
  rcases mul_eq_zero.mp hmul0 with h | h
  · exact hc h
  · exact hdiff_real_pos.ne' h

/-- On any measurable `Δ ⊆ Ω` with `0 < volume (Ω \ Δ)`, `√(|Δ| / |Ω|) ≤ cDeltaInf Ω hfin Δ`. -/
theorem sqrt_div_le_cDeltaInf (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdiff_pos : 0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)) :
    Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      cDeltaInf Ω hfin Δ := by
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  let p₁ : l2VanishingOnSubmodule Ω Δ :=
    projVanishingOnL Ω Δ hΔ (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ))
  have hp₁_ne : p₁ ≠ 0 := proj_const_ne_zero Ω hfin hΔ hdiff_pos one_ne_zero
  have hne :
      ((fun f : {f : l2VanishingOnSubmodule Ω Δ // f ≠ 0} ↦
        ‖subAvgOpL Ω hfin Δ f.1‖ / ‖f.1‖) '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨p₁, hp₁_ne⟩, Set.mem_univ _, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨⟨f, hf⟩, _, rfl⟩
  exact (le_div_iff₀ (norm_pos_iff.mpr hf)).mpr
    (sqrt_div_mul_norm_le_subAvgOpL Ω hfin hΔ hΔ_sub f)

/-- Exact scaling of $T(P(c))$ for any constant function $c$ on a measurable band
$\Delta \subseteq \Omega$:
$\|T(P(c))\|_{L^2(\Omega)} = \sqrt{|\Delta| / |\Omega|} \|P(c)\|_{L^2(\Omega)}$. -/
theorem norm_subAvgOpL_proj_const_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (c : ℝ) :
    let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa using hfin⟩
    let p : l2VanishingOnSubmodule Ω Δ :=
      projVanishingOnL Ω Δ hΔ
        (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c)
    ‖subAvgOpL Ω hfin Δ p‖ =
      Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖p‖ := by
  intro instFin p
  by_cases hvol : volume.real (Ω : Set (Euc d)) = 0
  · have hq0 : volume (Ω : Set (Euc d)) = 0 := by
      rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin.ne] at hvol
    have hp0 : p = 0 := Subtype.ext (Lp.ext (ae_iff.mpr
      (measure_mono_null (Set.subset_univ _) (by rwa [Measure.restrict_apply_univ]))))
    simp [hp0]
  · have hpos : 0 < volume.real (Ω : Set (Euc d)) :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol)
    have hp_ae := proj_const_ae Ω hfin hΔ c
    have hp_norm_sq : ‖p‖ ^ 2 = c ^ 2 * volume.real ((Ω : Set (Euc d)) \ Δ) := by
      rw [← Submodule.norm_coe p, ← Lp.integral_norm_sq_eq_norm_sq p.1]
      have hae_sq :
          (fun x ↦ ‖(p.1 : Euc d → ℝ) x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set (Euc d))]
            ((Ω : Set (Euc d)) \ Δ).indicator (fun _ ↦ c ^ 2) := by
        filter_upwards [hp_ae] with x hx
        rw [hx]
        by_cases hx_mem : x ∈ (Ω : Set (Euc d)) \ Δ <;> simp [hx_mem, sq_abs]
      rw [integral_congr_ae hae_sq, setIntegral_indicator (Ω.isOpen.measurableSet.diff hΔ),
        Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul,
        Measure.real_def, mul_comm]
    have hp_int :
        ∫ x in (Ω : Set (Euc d)), (p.1 : Euc d → ℝ) x =
          c * volume.real ((Ω : Set (Euc d)) \ Δ) := by
      rw [integral_congr_ae hp_ae, setIntegral_indicator (Ω.isOpen.measurableSet.diff hΔ),
        Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul,
        Measure.real_def, mul_comm]
    have hmeas_diff :
        volume.real ((Ω : Set (Euc d)) \ Δ) =
          volume.real (Ω : Set (Euc d)) - volume.real Δ := by
      rw [Measure.real_def, Measure.real_def, Measure.real_def,
        measure_sdiff hΔ_sub hΔ.nullMeasurableSet ((measure_mono hΔ_sub).trans_lt hfin).ne,
        ENNReal.toReal_sub_of_le (measure_mono hΔ_sub) hfin.ne]
    have hsq :
        ‖subAvgOpL Ω hfin Δ p‖ ^ 2 =
          (volume.real Δ / volume.real (Ω : Set (Euc d))) * ‖p‖ ^ 2 := by
      rw [norm_subAvgOpL_sq_eq, avgRealL_apply, hp_int, hp_norm_sq, hmeas_diff]
      field_simp
      ring
    have hsqrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (div_nonneg measureReal_nonneg measureReal_nonneg),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt

/-- Exact value of $C_\Delta$: for measurable $\Delta \subseteq \Omega$ with
$0 < |\Omega \setminus \Delta|$, $C_\Delta = \sqrt{|\Delta| / |\Omega|}$. -/
theorem cDeltaInf_eq_sqrt_div (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdiff_pos : 0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)) :
    cDeltaInf Ω hfin Δ =
      Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  let p₁ : l2VanishingOnSubmodule Ω Δ :=
    projVanishingOnL Ω Δ hΔ (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ))
  have hp₁_ne : p₁ ≠ 0 := proj_const_ne_zero Ω hfin hΔ hdiff_pos one_ne_zero
  have hnorm_eq :
      ‖subAvgOpL Ω hfin Δ p₁‖ =
        Real.sqrt (volume.real Δ / volume.real (Ω : Set (Euc d))) * ‖p₁‖ :=
    norm_subAvgOpL_proj_const_eq Ω hfin hΔ hΔ_sub 1
  have hupper :
      cDeltaInf Ω hfin Δ ≤
        Real.sqrt (volume.real Δ / volume.real (Ω : Set (Euc d))) := by
    have h1 := cDeltaInf_mul_norm_le Ω hfin Δ p₁
    rw [hnorm_eq] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hp₁_ne)
  exact le_antisymm hupper (sqrt_div_le_cDeltaInf Ω hfin hΔ hΔ_sub hdiff_pos)

/-- Attainment of $C_\Delta$: for any nonzero constant $c \neq 0$, the infimum $C_\Delta$ is
attained by the piecewise-constant function
$p_c = P(c) = c \, \mathbf{1}_{\Omega \setminus \Delta}$ (covering nonzero constants such as
$10^6$ and $10^{-6}$). -/
theorem subAvgOpL_const_attains_cDeltaInf (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdiff_pos : 0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ))
    {c : ℝ} (hc : c ≠ 0) :
    let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa using hfin⟩
    let p_c : l2VanishingOnSubmodule Ω Δ :=
      projVanishingOnL Ω Δ hΔ
        (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c)
    p_c ≠ 0 ∧
      (p_c.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ).indicator (fun _ ↦ c) ∧
      ‖subAvgOpL Ω hfin Δ p_c‖ / ‖p_c‖ = cDeltaInf Ω hfin Δ := by
  intro instFin p_c
  have hp_ae := proj_const_ae Ω hfin hΔ c
  have hp_ne : p_c ≠ 0 := proj_const_ne_zero Ω hfin hΔ hdiff_pos hc
  have hnorm_eq := norm_subAvgOpL_proj_const_eq Ω hfin hΔ hΔ_sub c
  have hdiv : ‖subAvgOpL Ω hfin Δ p_c‖ / ‖p_c‖ =
      Real.sqrt (volume.real Δ / volume.real (Ω : Set (Euc d))) := by
    rw [hnorm_eq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hp_ne)]
  exact ⟨hp_ne, hp_ae, hdiv.trans (cDeltaInf_eq_sqrt_div Ω hfin hΔ hΔ_sub hdiff_pos).symm⟩

/-- Unit-disk annulus scaling: on $\Omega = B(0, 1) \subseteq \mathbb{R}^2$ with annular boundary
band $\Delta = B(0, 1) \setminus \overline{B}(0, r)$ for $r \in (0, 1)$,
$C_\Delta = \sqrt{1 - r^2}$. -/
theorem cDeltaInf_unitDisk_annulus {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 \ Metric.closedBall 0 r
    cDeltaInf Ω measure_ball_lt_top Δ = Real.sqrt (1 - r ^ 2) := by
  intro Ω Δ
  have hΔ : MeasurableSet Δ := measurableSet_ball.diff measurableSet_closedBall
  have hΔ_sub : Δ ⊆ (Ω : Set (Euc 2)) := Set.sdiff_subset
  have hcball_sub : Metric.closedBall (0 : Euc 2) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr.2
  have hdiff_eq : (Ω : Set (Euc 2)) \ Δ = Metric.closedBall 0 r := by
    ext x
    simp only [Ω, Δ, Opens.coe_mk, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ hx2 hx1, fun hxr ↦ ⟨hcball_sub hxr, fun _ ↦ hxr⟩⟩
  have hdiff_pos : 0 < volume ((Ω : Set (Euc 2)) \ Δ) := by
    rw [hdiff_eq]
    exact (measure_ball_pos volume (0 : Euc 2) hr.1).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  rw [cDeltaInf_eq_sqrt_div Ω measure_ball_lt_top hΔ hΔ_sub hdiff_pos]
  have : Nontrivial (Euc 2) := ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun z : Euc 2 ↦ z 0) h
    simp at h0⟩⟩
  have hfinrank : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
  have hcball_meas :
      volume (Metric.closedBall (0 : Euc 2) r) =
        ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : Euc 2) 1) := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : Euc 2) r,
      Measure.addHaar_ball volume (0 : Euc 2) hr.1.le, hfinrank]
  have hΔ_meas :
      volume Δ = volume (Metric.ball (0 : Euc 2) 1) - volume (Metric.closedBall (0 : Euc 2) r) :=
    measure_sdiff hcball_sub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne
  have hball_pos : 0 < volume.real (Metric.ball (0 : Euc 2) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Euc 2) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hΔ_real :
      volume.real Δ = (1 - r ^ 2) * volume.real (Metric.ball (0 : Euc 2) 1) := by
    rw [Measure.real_def, hΔ_meas,
      ENNReal.toReal_sub_of_le (measure_mono hcball_sub) measure_ball_lt_top.ne,
      hcball_meas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]
    simp only [Measure.real_def]
    ring
  have hΩ_real : volume.real (Ω : Set (Euc 2)) = volume.real (Metric.ball (0 : Euc 2) 1) := rfl
  rw [hΔ_real, hΩ_real, mul_div_cancel_right₀ _ hball_pos.ne']

end BandConstant

end Papers.arxiv_2407_15971

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxBasic
public import Papers.arxiv_2410_09214.TraceDisintegration
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Normal-Trace Localization, Maximal Localization Set, and Cauchy Flux Sufficiency

This module formalizes Section 5 Theorem 5.3 and the maximal localization set $S(U,V)$ (lines
1976–2058) together with Section 6.2 Theorem 6.7 (lines 2446–2489) of Gui-Qiang G. Chen,
Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula
and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- Lines 1976–2036, Theorem 5.3 (`\label{thm:localisation}`, `\label{eq:UV_local_equality}`,
  `\label{eq:adelta_common}`, `\label{eq:localisation_meausres}`):
  `frontier_inter_eq_of_inter_eq`, `parallelSet_inter_parallelSet_eq`,
  `parallelSet_inter_collar_eq`, `eqOn_frontierDist_parallelSet_inter_collar`,
  `anzellottiPairingFrontierDist_restrict_parallelSet_collar_eq`,
  `normalTraceW1Infty_eq_of_inter_eq`, `normalTraceC1_eq_of_inter_eq`,
  `normalTraceMeasure_restrict_eq_of_inter_eq`,
  `normalTraceMeasure_restrict_frontier_inter_eq_of_inter_eq`, and
  `normalTraceMeasure_restrict_inter_frontier_eq_of_inter_eq`.
- Lines 2047–2058, maximal localization set $S(U,V)$: `maximalLocalisationSet`,
  `maximalLocalisationSet_def`, `mem_maximalLocalisationSet`, `maximalLocalisationSet_symm`,
  `inter_frontier_subset_maximalLocalisationSet`, `exists_isOpen_maximalLocalisationSet`,
  `measurableSet_maximalLocalisationSet`, and
  `normalTraceMeasure_restrict_maximalLocalisationSet_eq`.
- Lines 2446–2489, Theorem 6.7 (`\label{prop:flux_sufficiency}`, `\label{eq:sufficiency_local}`,
  `\label{eq:sufficiency_global}`): `normalTraceCauchyFlux`, `normalTraceCauchyFlux_def`,
  `normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure`,
  `normalTraceCauchyFlux_frontier_eq_normalTraceW1Infty`, `normalTraceCauchyFlux_frontier`,
  `existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass`,
  `variation_le_of_hasNormalTraceMeasure_of_isCollarWeakStarLimit`,
  `isCauchyFlux_normalTraceCauchyFlux`, and `cauchyFluxMeasure_normalTraceCauchyFlux`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Section 5: Theorem 5.3 — Localization of normal traces (`\label{thm:localisation}`) -/

section TraceLocalization

variable {n : ℕ}

private lemma inter_frontier_subset_of_inter_eq {U V A : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) (hA : IsOpen A) (heq : U ∩ A = V ∩ A) :
    A ∩ frontier U ⊆ A ∩ frontier V := by
  intro x ⟨hxA, hxfr⟩
  rw [hU.frontier_eq] at hxfr
  refine ⟨hxA, ?_⟩
  rw [hV.frontier_eq]
  refine ⟨mem_closure_iff.mpr fun W hW hxW ↦ ?_, fun hxV ↦ hxfr.2 ?_⟩
  · obtain ⟨y, ⟨hyW, hyA⟩, hyU⟩ :=
      mem_closure_iff.mp hxfr.1 (W ∩ A) (hW.inter hA) ⟨hxW, hxA⟩
    have hyV : y ∈ V ∩ A := by rw [← heq]; exact ⟨hyU, hyA⟩
    exact ⟨y, hyW, hyV.1⟩
  · have hxU : x ∈ U ∩ A := by rw [heq]; exact ⟨hxV, hxA⟩
    exact hxU.1

/-- **Theorem 5.3 (boundary coincidence, `main.tex` line 1982)**: if `U`, `V`, and `A` are open and
`U ∩ A = V ∩ A`, then `A ∩ frontier U = A ∩ frontier V`. -/
theorem frontier_inter_eq_of_inter_eq {U V A : Set (Euc (Fin n))} (hU : IsOpen U) (hV : IsOpen V)
    (hA : IsOpen A) (heq : U ∩ A = V ∩ A) :
    A ∩ frontier U = A ∩ frontier V :=
  Subset.antisymm (inter_frontier_subset_of_inter_eq hU hV hA heq)
    (inter_frontier_subset_of_inter_eq hV hU hA heq.symm)

private lemma parallelSet_inter_parallelSet_subset {U V A : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε η : ℝ} (hε : 0 < ε) (hεη : ε < η) :
    parallelSet A η ∩ parallelSet U ε ⊆ parallelSet A η ∩ parallelSet V ε := by
  have hη : 0 < η := hε.trans hεη
  intro w ⟨hwAη, hwUε⟩
  refine ⟨hwAη, ?_⟩
  rw [parallelSet_of_pos A hη] at hwAη
  rw [parallelSet_of_pos U hε] at hwUε
  rw [parallelSet_of_pos V hε]
  have hwV : w ∈ V := (show w ∈ V ∩ A by rw [← heq]; exact ⟨hwUε.1, hwAη.1⟩).1
  refine ⟨hwV, ?_⟩
  rw [infEDist_frontier_eq_infEDist_compl hV hwV]
  have hA_compl : ENNReal.ofReal η < Metric.infEDist w Aᶜ := by
    rw [← infEDist_frontier_eq_infEDist_compl hA hwAη.1]; exact hwAη.2
  have hU_compl : ENNReal.ofReal ε < Metric.infEDist w Uᶜ := by
    rw [← infEDist_frontier_eq_infEDist_compl hU hwUε.1]; exact hwUε.2
  have hm_lt : ENNReal.ofReal ε < min (ENNReal.ofReal η) (Metric.infEDist w Uᶜ) :=
    lt_min ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hεη) hU_compl
  refine hm_lt.trans_le (Metric.le_infEDist.mpr fun z hzV ↦ ?_)
  by_cases hzA : z ∈ A
  · have hzU : z ∈ Uᶜ := fun hzU ↦ hzV (show z ∈ V ∩ A by rw [← heq]; exact ⟨hzU, hzA⟩).1
    exact (min_le_right _ _).trans (Metric.infEDist_le_edist_of_mem hzU)
  · exact (min_le_left _ _).trans (hA_compl.le.trans (Metric.infEDist_le_edist_of_mem hzA))

/-- Interior parallel sets of `U` and `V` coincide inside `parallelSet A η` whenever `0 < ε < η`
and `U ∩ A = V ∩ A`. -/
theorem parallelSet_inter_parallelSet_eq {U V A : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε η : ℝ} (hε : 0 < ε) (hεη : ε < η) :
    parallelSet A η ∩ parallelSet U ε = parallelSet A η ∩ parallelSet V ε :=
  Subset.antisymm (parallelSet_inter_parallelSet_subset hU hV hA heq hε hεη)
    (parallelSet_inter_parallelSet_subset hV hU hA heq.symm hε hεη)

private lemma parallelSet_inter_closure_parallelSet_eq {U V A : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    parallelSet A δ ∩ closure (parallelSet U ε) = parallelSet A δ ∩ closure (parallelSet V ε) := by
  let η : ℝ := (ε + δ) / 2
  have hεη : ε < η := by dsimp [η]; linarith
  have hηδ : η ≤ δ := by dsimp [η]; linarith
  have hW_open : IsOpen (parallelSet A η) := isOpen_parallelSet hA η
  have hW_eq : parallelSet A η ∩ parallelSet U ε = parallelSet A η ∩ parallelSet V ε :=
    parallelSet_inter_parallelSet_eq hU hV hA heq hε hεη
  have hcl_eq : parallelSet A η ∩ closure (parallelSet U ε) =
      parallelSet A η ∩ closure (parallelSet V ε) := by
    refine Subset.antisymm (fun x ⟨hxW, hxcl⟩ ↦ ⟨hxW, ?_⟩) (fun x ⟨hxW, hxcl⟩ ↦ ⟨hxW, ?_⟩)
    · have hx := hW_open.inter_closure ⟨hxW, hxcl⟩
      rw [hW_eq] at hx
      exact closure_mono inter_subset_right hx
    · have hx := hW_open.inter_closure ⟨hxW, hxcl⟩
      rw [← hW_eq] at hx
      exact closure_mono inter_subset_right hx
  have hsub : parallelSet A δ ⊆ parallelSet A η := parallelSet_antitone A hηδ
  ext x
  constructor
  · rintro ⟨hxδ, hxcl⟩
    have hmem : x ∈ parallelSet A η ∩ closure (parallelSet V ε) := by
      rw [← hcl_eq]; exact ⟨hsub hxδ, hxcl⟩
    exact ⟨hxδ, hmem.2⟩
  · rintro ⟨hxδ, hxcl⟩
    have hmem : x ∈ parallelSet A η ∩ closure (parallelSet U ε) := by
      rw [hcl_eq]; exact ⟨hsub hxδ, hxcl⟩
    exact ⟨hxδ, hmem.2⟩

/-- **Equation (5.5) (`\label{eq:adelta_common}`, `main.tex` lines 2002–2006)**: for open `U, V, A`
with `U ∩ A = V ∩ A` and `0 < ε < δ`, the collars of `U` and `V` coincide inside `parallelSet A δ`.
-/
theorem parallelSet_inter_collar_eq {U V A : Set (Euc (Fin n))} (hU : IsOpen U) (hV : IsOpen V)
    (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    parallelSet A δ ∩ (U \ closure (parallelSet U ε)) =
      parallelSet A δ ∩ (V \ closure (parallelSet V ε)) := by
  have hcl := parallelSet_inter_closure_parallelSet_eq hU hV hA heq hε hεδ
  have hδ : 0 < δ := hε.trans hεδ
  ext x
  constructor
  · rintro ⟨hxδ, hxU, hxnot⟩
    have hxA : x ∈ A := parallelSet_subset_self A hδ.le hxδ
    have hxV : x ∈ V := (show x ∈ V ∩ A by rw [← heq]; exact ⟨hxU, hxA⟩).1
    refine ⟨hxδ, hxV, fun hxclV ↦ hxnot ?_⟩
    exact (show x ∈ parallelSet A δ ∩ closure (parallelSet U ε) by rw [hcl]; exact ⟨hxδ, hxclV⟩).2
  · rintro ⟨hxδ, hxV, hxnot⟩
    have hxA : x ∈ A := parallelSet_subset_self A hδ.le hxδ
    have hxU : x ∈ U := (show x ∈ U ∩ A by rw [heq]; exact ⟨hxV, hxA⟩).1
    refine ⟨hxδ, hxU, fun hxclU ↦ hxnot ?_⟩
    exact (show x ∈ parallelSet A δ ∩ closure (parallelSet V ε) by rw [← hcl]; exact ⟨hxδ, hxclU⟩).2

private lemma infEDist_frontier_le_of_mem_collar {U V A : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    {x : Euc (Fin n)} (hx : x ∈ parallelSet A δ ∩ (U \ closure (parallelSet U ε))) :
    Metric.infEDist x (frontier V) ≤ Metric.infEDist x (frontier U) := by
  have hδ : 0 < δ := hε.trans hεδ
  have hxV_col : x ∈ parallelSet A δ ∩ (V \ closure (parallelSet V ε)) :=
    (parallelSet_inter_collar_eq hU hV hA heq hε hεδ) ▸ hx
  have hxAδ := hx.1
  rw [parallelSet_of_pos A hδ] at hxAδ
  have hxV : x ∈ V := hxV_col.2.1
  have hxU : x ∈ U := hx.2.1
  have hV_le_eps : Metric.infEDist x (frontier V) ≤ ENNReal.ofReal ε := by
    by_contra hgt
    push Not at hgt
    exact hxV_col.2.2 (subset_closure (by rw [parallelSet_of_pos V hε]; exact ⟨hxV, hgt⟩))
  have hA_compl : ENNReal.ofReal δ < Metric.infEDist x Aᶜ := by
    rw [← infEDist_frontier_eq_infEDist_compl hA hxAδ.1]; exact hxAδ.2
  rw [infEDist_frontier_eq_infEDist_compl hV hxV, infEDist_frontier_eq_infEDist_compl hU hxU]
  refine Metric.le_infEDist.mpr fun y hyU ↦ ?_
  by_cases hyA : y ∈ A
  · have hyV : y ∈ Vᶜ := fun hyV ↦ hyU (show y ∈ U ∩ A by rw [heq]; exact ⟨hyV, hyA⟩).1
    exact Metric.infEDist_le_edist_of_mem hyV
  · rw [← infEDist_frontier_eq_infEDist_compl hV hxV]
    exact hV_le_eps.trans ((ENNReal.ofReal_le_ofReal hεδ.le).trans
      (hA_compl.le.trans (Metric.infEDist_le_edist_of_mem hyA)))

/-- **Boundary-distance coincidence on the localized collar (`main.tex` line 2007)**:
`frontierDist U` and `frontierDist V` coincide on `parallelSet A δ ∩ (U \ closure (U^ε))` for
`0 < ε < δ`. -/
theorem eqOn_frontierDist_parallelSet_inter_collar {U V A : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    EqOn (frontierDist U) (frontierDist V) (parallelSet A δ ∩ (U \ closure (parallelSet U ε))) := by
  intro x hx
  have hxV : x ∈ parallelSet A δ ∩ (V \ closure (parallelSet V ε)) :=
    (parallelSet_inter_collar_eq hU hV hA heq hε hεδ) ▸ hx
  have h1 := infEDist_frontier_le_of_mem_collar hU hV hA heq hε hεδ hx
  have h2 := infEDist_frontier_le_of_mem_collar hV hU hA heq.symm hε hεδ hxV
  rw [frontierDist_def, frontierDist_def, Metric.infDist, Metric.infDist, le_antisymm h2 h1]

/-- **Localized Anzellotti pairing coincidence (`main.tex` lines 2020–2022)**: on
`parallelSet A δ ∩ (U \ closure (U^ε)) = parallelSet A δ ∩ (V \ closure (V^ε))`, the pairings
`anzellottiPairingFrontierDist Ω F U` and `anzellottiPairingFrontierDist Ω F V` agree. -/
theorem anzellottiPairingFrontierDist_restrict_parallelSet_collar_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U V A : Set (Euc (Fin n))} (hU : IsOpen U) (hV : IsOpen V)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n))))
    (hA : IsOpen A) (heq : U ∩ A = V ∩ A) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    (anzellottiPairingFrontierDist Ω F U).restrict
        (parallelSet A δ ∩ (U \ closure (parallelSet U ε))) =
      (anzellottiPairingFrontierDist Ω F V).restrict
        (parallelSet A δ ∩ (V \ closure (parallelSet V ε))) := by
  have hcol_eq := parallelSet_inter_collar_eq hU hV hA heq hε hεδ
  set W : Set (Euc (Fin n)) := parallelSet A δ ∩ (U \ closure (parallelSet U ε))
  rw [← hcol_eq]
  have hW_open : IsOpen W := (isOpen_parallelSet hA δ).inter (hU.sdiff isClosed_closure)
  have hWU : W ⊆ U := inter_subset_right.trans sdiff_subset
  have hWV : W ⊆ V := by
    intro x hx; exact ((hcol_eq ▸ hx : x ∈ parallelSet A δ ∩ (V \ closure (parallelSet V ε)))).2.1
  have hWΩ : W ⊆ (Ω : Set (Euc (Fin n))) := hWU.trans hUΩ.subset
  have hbddU : Bornology.IsBounded U :=
    (isCompactlyContained_iff_isBounded_and_closure_subset.mp hUΩ).1
  have hbddV : Bornology.IsBounded V :=
    (isCompactlyContained_iff_isBounded_and_closure_subset.mp hVΩ).1
  rw [anzellottiPairingFrontierDist_eq_restrict_of_isBounded Ω F hbddU,
    anzellottiPairingFrontierDist_eq_restrict_of_isBounded Ω F hbddV,
    VectorMeasure.restrict_restrict _ hW_open.measurableSet hU.measurableSet,
    VectorMeasure.restrict_restrict _ hW_open.measurableSet hV.measurableSet,
    inter_eq_left.mpr hWU, inter_eq_left.mpr hWV,
    anzellottiPairingLip_def, anzellottiPairingLip_def]
  refine anzellottiPairing_restrict_eq_of_eqOn Ω hF hW_open hWΩ fun x hx ↦ ?_
  rw [w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hWΩ hx),
    w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hWΩ hx),
    truncFrontierDist_eq_of_mem_closure hbddU (subset_closure (hWU hx)),
    truncFrontierDist_eq_of_mem_closure hbddV (subset_closure (hWV hx))]
  exact eqOn_frontierDist_parallelSet_inter_collar hU hV hA heq hε hεδ hx

private lemma exists_pos_subset_parallelSet {K A : Set (Euc (Fin n))} (hK : IsCompact K)
    (hA : IsOpen A) (hKA : K ⊆ A) : ∃ δ > 0, K ⊆ parallelSet A δ := by
  obtain ⟨r, hr, hrA⟩ := hK.exists_cthickening_subset_open hA hKA
  refine ⟨r / 2, half_pos hr, fun x hx ↦ ?_⟩
  rw [parallelSet_of_pos A (half_pos hr)]
  refine ⟨hKA hx, ?_⟩
  rw [infEDist_frontier_eq_infEDist_compl hA (hKA hx)]
  have hlt : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
  refine hlt.trans_le (Metric.le_infEDist.mpr fun y hyA ↦ ?_)
  have hgt : r < dist y x := by
    by_contra hle
    push Not at hle
    exact hyA (hrA (Metric.mem_cthickening_of_dist_le y x r K hx hle))
  rw [edist_dist, dist_comm]
  exact ENNReal.ofReal_le_ofReal hgt.le

private lemma setIntegral_collar_eq_restrict_inter {σ : SignM n} {f : Euc (Fin n) → ℝ}
    {C D : Set (Euc (Fin n))} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hsupp : ∀ x ∉ D, f x = 0) :
    ∫ᵛ x in C, f x ∂[mulRR; σ] = ∫ᵛ x, f x ∂[mulRR; σ.restrict (D ∩ C)] := by
  rw [← VectorMeasure.integral_indicator hC,
    show ∫ᵛ x, f x ∂[mulRR; σ.restrict (D ∩ C)] = ∫ᵛ x in D ∩ C, f x ∂[mulRR; σ] from rfl,
    ← VectorMeasure.integral_indicator (hD.inter hC)]
  refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxD : x ∈ D
  · by_cases hxC : x ∈ C <;> simp [hxD, hxC]
  · simp [hxD, hsupp x hxD]

/-- **Theorem 5.3 ($W^{1,\infty}_{\mathrm{c}}(A)$ localization, `main.tex` lines 1983–1986)**:
if `U, V ⋐ Ω` are open, `A ⊆ ℝ^n` is open with `U ∩ A = V ∩ A`, and `u ∈ W^{1,\infty}(Ω)` has
compactly supported canonical representative `w1pTopRep Ω u` with `tsupport (w1pTopRep Ω u) ⊆ A`,
then `normalTraceW1Infty Ω F U u = normalTraceW1Infty Ω F V u`. -/
theorem normalTraceW1Infty_eq_of_inter_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V A : Set (Euc (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n)))) (hA : IsOpen A) (heq : U ∩ A = V ∩ A)
    {u : TauCeti.W1p volume Ω ⊤} (hcu : HasCompactSupport (w1pTopRep Ω u))
    (hsu : tsupport (w1pTopRep Ω u) ⊆ A) :
    normalTraceW1Infty Ω F U u = normalTraceW1Infty Ω F V u := by
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_subset_parallelSet hcu.isCompact hA hsu
  have hzero : ∀ x ∉ parallelSet A δ, w1pTopRep Ω u x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hKδ hm)
  have htU := tendsto_averaged_collar_anzellottiPairingFrontierDist Ω hF hU hUΩ u
  have htV := tendsto_averaged_collar_anzellottiPairingFrontierDist Ω hF hV hVΩ u
  have hev : (fun ε : ℝ ↦ ε⁻¹ * ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x
      ∂[mulRR; anzellottiPairingFrontierDist Ω F U]) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ε⁻¹ * ∫ᵛ x in V \ closure (parallelSet V ε), w1pTopRep Ω u x
        ∂[mulRR; anzellottiPairingFrontierDist Ω F V]) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
    congr 1
    rw [setIntegral_collar_eq_restrict_inter (hU.sdiff isClosed_closure).measurableSet
        (isOpen_parallelSet hA δ).measurableSet hzero,
      setIntegral_collar_eq_restrict_inter (hV.sdiff isClosed_closure).measurableSet
        (isOpen_parallelSet hA δ).measurableSet hzero,
      anzellottiPairingFrontierDist_restrict_parallelSet_collar_eq Ω hF hU hV hUΩ hVΩ hA heq
        hε_pos hε_lt]
  exact tendsto_nhds_unique htU (htV.congr' hev.symm)

/-- **Theorem 5.3 ($C^1(A)$ localization, `main.tex` lines 1983–1986)**: if `U, V ⋐ Ω` are open,
`A ⊆ ℝ^n` is open with `U ∩ A = V ∩ A`, and `φ ∈ C^1(ℝ^n)` satisfies `tsupport φ ⊆ A`, then
`normalTraceC1 Ω F U φ = normalTraceC1 Ω F V φ`. -/
theorem normalTraceC1_eq_of_inter_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V A : Set (Euc (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n)))) (hA : IsOpen A) (heq : U ∩ A = V ∩ A)
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hsφ : tsupport φ ⊆ A) :
    normalTraceC1 (Ω : Set (Euc (Fin n))) F U φ = normalTraceC1 (Ω : Set (Euc (Fin n))) F V φ := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := Ω) (n := ⊤)
    (hUΩ.isCompact_closure.union hVΩ.isCompact_closure)
    (union_subset hUΩ.closure_subset hVΩ.closure_subset)
  let ψ : Euc (Fin n) → ℝ := fun x ↦ χ x * φ x
  have hψ_cd : ContDiff ℝ 1 ψ := (χ.contDiff.of_le (by simp)).mul hφ
  have hψ_hc : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have hψ_suppΩ : tsupport ψ ⊆ (Ω : Set (Euc (Fin n))) :=
    tsupport_mul_subset_left.trans χ.tsupport_subset
  have hψ_suppA : tsupport ψ ⊆ A := tsupport_mul_subset_right.trans hsφ
  have hcut (W : Set (Euc (Fin n))) (hW : IsOpen W) (hWcl : closure W ⊆ closure U ∪ closure V) :
      normalTraceC1 (Ω : Set (Euc (Fin n))) F W ψ =
        normalTraceC1 (Ω : Set (Euc (Fin n))) F W φ := by
    have hnbhd : closure W ⊆ interior {x | (χ : Euc (Fin n) → ℝ) x = 1} :=
      hWcl.trans (subset_interior_iff_mem_nhdsSet.mpr hχ1)
    have heq_f : W.indicator ψ = W.indicator φ := by
      ext x; by_cases hx : x ∈ W
      · have h1 : (χ : Euc (Fin n) → ℝ) x = 1 := interior_subset (hnbhd (subset_closure hx))
        simp [hx, ψ, h1]
      · simp [hx]
    have heq_g : W.indicator (gradient ψ) = W.indicator (gradient φ) := by
      ext x; by_cases hx : x ∈ W
      · have hev : ψ =ᶠ[𝓝 x] φ :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds (hnbhd (subset_closure hx)))
            fun y hy ↦ by dsimp [ψ]; rw [interior_subset hy, one_mul]
        simp [hx, hev.gradient_eq]
      · simp [hx]
    rw [normalTraceC1_def, normalTraceC1_def, heq_f, heq_g]
  rw [← hcut U hU subset_union_left, ← hcut V hV subset_union_right]
  let hlip := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hψ_cd hψ_hc
  let u := w1pTopOfBoundedLipschitz Ω hlip
  have hrep : w1pTopRep Ω u = ψ := by
    ext x; by_cases hx : x ∈ (Ω : Set (Euc (Fin n)))
    · exact w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hlip hx
    · rw [w1pTopRep_of_notMem Ω u hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_suppΩ hm)]
  rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF hU.measurableSet hψ_cd hψ_hc hψ_suppΩ,
    ← normalTraceW1Infty_eq_normalTraceC1 Ω hF hV.measurableSet hψ_cd hψ_hc hψ_suppΩ]
  exact normalTraceW1Infty_eq_of_inter_eq Ω hF hU hV hUΩ hVΩ hA heq
    (by rw [hrep]; exact hψ_hc) (by rw [hrep]; exact hψ_suppA)

private lemma signedMeasure_restrict_eq_restrict_inter_of_isConcentratedOn {σ : SignM n}
    {E A : Set (Euc (Fin n))} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hσ : IsConcentratedOn σ E) : σ.restrict A = σ.restrict (E ∩ A) := by
  ext B hB
  rw [VectorMeasure.restrict_apply _ hA hB, VectorMeasure.restrict_apply _ (hE.inter hA) hB]
  have hsub : B ∩ (E ∩ A) ⊆ B ∩ A := inter_subset_inter_right B inter_subset_right
  have hdiff0 : σ ((B ∩ A) \ (B ∩ (E ∩ A))) = 0 := by
    refine signedMeasure_apply_eq_zero_of_variation_eq_zero ?_
    exact measure_mono_null
      (show (B ∩ A) \ (B ∩ (E ∩ A)) ⊆ Eᶜ from fun x hx hxE ↦ hx.2 ⟨hx.1.1, hxE, hx.1.2⟩)
      (isConcentratedOn_iff.mp hσ)
  have hsp := signedMeasure_apply_sdiff_add (σ := σ) (hB.inter hA) (hB.inter (hE.inter hA)) hsub
  linarith

/-- **Theorem 5.3 (measure-level localization on `A`)**: if `U, V ⋐ Ω` are open, `A ⊆ ℝ^n` is open
with `U ∩ A = V ∩ A`, and `νU, νV` represent the normal traces on `∂U` and `∂V`, then
`νU.restrict A = νV.restrict A`. -/
theorem normalTraceMeasure_restrict_eq_of_inter_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V A : Set (Euc (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n)))) (hA : IsOpen A) (heq : U ∩ A = V ∩ A)
    {νU νV : SignM n} (hνU : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U νU)
    (hνV : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F V νV) :
    νU.restrict A = νV.restrict A := by
  obtain ⟨hνU_conc, hνU_eq⟩ := hasNormalTraceMeasure_iff.mp hνU
  obtain ⟨hνV_conc, hνV_eq⟩ := hasNormalTraceMeasure_iff.mp hνV
  rw [signedMeasure_restrict_eq_restrict_inter_of_isConcentratedOn Ω.isOpen.measurableSet
      hA.measurableSet hνU_conc,
    signedMeasure_restrict_eq_restrict_inter_of_isConcentratedOn Ω.isOpen.measurableSet
      hA.measurableSet hνV_conc]
  have hΩA : IsOpen ((Ω : Set (Euc (Fin n))) ∩ A) := Ω.isOpen.inter hA
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩA
    (isConcentratedOn_restrict_self νU hΩA.measurableSet)
    (isConcentratedOn_restrict_self νV hΩA.measurableSet) fun φ hφ hcφ hsφ ↦ ?_
  have hres_int (ν : SignM n) :
      ∫ᵛ x in (Ω : Set (Euc (Fin n))) ∩ A, φ x ∂[mulRR; ν] = ∫ᵛ x, φ x ∂[mulRR; ν] := by
    have hcompl : ∫ᵛ x in ((Ω : Set (Euc (Fin n))) ∩ A)ᶜ, φ x ∂[mulRR; ν] = 0 :=
      VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsφ hm)
    have hadd := VectorMeasure.setIntegral_add_compl (μ := ν) (B := mulRR) hΩA.measurableSet
      (hφ.continuous.integrable_of_hasCompactSupport hcφ)
    rw [hcompl, add_zero] at hadd; exact hadd
  change ∫ᵛ x in (Ω : Set (Euc (Fin n))) ∩ A, φ x ∂[mulRR; νU] =
    ∫ᵛ x in (Ω : Set (Euc (Fin n))) ∩ A, φ x ∂[mulRR; νV]
  rw [hres_int νU, hres_int νV,
    ← hνU_eq φ (hφ.of_le (by simp)) hcφ (hsφ.trans inter_subset_left),
    ← hνV_eq φ (hφ.of_le (by simp)) hcφ (hsφ.trans inter_subset_left)]
  exact normalTraceC1_eq_of_inter_eq Ω hF hU hV hUΩ hVΩ hA heq (hφ.of_le (by simp))
    (hsφ.trans inter_subset_right)

/-- **Equation (5.4) (`\label{eq:localisation_meausres}`, `main.tex` lines 1987–1990)**:
if `U, V ⋐ Ω` are open, `A ⊆ ℝ^n` is open with `U ∩ A = V ∩ A`, and `νU, νV` represent the normal
traces on `∂U` and `∂V`, then `νU.restrict (frontier U ∩ A) = νV.restrict (frontier V ∩ A)`. -/
theorem normalTraceMeasure_restrict_frontier_inter_eq_of_inter_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V A : Set (Euc (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n)))) (hA : IsOpen A) (heq : U ∩ A = V ∩ A)
    {νU νV : SignM n} (hνU : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U νU)
    (hνV : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F V νV) :
    νU.restrict (frontier U ∩ A) = νV.restrict (frontier V ∩ A) := by
  have hfrU := isConcentratedOn_frontier_of_hasNormalTraceMeasure Ω hF hU.measurableSet hUΩ hνU
  have hfrV := isConcentratedOn_frontier_of_hasNormalTraceMeasure Ω hF hV.measurableSet hVΩ hνV
  rw [← signedMeasure_restrict_eq_restrict_inter_of_isConcentratedOn isClosed_frontier.measurableSet
      hA.measurableSet hfrU,
    ← signedMeasure_restrict_eq_restrict_inter_of_isConcentratedOn isClosed_frontier.measurableSet
      hA.measurableSet hfrV]
  exact normalTraceMeasure_restrict_eq_of_inter_eq Ω hF hU hV hUΩ hVΩ hA heq hνU hνV

/-- Commuted-intersection form of Equation (5.4): `νU.restrict (A ∩ frontier U) =
νV.restrict (A ∩ frontier V)`. -/
theorem normalTraceMeasure_restrict_inter_frontier_eq_of_inter_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V A : Set (Euc (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n)))) (hA : IsOpen A) (heq : U ∩ A = V ∩ A)
    {νU νV : SignM n} (hνU : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U νU)
    (hνV : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F V νV) :
    νU.restrict (A ∩ frontier U) = νV.restrict (A ∩ frontier V) := by
  rw [inter_comm A (frontier U), inter_comm A (frontier V)]
  exact normalTraceMeasure_restrict_frontier_inter_eq_of_inter_eq Ω hF hU hV hUΩ hVΩ hA heq hνU hνV

end TraceLocalization

/-! ### 2. Section 5: Maximal localization set `S(U,V)` (`main.tex` lines 2047–2058) -/

section MaximalLocalisationSet

variable {n : ℕ}

/-- **Maximal localization set** $S(U,V) = \{x \in \partial U \cap \partial V : \exists \varepsilon
> 0,\, B_\varepsilon(x) \cap U = B_\varepsilon(x) \cap V\}$ (`main.tex` line 2051). -/
def maximalLocalisationSet (U V : Set (Euc (Fin n))) : Set (Euc (Fin n)) :=
  {x ∈ frontier U ∩ frontier V | ∃ ε > 0, Metric.ball x ε ∩ U = Metric.ball x ε ∩ V}

theorem maximalLocalisationSet_def (U V : Set (Euc (Fin n))) :
    maximalLocalisationSet U V =
      {x ∈ frontier U ∩ frontier V | ∃ ε > 0, Metric.ball x ε ∩ U = Metric.ball x ε ∩ V} := (rfl)

@[grind =] theorem mem_maximalLocalisationSet {U V : Set (Euc (Fin n))} {x : Euc (Fin n)} :
    x ∈ maximalLocalisationSet U V ↔
      x ∈ frontier U ∩ frontier V ∧ ∃ ε > 0, Metric.ball x ε ∩ U = Metric.ball x ε ∩ V := Iff.rfl

theorem maximalLocalisationSet_symm (U V : Set (Euc (Fin n))) :
    maximalLocalisationSet U V = maximalLocalisationSet V U := by
  ext x; simp only [mem_maximalLocalisationSet, mem_inter_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ε, hε, heq⟩ ↦ ⟨⟨h2, h1⟩, ε, hε, heq.symm⟩,
    fun ⟨⟨h1, h2⟩, ε, hε, heq⟩ ↦ ⟨⟨h2, h1⟩, ε, hε, heq.symm⟩⟩

theorem maximalLocalisationSet_subset_frontier_left (U V : Set (Euc (Fin n))) :
    maximalLocalisationSet U V ⊆ frontier U := fun _ hx ↦ hx.1.1

theorem maximalLocalisationSet_subset_frontier_right (U V : Set (Euc (Fin n))) :
    maximalLocalisationSet U V ⊆ frontier V := fun _ hx ↦ hx.1.2

/-- Maximality of `maximalLocalisationSet U V` (`main.tex` lines 2053–2055): for any open set `A`
with `A ∩ U = A ∩ V`, `A ∩ frontier U ∩ frontier V ⊆ maximalLocalisationSet U V`. -/
theorem inter_frontier_subset_maximalLocalisationSet {U V A : Set (Euc (Fin n))} (hA : IsOpen A)
    (heq : A ∩ U = A ∩ V) :
    A ∩ frontier U ∩ frontier V ⊆ maximalLocalisationSet U V := by
  rintro x ⟨⟨hxA, hxU⟩, hxV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA x hxA
  refine ⟨⟨hxU, hxV⟩, ε, hε, ?_⟩
  calc Metric.ball x ε ∩ U = (Metric.ball x ε ∩ A) ∩ U := by rw [inter_eq_left.mpr hball]
    _ = Metric.ball x ε ∩ (A ∩ U) := inter_assoc _ _ _
    _ = Metric.ball x ε ∩ (A ∩ V) := by rw [heq]
    _ = (Metric.ball x ε ∩ A) ∩ V := (inter_assoc _ _ _).symm
    _ = Metric.ball x ε ∩ V := by rw [inter_eq_left.mpr hball]

/-- Realization of `maximalLocalisationSet U V` by a single open localization neighborhood
$\widetilde{A} = \bigcup_{x \in S(U,V)} B_{\varepsilon_x}(x)$ (`main.tex` lines 2056–2058). -/
theorem exists_isOpen_maximalLocalisationSet {U V : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) :
    ∃ A : Set (Euc (Fin n)), IsOpen A ∧ A ∩ U = A ∩ V ∧
      A ∩ frontier U ∩ frontier V = maximalLocalisationSet U V ∧
      A ∩ frontier U = maximalLocalisationSet U V ∧
      A ∩ frontier V = maximalLocalisationSet U V := by
  let S := maximalLocalisationSet U V
  let r : S → ℝ := fun x ↦ x.2.2.choose
  have hr_pos (x : S) : 0 < r x := x.2.2.choose_spec.1
  have hr_eq (x : S) : Metric.ball x.1 (r x) ∩ U = Metric.ball x.1 (r x) ∩ V :=
    x.2.2.choose_spec.2
  let A : Set (Euc (Fin n)) := ⋃ x : S, Metric.ball x.1 (r x)
  have hA_open : IsOpen A := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hA_eq : A ∩ U = A ∩ V := by
    ext y
    simp only [A, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨x, hyx⟩, hyU⟩
      exact ⟨⟨x, hyx⟩, (show y ∈ Metric.ball x.1 (r x) ∩ V by rw [← hr_eq x]; exact ⟨hyx, hyU⟩).2⟩
    · rintro ⟨⟨x, hyx⟩, hyV⟩
      exact ⟨⟨x, hyx⟩, (show y ∈ Metric.ball x.1 (r x) ∩ U by rw [hr_eq x]; exact ⟨hyx, hyV⟩).2⟩
  have hA_inter : A ∩ frontier U ∩ frontier V = S := by
    refine Subset.antisymm (inter_frontier_subset_maximalLocalisationSet hA_open hA_eq) ?_
    intro x hx
    exact ⟨⟨mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩, hx.1.1⟩, hx.1.2⟩
  have hfr_eq : A ∩ frontier U = A ∩ frontier V :=
    frontier_inter_eq_of_inter_eq hU hV hA_open (by rwa [inter_comm U A, inter_comm V A])
  have hA_frU : A ∩ frontier U = S := by
    rw [← hA_inter]; ext y; constructor
    · intro hy; exact ⟨hy, (show y ∈ A ∩ frontier V by rw [← hfr_eq]; exact hy).2⟩
    · intro hy; exact hy.1
  have hA_frV : A ∩ frontier V = S := hfr_eq.symm.trans hA_frU
  exact ⟨A, hA_open, hA_eq, hA_inter, hA_frU, hA_frV⟩

/-- For open sets `U, V`, `maximalLocalisationSet U V` is Borel measurable. -/
theorem measurableSet_maximalLocalisationSet {U V : Set (Euc (Fin n))} (hU : IsOpen U)
    (hV : IsOpen V) : MeasurableSet (maximalLocalisationSet U V) := by
  obtain ⟨A, hA_open, -, -, hA_frU, -⟩ := exists_isOpen_maximalLocalisationSet hU hV
  rw [← hA_frU]
  exact hA_open.measurableSet.inter isClosed_frontier.measurableSet

/-- **Measure-level localization on the maximal localization set `S(U,V)` (`main.tex` lines
2047–2058)**: if `U, V ⋐ Ω` are open and `νU, νV` represent the normal traces on `∂U` and `∂V`,
then `νU.restrict (maximalLocalisationSet U V) = νV.restrict (maximalLocalisationSet U V)`. -/
theorem normalTraceMeasure_restrict_maximalLocalisationSet_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U V : Set (Euc (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n)))) {νU νV : SignM n}
    (hνU : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U νU)
    (hνV : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F V νV) :
    νU.restrict (maximalLocalisationSet U V) = νV.restrict (maximalLocalisationSet U V) := by
  obtain ⟨A, hA_open, hA_eq, -, hA_frU, hA_frV⟩ := exists_isOpen_maximalLocalisationSet hU hV
  conv_lhs => rw [← hA_frU]
  conv_rhs => rw [← hA_frV]
  exact normalTraceMeasure_restrict_inter_frontier_eq_of_inter_eq Ω hF hU hV hUΩ hVΩ hA_open
    (by rwa [inter_comm U A, inter_comm V A]) hνU hνV

end MaximalLocalisationSet

/-! ### 3. Section 6.2: Theorem 6.7 — Normal trace induces a Cauchy flux
(`\label{prop:flux_sufficiency}`) -/

section CauchyFluxSufficiency

variable {n : ℕ}

/-- **Cauchy flux induced by the normal trace of $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}
(\Omega)$ (Equations (6.19)–(6.20), `\label{eq:sufficiency_local}`,
`\label{eq:sufficiency_global}`)**: for an open set `U` whose normal trace is represented by a
measure `ν`, returns `ν S`; otherwise, returns
$\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial U}$ when `S = frontier U` and
`0` elsewhere. -/
noncomputable def normalTraceCauchyFlux (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U S : Set (Euc (Fin n))) : ℝ := by
  classical
  exact if h : ∃ ν : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν then
    h.choose S
  else if S = frontier U then
    normalTraceW1Infty Ω F U (w1pTopOne Ω)
  else 0

theorem normalTraceCauchyFlux_def (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U S : Set (Euc (Fin n))) :
    normalTraceCauchyFlux Ω F U S =
      (by
        classical
        exact if h : ∃ ν : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν then
          h.choose S
        else if S = frontier U then
          normalTraceW1Infty Ω F U (w1pTopOne Ω)
        else 0) := (rfl)

/-- Equation (6.19): whenever `ν` represents the normal trace on `∂U`,
`normalTraceCauchyFlux Ω F U S = ν S`. -/
theorem normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    {U S : Set (Euc (Fin n))} {ν : SignM n}
    (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν) :
    normalTraceCauchyFlux Ω F U S = ν S := by
  classical
  rw [normalTraceCauchyFlux_def, dite_eq_left ⟨ν, hν⟩]
  exact congrArg (fun τ : SignM n ↦ τ S) ((⟨ν, hν⟩ : ∃ τ, _).choose_spec.unique Ω.isOpen hν)

/-- Equation (6.20) consistency (`main.tex` lines 2454–2456, 2464–2465): for any open `U ⋐ Ω`,
`normalTraceCauchyFlux Ω F U (frontier U) = normalTraceW1Infty Ω F U (w1pTopOne Ω)`. -/
theorem normalTraceCauchyFlux_frontier_eq_normalTraceW1Infty (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) :
    normalTraceCauchyFlux Ω F U (frontier U) = normalTraceW1Infty Ω F U (w1pTopOne Ω) := by
  classical
  rw [normalTraceCauchyFlux_def]
  by_cases h : ∃ ν : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν
  · rw [dite_eq_left h]
    obtain ⟨ν, hν⟩ := h
    have huniq : (⟨ν, hν⟩ : ∃ τ, _).choose = ν :=
      (⟨ν, hν⟩ : ∃ τ, _).choose_spec.unique Ω.isOpen hν
    rw [huniq, normalTraceW1Infty_eq_integral_of_hasNormalTraceMeasure Ω hF hU.measurableSet hUΩ hν
        (w1pTopOne Ω), w1pTopRep_w1pTopOne]
    have hfr := isConcentratedOn_frontier_of_hasNormalTraceMeasure Ω hF hU.measurableSet hUΩ hν
    have hΩ_ae : (Ω : Set (Euc (Fin n))).indicator (1 : Euc (Fin n) → ℝ) =ᵐ[ν.variation]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (isConcentratedOn_iff.mp (hasNormalTraceMeasure_iff.mp hν).1)] with x hx
      simp [not_not.mp hx]
    rw [VectorMeasure.integral_congr_ae hΩ_ae, VectorMeasure.integral_const, mul_apply', one_mul]
    have hcompl0 : ν (frontier U)ᶜ = 0 :=
      signedMeasure_apply_eq_zero_of_variation_eq_zero (isConcentratedOn_iff.mp hfr)
    have hsp := signedMeasure_apply_sdiff_add (σ := ν) (A := univ) (B := frontier U)
      MeasurableSet.univ isClosed_frontier.measurableSet (subset_univ _)
    rw [compl_eq_univ_sdiff] at hcompl0
    linarith
  · rw [dite_eq_right h, ite_eq_left rfl]

/-- Balance law for `normalTraceCauchyFlux` (`main.tex` lines 2462–2463): for every open `U ⋐ Ω`,
`normalTraceCauchyFlux Ω F U (frontier U) = -(divMeasure Ω F) U`. -/
theorem normalTraceCauchyFlux_frontier (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) :
    normalTraceCauchyFlux Ω F U (frontier U) = -(divMeasure (Ω : Set (Euc (Fin n))) F) U := by
  rw [normalTraceCauchyFlux_frontier_eq_normalTraceW1Infty Ω hF hU hUΩ,
    normalTraceW1Infty_w1pTopOne Ω hF U]

/-- On every adapted open set `U ∈ adaptedOpenClass Ω μ` with `F.variation ≤ μ`, the normal trace
of `F` on `∂U` is represented by a unique signed Radon measure (`main.tex` lines 2467–2469). -/
theorem existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {μ : Measure (Euc (Fin n))} (hFμ : F.variation ≤ μ) {U : Set (Euc (Fin n))}
    (hU : U ∈ adaptedOpenClass (Ω : Set (Euc (Fin n))) μ) :
    ∃! ν : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν := by
  obtain ⟨hU_open, hUΩ, hlim_μ⟩ := mem_adaptedOpenClass.mp hU
  have hvar_le : (anzellottiPairingFrontierDist Ω F U).variation ≤ μ :=
    (variation_anzellottiPairingFrontierDist_le Ω hF hU_open.measurableSet).trans
      (Measure.restrict_le_self.trans hFμ)
  have hlim : collarLimInf (anzellottiPairingFrontierDist Ω F U).variation U < ⊤ :=
    (collarLimInf_mono hvar_le U).trans_lt hlim_μ
  obtain ⟨ν, hν, -, -, huniq⟩ :=
    existsUnique_hasNormalTraceMeasure_of_collarLimInf_lt_top Ω hF hU_open hUΩ hlim
  exact ⟨ν, hν, huniq⟩

private lemma polarDecomposition_ae_loc (ν : SignM n) :
    ∃ D₁ : Euc (Fin n) → ℝ, Measurable D₁ ∧ (∀ x, |D₁ x| = 1) ∧
      ν.variation.withDensityᵥ D₁ = ν := by
  let m := ν.variation; let g_rn := ν.rnDeriv m
  have hg_meas : Measurable g_rn := SignedMeasure.measurable_rnDeriv ν m
  let A₁ : Set (Euc (Fin n)) := {x | |g_rn x| = 1}
  have hA₁ : MeasurableSet A₁ :=
    (continuous_abs.measurable.comp hg_meas) (measurableSet_singleton 1)
  classical
  let D₁ : Euc (Fin n) → ℝ := A₁.piecewise g_rn (fun _ ↦ 1)
  have hD₁_ae : D₁ =ᵐ[m] g_rn :=
    ((VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν).mono fun x hx ↦ by
      rwa [VectorMeasure.scalarRNDeriv_real, Real.norm_eq_abs] at hx).mono
      fun x (hx : x ∈ A₁) ↦ by simp [D₁, hx]
  refine ⟨D₁, hg_meas.piecewise hA₁ measurable_const, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ A₁
    · simp only [D₁, piecewise_eq_of_mem _ _ _ hx]; exact hx
    · simp [D₁, hx]
  · rw [WithDensityᵥEq.congr_ae hD₁_ae]
    exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation ν m Measure.AbsolutelyContinuous.rfl

private lemma variation_le_of_forall_c1_abs_integral_le (Ω : Opens (Euc (Fin n))) {ν : SignM n}
    {m : Measure (Euc (Fin n))} [IsFiniteMeasure m]
    (hν_conc : IsConcentratedOn ν (Ω : Set (Euc (Fin n))))
    (hbound : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Euc (Fin n))) → |∫ᵛ x, φ x ∂[mulRR; ν]| ≤ ∫ x, |φ x| ∂m) :
    ν.variation ≤ m := by
  refine (measure_le_restrict_of_forall_nonneg_integral_le Ω.isOpen
    (isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hν_conc)
    fun φ hφ hcφ hsφ hφ0 ↦ ?_).trans Measure.restrict_le_self
  obtain ⟨D₁, hD₁_meas, hD₁_abs, hν_rec⟩ := polarDecomposition_ae_loc ν
  have hD₁_int : Integrable D₁ ν.variation := Integrable.of_bound hD₁_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
  have hφ_int_ν : Integrable φ ν.variation := hφ.integrable_of_hasCompactSupport hcφ
  have hφ_int_m : Integrable φ m := hφ.integrable_of_hasCompactSupport hcφ
  have hφD_int : Integrable (fun x ↦ φ x * D₁ x) ν.variation :=
    hφ_int_ν.mul_bdd hD₁_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
  have hlhs_eq : ∫ x, φ x ∂ν.variation = ∫ᵛ x, (φ x * D₁ x) ∂[mulRR; ν] := by
    conv_rhs => rw [← hν_rec]
    rw [VectorMeasure.integral_mul_withDensityᵥ hD₁_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, ← abs_mul_abs_self (D₁ x), hD₁_abs x, mul_one, mul_one]
  obtain ⟨Mφ, hMφ⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hφ_le_M (x : Euc (Fin n)) : |φ x| ≤ max Mφ 0 :=
    (Real.norm_eq_abs _).symm.trans_le ((hMφ ⟨x, rfl⟩).trans (le_max_left _ _))
  let θ : ℝ → ℝ := fun t ↦ Real.sin ((Real.pi / 2) * t)
  have hθ_cd : ContDiff ℝ ∞ θ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hθ_deriv (t : ℝ) : HasDerivAt θ ((Real.pi / 2) * Real.cos ((Real.pi / 2) * t)) t := by
    simpa [θ, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin ((Real.pi / 2) * t)).comp t ((hasDerivAt_id t).const_mul (Real.pi / 2))
  have hθ_lip : LipschitzWith (Real.toNNReal (Real.pi / 2)) θ :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hθ_deriv t).differentiableAt) fun t ↦ by
      rw [(hθ_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul,
        abs_of_pos (half_pos Real.pi_pos), Real.coe_toNNReal _ (half_pos Real.pi_pos).le]
      exact mul_le_of_le_one_right (half_pos Real.pi_pos).le (Real.abs_cos_le_one _)
  have hθ_fix {a : ℝ} (ha : |a| = 1) : θ a = a := by
    rcases abs_eq (zero_le_one' ℝ) |>.mp ha with rfl | rfl <;> simp [θ]
  obtain ⟨δ, hδ, hδΩ⟩ := hcφ.isCompact.exists_cthickening_subset_open Ω.isOpen hsφ
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let C₁ : ℝ := 3 * (m.real univ + ν.variation.real univ + 1)
  have hC₁ : 0 < C₁ := by positivity
  let ε₁ : ℝ := min 1 (η / C₁)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hη hC₁)
  obtain ⟨φt, -, hφt_dist⟩ := hφ.exists_testFunction_dist_le (Ω := Ω) hcφ.isCompact subset_rfl
    hδ hδΩ hε₁_pos
  have hφt_err (x : Euc (Fin n)) : |(φt : Euc (Fin n) → ℝ) x - φ x| ≤ ε₁ := by
    simpa [Real.dist_eq] using hφt_dist x
  have hφt_abs (x : Euc (Fin n)) : |(φt : Euc (Fin n) → ℝ) x| ≤ max Mφ 0 + 1 := by
    have h1 := abs_sub_abs_le_abs_sub ((φt : Euc (Fin n) → ℝ) x) (φ x)
    linarith [hφt_err x, hφ_le_M x, min_le_left (1 : ℝ) (η / C₁)]
  let C₂ : ℝ := 3 * (max Mφ 0 + 1) * (Real.pi + 1)
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨g₀, hcg₀, hg₀_cd, hg₀_err⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
    (memLp_one_iff_integrable.mpr hD₁_int) (div_pos hη hC₂)
  let ψ : Euc (Fin n) → ℝ := fun x ↦ (φt : Euc (Fin n) → ℝ) x * θ (g₀ x)
  have hψ_cd : ContDiff ℝ 1 ψ := ((φt.contDiff.mul (hθ_cd.comp hg₀_cd)).of_le (by simp))
  have hψ_hc : HasCompactSupport ψ := φt.hasCompactSupport.mul_right
  have hψ_supp : tsupport ψ ⊆ (Ω : Set (Euc (Fin n))) :=
    tsupport_mul_subset_left.trans φt.tsupport_subset
  have hψ_bound : |∫ᵛ x, ψ x ∂[mulRR; ν]| ≤ ∫ x, φ x ∂m + η / 3 := by
    refine (hbound ψ hψ_cd hψ_hc hψ_supp).trans ?_
    have h1 : ∫ x, |ψ x| ∂m ≤ ∫ x, (φ x + ε₁) ∂m := by
      refine integral_mono (hψ_cd.continuous.abs.integrable_of_hasCompactSupport hψ_hc.abs)
        (hφ_int_m.add (integrable_const ε₁)) fun x ↦ ?_
      have hψ_le : |ψ x| ≤ |(φt : Euc (Fin n) → ℝ) x| := by
        dsimp [ψ]; rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have h2 := abs_sub_abs_le_abs_sub ((φt : Euc (Fin n) → ℝ) x) (φ x)
      rw [abs_of_nonneg (hφ0 x)] at h2
      linarith [hφt_err x]
    rw [integral_add hφ_int_m (integrable_const ε₁), integral_const, smul_eq_mul] at h1
    have hεm : m.real univ * ε₁ ≤ η / 3 := by
      have hm_le : 3 * m.real univ ≤ C₁ := by
        dsimp [C₁]; linarith [measureReal_nonneg (μ := ν.variation) (s := univ)]
      calc m.real univ * ε₁ ≤ m.real univ * (η / C₁) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg
        _ = (3 * m.real univ / C₁) * (η / 3) := by ring
        _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right ((div_le_one hC₁).mpr hm_le) (by positivity)
        _ = η / 3 := one_mul _
    linarith
  have hnorm_sub_int : ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation ≤ η / C₂ := by
    have hmeas_sub : AEStronglyMeasurable (D₁ - g₀) ν.variation :=
      (hD₁_meas.sub hg₀_cd.continuous.measurable).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_sub] at hg₀_err
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_err
    rwa [ENNReal.toReal_ofReal (div_pos hη hC₂).le,
      ← integral_norm_eq_lintegral_eNorm hmeas_sub] at h1
  have hrem_bound : |∫ᵛ x, (φ x * D₁ x - ψ x) ∂[mulRR; ν]| ≤ 2 * η / 3 := by
    rw [← hν_rec, VectorMeasure.integral_mul_withDensityᵥ hD₁_int]
    have hψ_int_ν : Integrable ψ ν.variation :=
      hψ_cd.continuous.integrable_of_hasCompactSupport hψ_hc
    have hsub_int : Integrable (fun x ↦ (φ x * D₁ x - ψ x) * D₁ x) ν.variation :=
      (hφD_int.sub hψ_int_ν).mul_bdd hD₁_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
    have hdg_int : Integrable (fun x ↦ (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖)
        ν.variation :=
      (hD₁_int.sub (hg₀_cd.continuous.integrable_of_hasCompactSupport hcg₀)).norm.const_mul _
    have hrhs_int : Integrable (fun x ↦ ε₁ + (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖)
        ν.variation := (integrable_const ε₁).add hdg_int
    have hpt : ∀ x, ‖(φ x * D₁ x - ψ x) * D₁ x‖ ≤
        ε₁ + (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, hD₁_abs x, mul_one]
      have hdecomp : φ x * D₁ x - ψ x =
          (φ x - (φt : Euc (Fin n) → ℝ) x) * D₁ x +
            (φt : Euc (Fin n) → ℝ) x * (D₁ x - θ (g₀ x)) := by dsimp [ψ]; ring
      rw [hdecomp]
      have hterm1 : |(φ x - (φt : Euc (Fin n) → ℝ) x) * D₁ x| ≤ ε₁ := by
        rw [abs_mul, hD₁_abs x, mul_one, abs_sub_comm]; exact hφt_err x
      have hterm2 : |(φt : Euc (Fin n) → ℝ) x * (D₁ x - θ (g₀ x))| ≤
          (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖ := by
        rw [abs_mul, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul (hφt_abs x) ?_ (abs_nonneg _) (by positivity)
        have hl := hθ_lip.dist_le_mul (D₁ x) (g₀ x)
        rwa [Real.coe_toNNReal _ (half_pos Real.pi_pos).le, Real.dist_eq, Real.dist_eq,
          hθ_fix (hD₁_abs x)] at hl
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hint_le : |∫ x, (φ x * D₁ x - ψ x) * D₁ x ∂ν.variation| ≤
        ν.variation.real univ * ε₁ +
          (max Mφ 0 + 1) * (Real.pi / 2) * ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono hsub_int.norm hrhs_int hpt).trans_eq ?_)
      rw [integral_add (integrable_const ε₁) hdg_int, integral_const, smul_eq_mul,
        integral_const_mul]
    have h1 : ν.variation.real univ * ε₁ ≤ η / 3 := by
      have hv_le : 3 * ν.variation.real univ ≤ C₁ := by
        dsimp [C₁]; linarith [measureReal_nonneg (μ := m) (s := univ)]
      calc ν.variation.real univ * ε₁ ≤ ν.variation.real univ * (η / C₁) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg
        _ = (3 * ν.variation.real univ / C₁) * (η / 3) := by ring
        _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right ((div_le_one hC₁).mpr hv_le) (by positivity)
        _ = η / 3 := one_mul _
    have h2 : (max Mφ 0 + 1) * (Real.pi / 2) * ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation ≤ η / 3 := by
      calc (max Mφ 0 + 1) * (Real.pi / 2) * ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation
          ≤ (max Mφ 0 + 1) * (Real.pi / 2) * (η / C₂) :=
            mul_le_mul_of_nonneg_left hnorm_sub_int (by positivity)
        _ ≤ (max Mφ 0 + 1) * (Real.pi + 1) * (η / C₂) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [Real.pi_pos]) (by positivity))
              (by positivity)
        _ = η / 3 := by dsimp [C₂]; field_simp [hC₂.ne']
    linarith
  have hsplit : ∫ᵛ x, (φ x * D₁ x) ∂[mulRR; ν] =
      ∫ᵛ x, ψ x ∂[mulRR; ν] + ∫ᵛ x, (φ x * D₁ x - ψ x) ∂[mulRR; ν] := by
    have hψi : ν.Integrable ψ := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_hc
    have hsubi : ν.Integrable (fun x ↦ φ x * D₁ x - ψ x) := hφD_int.sub hψi
    have hadd := VectorMeasure.integral_fun_add (B := mulRR) hψi hsubi
    have heq1 : (fun x ↦ ψ x + (φ x * D₁ x - ψ x)) = fun x ↦ φ x * D₁ x := funext fun _ ↦ by ring
    rw [heq1] at hadd; exact hadd
  rw [hlhs_eq, hsplit]
  linarith [le_abs_self (∫ᵛ x, ψ x ∂[mulRR; ν]), le_abs_self (∫ᵛ x, (φ x * D₁ x - ψ x) ∂[mulRR; ν]),
    hψ_bound, hrem_bound]

/-- **Total-variation domination by every collar weak-* limit (`main.tex` lines 2471–2488)**:
for `F ∈ DM^ext(Ω)`, `F.variation ≤ μ`, open `U ⋐ Ω`, normal trace measure `ν`, and any collar
weak-* limit `ν_μ` of `μ` on `U`, `ν.variation ≤ ν_μ`. -/
theorem variation_le_of_hasNormalTraceMeasure_of_isCollarWeakStarLimit (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hFμ : F.variation ≤ μ)
    {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {ν : SignM n}
    (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν)
    {ν_μ : Measure (Euc (Fin n))}
    (hνμ : IsCollarWeakStarLimit (Ω : Set (Euc (Fin n))) μ U ν_μ) :
    ν.variation ≤ ν_μ := by
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hνμ
  obtain ⟨hν_conc, hν_eq⟩ := hasNormalTraceMeasure_iff.mp hν
  let _ := hweak.isFiniteMeasure
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall fun k ↦ mem_Ioi.mpr (hε_pos k))
  refine variation_le_of_forall_c1_abs_integral_le Ω hν_conc fun φ hφ hcφ hsφ ↦ ?_
  let hlip := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hφ hcφ
  let u := w1pTopOfBoundedLipschitz Ω hlip
  let σ : ℕ → SignM n := fun k ↦
    (ε k)⁻¹ • (anzellottiPairingFrontierDist Ω F U).restrict (U \ closure (parallelSet U (ε k)))
  have ht_lhs : Tendsto (fun k ↦ |∫ᵛ x, φ x ∂[mulRR; σ k]|) atTop
      (𝓝 |∫ᵛ x, φ x ∂[mulRR; ν]|) := by
    rw [← hν_eq φ hφ hcφ hsφ,
      ← normalTraceW1Infty_eq_normalTraceC1 Ω hF hU.measurableSet hφ hcφ hsφ]
    refine (continuous_abs.tendsto _).comp
      (((tendsto_averaged_collar_anzellottiPairingFrontierDist Ω hF hU hUΩ u).comp hε_gt).congr
        fun k ↦ ?_)
    dsimp [σ]
    rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    congr 1
    exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hlip (hUΩ.subset hx.1)
  have ht_rhs : Tendsto (fun k ↦ ∫ x, |φ x| ∂(collarScaledMeasure (Ω : Set _) μ U (ε k))) atTop
      (𝓝 (∫ x, |φ x| ∂ν_μ)) :=
    hweak.tendsto_integral hφ.continuous.abs hcφ.abs
      ((tsupport_comp_subset abs_zero φ).trans hsφ)
  refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun k ↦ ?_)
  have hcm : MeasurableSet (U \ closure (parallelSet U (ε k))) :=
    (hU.sdiff isClosed_closure).measurableSet
  have hvar_le : (σ k).variation ≤ collarScaledMeasure (Ω : Set (Euc (Fin n))) μ U (ε k) := by
    dsimp [σ]
    rw [VectorMeasure.variation_smul, VectorMeasure.variation_restrict hcm, collarScaledMeasure_def,
      inter_eq_right.mpr (sdiff_subset.trans hUΩ.subset)]
    have hsc : (‖(ε k)⁻¹‖₊ : ℝ≥0∞) = ENNReal.ofReal (ε k)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos k).le)]
    refine Measure.le_intro fun B _ _ ↦ ?_
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, hsc]
    exact mul_le_mul_of_nonneg_left
      ((Measure.restrict_mono subset_rfl
        ((variation_anzellottiPairingFrontierDist_le Ω hF hU.measurableSet).trans
          (Measure.restrict_le_self.trans hFμ))) B) zero_le
  have hfin_col : IsFiniteMeasure (collarScaledMeasure (Ω : Set (Euc (Fin n))) μ U (ε k)) := by
    refine ⟨?_⟩
    rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint_norm : |∫ᵛ x, φ x ∂[mulRR; σ k]| ≤ ∫ x, |φ x| ∂(σ k).variation := by
    have h1 := VectorMeasure.norm_integral_le_integral_norm (B := mulRR) (μ := σ k) (f := φ)
    have hmul : ‖mulRR‖ ≤ 1 := by simp
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    calc ‖mulRR‖ * ∫ x, |φ x| ∂(σ k).variation
        ≤ 1 * ∫ x, |φ x| ∂(σ k).variation :=
          mul_le_mul_of_nonneg_right hmul (integral_nonneg fun _ ↦ abs_nonneg _)
      _ = ∫ x, |φ x| ∂(σ k).variation := one_mul _
  exact hint_norm.trans (integral_mono_measure hvar_le (ae_of_all _ fun _ ↦ abs_nonneg _)
    (hφ.continuous.abs.integrable_of_hasCompactSupport hcφ.abs))

/-- **Theorem 6.7 (`\label{prop:flux_sufficiency}`, `main.tex` lines 2446–2489)**: for any
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ and any finite nonnegative Radon measure
$\mu$ concentrated on $\Omega$ with $|\mathbf{F}| \le \mu$, `normalTraceCauchyFlux Ω F` is a
Cauchy flux in the sense of Definition 6.4 with source $\sigma = -\mathrm{div}\,\mathbf{F}$ and
dominating measure $\mu$. -/
theorem isCauchyFlux_normalTraceCauchyFlux (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin n))))
    (hFμ : F.variation ≤ μ) :
    IsCauchyFlux (Ω : Set (Euc (Fin n))) (-divMeasure (Ω : Set (Euc (Fin n))) F) μ
      (normalTraceCauchyFlux Ω F) := by
  refine isCauchyFlux_iff.mpr ⟨Ω.isOpen, (isConcentratedOn_divMeasure _ _).neg, hμ_conc,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro U hU hUΩ
    rw [neg_apply]
    exact normalTraceCauchyFlux_frontier Ω hF hU hUΩ
  · intro U hU S T hS hT _ _ hdisj
    obtain ⟨ν, hν, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hF hFμ hU
    rw [normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν,
      normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν,
      normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν,
      ν.of_union hdisj hS hT]
  · intro U hU V hV A hA _ heq
    obtain ⟨νU, hνU, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hF hFμ hU
    obtain ⟨νV, hνV, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hF hFμ hV
    have hres := normalTraceMeasure_restrict_inter_frontier_eq_of_inter_eq Ω hF
      (mem_adaptedOpenClass.mp hU).1 (mem_adaptedOpenClass.mp hV).1
      (mem_adaptedOpenClass.mp hU).2.1 (mem_adaptedOpenClass.mp hV).2.1
      hA (by rwa [inter_comm U A, inter_comm V A]) hνU hνV
    have heval := congrArg (fun τ : SignM n ↦ τ univ) hres
    rw [VectorMeasure.restrict_apply _ (hA.measurableSet.inter isClosed_frontier.measurableSet)
        MeasurableSet.univ,
      VectorMeasure.restrict_apply _ (hA.measurableSet.inter isClosed_frontier.measurableSet)
        MeasurableSet.univ, univ_inter, univ_inter] at heval
    rw [normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hνU,
      normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hνV, heval]
  · intro U hU ν_μ hνμ S _ _
    obtain ⟨ν, hν, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hF hFμ hU
    have hvar := variation_le_of_hasNormalTraceMeasure_of_isCollarWeakStarLimit Ω hF hFμ
      (mem_adaptedOpenClass.mp hU).1 (mem_adaptedOpenClass.mp hU).2.1 hν hνμ
    let _ := hνμ.isFiniteMeasure
    rw [normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν]
    have h1 := ENNReal.toReal_mono (measure_ne_top ν_μ S)
      ((ν.eNorm_measure_le_variation S).trans (hvar S))
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- Compatibility of `cauchyFluxMeasure` with the normal trace measure: for any
`U ∈ adaptedOpenClass Ω μ` with normal trace measure `ν`,
`cauchyFluxMeasure Ω (normalTraceCauchyFlux Ω F) U = ν`. -/
theorem cauchyFluxMeasure_normalTraceCauchyFlux (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin n))))
    (hFμ : F.variation ≤ μ) {U : Set (Euc (Fin n))}
    (hU : U ∈ adaptedOpenClass (Ω : Set (Euc (Fin n))) μ) {ν : SignM n}
    (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν) :
    cauchyFluxMeasure (Ω : Set (Euc (Fin n))) (normalTraceCauchyFlux Ω F) U = ν := by
  have hℱ := isCauchyFlux_normalTraceCauchyFlux Ω hF hμ_conc hFμ
  have hfr_conc := isConcentratedOn_frontier_of_hasNormalTraceMeasure Ω hF
    (mem_adaptedOpenClass.mp hU).1.measurableSet (mem_adaptedOpenClass.mp hU).2.1 hν
  ext B hB
  rw [cauchyFluxMeasure_apply_eq_inter_frontier hℱ hU hB,
    normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν]
  have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hdiff0 : ν (B \ frontier U) = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero <|
      measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hfr_conc)
  have hsp := signedMeasure_apply_sdiff_add (σ := ν) hB (hB.inter hfr) inter_subset_left
  have hsdiff_eq : B \ (B ∩ frontier U) = B \ frontier U := by ext x; simp
  rw [hsdiff_eq, hdiff0, add_zero] at hsp
  exact hsp

end CauchyFluxSufficiency

end Papers.arxiv_2410_09214

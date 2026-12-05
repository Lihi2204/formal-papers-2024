module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.ExtendedTraceApprox
public import Papers.arxiv_2410_09214.GlobalExistence
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Extended Localization, Extended Normal-Trace Measures, and Solution Characterization

This module formalizes Theorem 10.5 (`\label{thm:localisation_extended}`,
`\label{eq:localisation_meausres2}`, `main.tex` lines 4620–4645) and the Hahn–Banach solution
characterization from Section 11 (`main.tex` lines 4876–4884) of Gui-Qiang G. Chen, Christopher
Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy
Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Theorem 10.5 & Extended Normal Trace Measures (`\label{thm:localisation_extended}`,
  `\label{eq:localisation_meausres2}`, `main.tex` lines 4620–4645)**:
  `normalTraceW1Infty_eq_of_inter_eq_of_tsupport_subset`,
  `normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_of_inter_eq`,
  `HasExtendedNormalTraceMeasure`, `HasExtendedNormalTraceMeasure.unique`,
  `hasExtendedNormalTraceMeasure_iff_eq_divMeasure_univ_sub`,
  `normalTraceW1Infty_eq_integral_of_hasExtendedNormalTraceMeasure`,
  `extendedNormalTraceMeasure_apply_frontier_eq_neg_divMeasure`,
  `hasExtendedNormalTraceMeasure_iff_hasNormalTraceMeasure`,
  `extendedNormalTraceMeasure_restrict_inter_frontier_eq`,
  `exists_hasNormalTraceMeasure_zero_not_hasExtendedNormalTraceMeasure_self`,
  `exists_extended_balance_law_missing_minus_counterexample_dim_two`.
- **Section 11 Hahn–Banach solution characterization (`main.tex` lines 4876–4884)**:
  `gradientTestMap`, `exists_continuousLinearMap_of_isExtendedDivMeasure_neg_divMeasure_eq`,
  `exists_isExtendedDivMeasure_of_extension_gradientTestMap`,
  `isExtendedDivMeasure_and_neg_divMeasure_eq_iff_exists_extension`.

## Formalization notes

- **Ambient boundary concentration (`main.tex` lines 4639–4682)**: when $U \subseteq \Omega$
  reaches $\partial\Omega$ (e.g. $U = \Omega = B_1(0) \subset \mathbb{R}^2$), $\partial U$ meets
  $\partial\Omega$, so Definition 2.4's interior-$C_{\mathrm{c}}^1(\Omega)$ trace measure
  vanishes identically at $U = \Omega$ (`HasNormalTraceMeasure Ω F Ω 0`), whereas Section 10's
  extended normal trace satisfies $\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega
  \rangle_{\partial\Omega} = -(\mathrm{div}\,\mathbf{F})(\Omega) \neq 0$
  (`exists_hasNormalTraceMeasure_zero_not_hasExtendedNormalTraceMeasure_self`). Testing against
  $C_{\mathrm{c}}^1(\mathbb{R}^n)$ (`HasExtendedNormalTraceMeasure`) concentrates $(\mathbf{F}
  \cdot \nu)_{\partial U}$ on $\partial U \subseteq \overline{\Omega}$ and coincides with
  `HasNormalTraceMeasure` whenever $U \Subset \Omega$
  (`hasExtendedNormalTraceMeasure_iff_hasNormalTraceMeasure`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ContDiff Distributions ENNReal
  MeasureTheory NNReal RealInnerProductSpace Topology Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 2. Theorem 10.5 (`\label{thm:localisation_extended}`): Extended Localization and
Extended Normal-Trace Measures -/

section ExtendedLocalization
variable {n : ℕ}

private lemma signedMeasure_apply_eq_zero_of_variation_eq_zero_ext {σ : SignM n}
    {E : Set (Euc (Fin n))} (h0 : σ.variation E = 0) : σ E = 0 :=
  eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (σ.eNorm_measure_le_variation E).trans_eq h0

/-- **Theorem 10.5 (`\label{thm:localisation_extended}`, `main.tex` lines 4620–4645)**:
for any $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, Borel sets $U, V \subseteq
\mathbb{R}^n$, open $A \subseteq \mathbb{R}^n$ with $U \cap A = V \cap A$, and $u \in
W^{1,\infty}(\Omega)$ whose canonical representative has topological support inside $A$,
$\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U} =
\langle \mathbf{F} \cdot \nu, u \rangle_{\partial V}$. -/
theorem normalTraceW1Infty_eq_of_inter_eq_of_tsupport_subset (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U V A : Set (Euc (Fin n))} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hA : IsOpen A) (hinter : U ∩ A = V ∩ A) {u : TauCeti.W1p volume Ω ⊤}
    (hsupp : tsupport (w1pTopRep Ω u) ⊆ A) :
    normalTraceW1Infty Ω F U u = normalTraceW1Infty Ω F V u := by
  let G : VecM n := smulVectorMeasure (w1pTopRep Ω u) F
  have hG : IsExtendedDivMeasure (Ω : Set _) G := isExtendedDivMeasure_w1pTop_smul Ω hF u
  have hsupp_G : Measure.support G.variation ⊆ A :=
    (support_variation_smulVectorMeasure_subset_tsupport _ F).trans hsupp
  have hdiv_compl : (divMeasure (Ω : Set _) G).variation Aᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsupp_G)
      (variation_divMeasure_compl_support_eq_zero Ω.isOpen hG)
  have hUA0 : (divMeasure (Ω : Set _) G) (U \ A) = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero_ext
      (measure_mono_null (fun _ hx ↦ hx.2) hdiv_compl)
  have hVA0 : (divMeasure (Ω : Set _) G) (V \ A) = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero_ext
      (measure_mono_null (fun _ hx ↦ hx.2) hdiv_compl)
  have hU_eq : (divMeasure (Ω : Set _) G) U = (divMeasure (Ω : Set _) G) (U ∩ A) := by
    have hu := (divMeasure (Ω : Set _) G).of_union
      (disjoint_sdiff_self_right.mono_left (inter_subset_right : U ∩ A ⊆ A))
      (hU.inter hA.measurableSet) (hU.diff hA.measurableSet)
    rw [Set.inter_union_sdiff, hUA0, add_zero] at hu
    exact hu
  have hV_eq : (divMeasure (Ω : Set _) G) V = (divMeasure (Ω : Set _) G) (V ∩ A) := by
    have hu := (divMeasure (Ω : Set _) G).of_union
      (disjoint_sdiff_self_right.mono_left (inter_subset_right : V ∩ A ⊆ A))
      (hV.inter hA.measurableSet) (hV.diff hA.measurableSet)
    rw [Set.inter_union_sdiff, hVA0, add_zero] at hu
    exact hu
  rw [normalTraceW1Infty_def, normalTraceW1Infty_def, hU_eq, hinter, ← hV_eq]

/-- Specialization of Theorem 10.5 (`\label{thm:localisation_extended}`, `main.tex` line 4626) to
$\phi \in \mathrm{Lip}_{\mathrm{c}}(A)$ (`tsupport φ ⊆ A`, without requiring `A ⊆ Ω`). -/
theorem normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_of_inter_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U V A : Set (Euc (Fin n))} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hA : IsOpen A) (hinter : U ∩ A = V ∩ A) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) (hsupp : tsupport φ ⊆ A) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ) =
      normalTraceW1Infty Ω F V (w1pTopOfBoundedLipschitz Ω hφ) := by
  refine normalTraceW1Infty_eq_of_inter_eq_of_tsupport_subset Ω hF hU hV hA hinter ?_
  rw [w1pTopRep_w1pTopOfBoundedLipschitz_eq_indicator, tsupport]
  exact (closure_minimal (fun x hx ↦ subset_tsupport φ (mem_support.mpr fun h0 ↦
    mem_support.mp hx (by simp [h0]))) (isClosed_tsupport φ)).trans hsupp

/-- **Extended normal-trace measure representation** on $\partial U \subseteq \overline{\Omega}$
(Section 10.2, `main.tex` lines 4639–4682): a signed Borel measure `ν` concentrated on
`frontier U` represents the extended normal trace $\langle \mathbf{F} \cdot \nu, \cdot
\rangle_{\partial U}$ against all test functions $\varphi \in C_{\mathrm{c}}^1(\mathbb{R}^n)$
(including test functions whose support meets $\partial\Omega$). -/
def HasExtendedNormalTraceMeasure (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) (ν : SignM n) : Prop :=
  IsConcentratedOn ν (frontier U) ∧
  ∀ (φ : Euc (Fin n) → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ),
    normalTraceW1Infty Ω F U
      (w1pTopOfBoundedLipschitz Ω
        (isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hφ hc)) =
      ∫ᵛ x, φ x ∂[mulRR; ν]

theorem hasExtendedNormalTraceMeasure_iff {Ω : Opens (Euc (Fin n))} {F : VecM n}
    {U : Set (Euc (Fin n))} {ν : SignM n} :
    HasExtendedNormalTraceMeasure Ω F U ν ↔ IsConcentratedOn ν (frontier U) ∧
      ∀ (φ : Euc (Fin n) → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ),
        normalTraceW1Infty Ω F U
          (w1pTopOfBoundedLipschitz Ω
            (isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hφ hc)) =
          ∫ᵛ x, φ x ∂[mulRR; ν] := Iff.rfl

theorem HasExtendedNormalTraceMeasure.unique {Ω : Opens (Euc (Fin n))} {F : VecM n}
    {U : Set (Euc (Fin n))} {ν₁ ν₂ : SignM n}
    (h₁ : HasExtendedNormalTraceMeasure Ω F U ν₁)
    (h₂ : HasExtendedNormalTraceMeasure Ω F U ν₂) : ν₁ = ν₂ :=
  signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq isOpen_univ
    (h₁.1.mono (subset_univ _)) (h₂.1.mono (subset_univ _)) fun φ hφ hc _ ↦
    (h₁.2 φ (hφ.of_le (by simp)) hc).symm.trans (h₂.2 φ (hφ.of_le (by simp)) hc)

private lemma gradient_eq_zero_of_notMem_tsupport {φ : Euc (Fin n) → ℝ} {x : Euc (Fin n)}
    (hx : x ∉ tsupport φ) : gradient φ x = 0 := by
  have hf0 : fderiv ℝ φ x = 0 := by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)
  simp [gradient, hf0]

private lemma integrable_grad_vecM (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (by
        rw [tsupport]
        exact closure_minimal (fun x hx ↦ by_contra fun hx' ↦
          mem_support.mp hx (by
            simp [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq (𝕜 := ℝ)]))
          (isClosed_tsupport φ)))

private lemma support_variation_restrict_subset_closure (F : VecM n) {U : Set (Euc (Fin n))}
    (hU : MeasurableSet U) : Measure.support (F.restrict U).variation ⊆ closure U := by
  refine Measure.support_subset_of_isClosed isClosed_closure (ae_iff.mpr ?_)
  change (F.restrict U).variation (closure U)ᶜ = 0
  have hcl_meas : MeasurableSet (closure U)ᶜ := isClosed_closure.isOpen_compl.measurableSet
  have heq : (closure U)ᶜ ∩ U = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨hcl, hxU⟩ ↦ hcl (subset_closure hxU)
  rw [F.variation_restrict hU, Measure.restrict_apply hcl_meas, heq, measure_empty]

private lemma normalTraceW1Infty_c1_univ_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (_hU : MeasurableSet U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    normalTraceW1Infty Ω F U
      (w1pTopOfBoundedLipschitz Ω
        (isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hφ hc)) =
      -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] -
        ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set (Euc (Fin n))) F).restrict U] := by
  let hbl := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set (Euc (Fin n))) hφ hc
  let w := w1pTopOfBoundedLipschitz Ω hbl
  rw [normalTraceW1Infty_eq_neg_integral_sub]
  have hanz : anzellottiPairing Ω F w = F.withDensity (gradient φ) (innerSL ℝ) :=
    anzellottiPairing_eq_withDensity_of_contDiff Ω hF hφ (value_w1pTopOfBoundedLipschitz_ae Ω hbl)
  have h1 : (anzellottiPairing Ω F w) U = ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] := by
    rw [hanz, VectorMeasure.withDensity_apply (integrable_grad_vecM F hφ hc)]
  have h2 : ∫ᵛ x in U, w1pTopRep Ω w x ∂[mulRR; divMeasure (Ω : Set _) F] =
      ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] :=
    VectorMeasure.setIntegral_congr_fun fun x hxU ↦
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hbl (hUΩ hxU)
  rw [h1, h2]

/-- Global $\mathbb{R}^n$ divergence characterization of `HasExtendedNormalTraceMeasure` (analogous
to Lemma 2.6 on $\mathbb{R}^n$): for open $U \subseteq \Omega$ and $\mathbf{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$, `HasExtendedNormalTraceMeasure Ω F U ν` holds iff
$\mathbf{F} \mathbin{\llcorner} U \in \mathcal{DM}^{\mathrm{ext}}(\mathbb{R}^n)$ and
$\nu = \mathrm{div}_{\mathbb{R}^n}(\mathbf{F} \mathbin{\llcorner} U) -
(\mathrm{div}_\Omega\,\mathbf{F}) \mathbin{\llcorner} U$. -/
theorem hasExtendedNormalTraceMeasure_iff_eq_divMeasure_univ_sub (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {ν : SignM n} :
    HasExtendedNormalTraceMeasure Ω F U ν ↔ IsExtendedDivMeasure univ (F.restrict U) ∧
      ν = divMeasure univ (F.restrict U) - (divMeasure (Ω : Set (Euc (Fin n))) F).restrict U := by
  refine ⟨fun ⟨hν_conc, hν_eq⟩ ↦ ?_, fun ⟨hFU, hν⟩ ↦ ?_⟩
  · have hrep : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ univ →
        ∫ᵛ x, φ x ∂[mulRR; ν + (divMeasure (Ω : Set _) F).restrict U] =
          -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] := fun φ hφ hc _ ↦ by
      rw [VectorMeasure.integral_add_vectorMeasure
          (hφ.continuous.integrable_of_hasCompactSupport hc)
          (hφ.continuous.integrable_of_hasCompactSupport hc),
        ← hν_eq φ hφ hc, normalTraceW1Infty_c1_univ_eq Ω hF hU.measurableSet hUΩ hφ hc]
      ring
    obtain ⟨hFU, hdiv⟩ := isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq isOpen_univ
      (isConcentratedOn_iff.mpr (by simp))
      ((hν_conc.mono (subset_univ _)).add
        (((isConcentratedOn_divMeasure _ F).restrict U).mono (subset_univ _))) hrep
    exact ⟨hFU, eq_sub_iff_add_eq.mpr hdiv.symm⟩
  · subst hν
    let τ := divMeasure univ (F.restrict U) - (divMeasure (Ω : Set _) F).restrict U
    have hconc_out : τ.variation (closure U)ᶜ = 0 := by
      have h1 : (divMeasure univ (F.restrict U)).variation (closure U)ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr
          (support_variation_restrict_subset_closure F hU.measurableSet))
          (variation_divMeasure_compl_support_eq_zero isOpen_univ hFU)
      have h2 : ((divMeasure (Ω : Set _) F).restrict U).variation (closure U)ᶜ = 0 := by
        have hcl_meas : MeasurableSet (closure U)ᶜ := isClosed_closure.isOpen_compl.measurableSet
        have heq : (closure U)ᶜ ∩ U = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨hcl, hxU⟩ ↦ hcl (subset_closure hxU)
        rw [(divMeasure (Ω : Set _) F).variation_restrict hU.measurableSet,
          Measure.restrict_apply hcl_meas, heq, measure_empty]
      exact isConcentratedOn_iff.mp
        ((isConcentratedOn_iff.mpr h1).sub (isConcentratedOn_iff.mpr h2))
    have hres_U : τ.restrict U = 0 := by
      refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hU
        (isConcentratedOn_restrict_self τ hU.measurableSet) (isConcentratedOn_zero U)
        fun ψ hψ hcψ hsψ ↦ ?_
      have hcompl : ∫ᵛ x in Uᶜ, ψ x ∂[mulRR; τ] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hadd := VectorMeasure.setIntegral_add_compl (μ := τ) (B := mulRR) hU.measurableSet
        (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rw [hcompl, add_zero] at hadd
      rw [hadd, VectorMeasure.integral_zero_vectorMeasure,
        VectorMeasure.integral_sub_vectorMeasure
          (hψ.continuous.integrable_of_hasCompactSupport hcψ)
          (hψ.continuous.integrable_of_hasCompactSupport hcψ),
        integral_divMeasure_eq_neg_integral_gradient_smooth isOpen_univ hFU hψ hcψ (subset_univ _)]
      have hgrad_eq : ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; F.restrict U] =
          ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; F] := by
        have hc0 : ∫ᵛ x in Uᶜ, gradient ψ x ∂[innerSL ℝ; F] = 0 :=
          VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
            gradient_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
        have hu := VectorMeasure.setIntegral_add_compl (μ := F) (B := innerSL ℝ) hU.measurableSet
          (integrable_grad_vecM F (hψ.of_le (by simp)) hcψ)
        rwa [hc0, add_zero] at hu
      have hdiv_eq : ∫ᵛ x, ψ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] =
          ∫ᵛ x, ψ x ∂[mulRR; divMeasure (Ω : Set _) F] := by
        have hc0 : ∫ᵛ x in Uᶜ, ψ x ∂[mulRR; divMeasure (Ω : Set _) F] = 0 :=
          VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
        have hu := VectorMeasure.setIntegral_add_compl (μ := divMeasure (Ω : Set _) F)
          (B := mulRR) hU.measurableSet (hψ.continuous.integrable_of_hasCompactSupport hcψ)
        rwa [hc0, add_zero] at hu
      rw [hgrad_eq, hdiv_eq,
        integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hF hψ hcψ (hsψ.trans hUΩ)]
      ring
    have hconc_in : τ.variation U = 0 := by
      have hv := congrArg (fun σ : SignM n ↦ σ.variation univ) hres_U
      rw [VectorMeasure.variation_restrict hU.measurableSet, VectorMeasure.variation_zero,
        Measure.restrict_apply_univ, zero_apply] at hv
      exact hv
    refine ⟨isConcentratedOn_iff.mpr ?_, fun φ hφ hc ↦ ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hconc_in hconc_out)
      exact (em (x ∈ U)).elim Or.inl fun hxU ↦
        Or.inr fun hxcl ↦ hx (by rw [hU.frontier_eq]; exact ⟨hxcl, hxU⟩)
    · rw [VectorMeasure.integral_sub_vectorMeasure
          (hφ.continuous.integrable_of_hasCompactSupport hc)
          (hφ.continuous.integrable_of_hasCompactSupport hc),
        integral_divMeasure_eq_neg_integral_gradient isOpen_univ hFU hφ hc (subset_univ _),
        normalTraceW1Infty_c1_univ_eq Ω hF hU.measurableSet hUΩ hφ hc]

/-- For open $U \subseteq \Omega$ and `HasExtendedNormalTraceMeasure Ω F U ν`, the integral
against `ν` recovers $\langle \mathbf{F} \cdot \nu, \phi|_\Omega \rangle_{\partial U}$ for
**every** globally bounded Lipschitz test function $\phi \in \mathrm{Lip}_{\mathrm{b}}
(\mathbb{R}^n)$ (hence every $\phi \in \mathrm{Lip}_{\mathrm{b}}(\overline{\Omega})$). -/
theorem normalTraceW1Infty_eq_integral_of_hasExtendedNormalTraceMeasure (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {ν : SignM n}
    (hν : HasExtendedNormalTraceMeasure Ω F U ν) {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn univ φ) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω (hφ.mono (subset_univ _))) =
      ∫ᵛ x, φ x ∂[mulRR; ν] := by
  obtain ⟨hFU, rfl⟩ := (hasExtendedNormalTraceMeasure_iff_eq_divMeasure_univ_sub Ω hF hU hUΩ).mp hν
  let G : VecM n := F.restrict U
  let u_top := w1pTopOfBoundedLipschitz (⊤ : Opens (Euc (Fin n))) hφ
  let u_Ω := w1pTopOfBoundedLipschitz Ω (hφ.mono (subset_univ _))
  have hrep_top : w1pTopRep (⊤ : Opens (Euc (Fin n))) u_top = φ := by
    ext x; exact w1pTopRep_w1pTopOfBoundedLipschitz_of_mem (⊤ : Opens _) hφ (mem_univ x)
  have hG_top : IsExtendedDivMeasure ((⊤ : Opens (Euc (Fin n))) : Set _) G := hFU
  have h0_univ : (divMeasure univ (smulVectorMeasure φ G)) univ = 0 := by
    have hsm : IsExtendedDivMeasure univ (smulVectorMeasure φ G) := by
      simpa [hrep_top] using isExtendedDivMeasure_w1pTop_smul (⊤ : Opens _) hG_top u_top
    exact divMeasure_apply_univ_eq_zero isOpen_univ hsm (subset_univ _)
  have hprod_top : divMeasure univ (smulVectorMeasure φ G) =
      signedSmul φ (divMeasure univ G) + anzellottiPairing (⊤ : Opens _) G u_top := by
    simpa [hrep_top] using divMeasure_w1pTop_smul (⊤ : Opens _) G u_top
  obtain ⟨Mφ, _, hMφ⟩ := hφ.exists_nonneg_bound
  have hφ_cont : Continuous φ := continuousOn_univ.mp hφ.continuousOn
  have hφ_int : ∀ σ : SignM n, σ.Integrable φ := fun σ ↦
    Integrable.of_bound hφ_cont.aestronglyMeasurable Mφ
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hMφ x (mem_univ x)))
  have hsmul_eq : smulVectorMeasure φ G = (smulVectorMeasure (w1pTopRep Ω u_Ω) F).restrict U := by
    refine VectorMeasure.ext fun B hB ↦ ?_
    have hφF : F.Integrable (w1pTopRep Ω u_Ω) := integrable_w1pTopRep F Ω u_Ω
    have hφG : G.Integrable φ := Integrable.of_bound hφ_cont.aestronglyMeasurable Mφ
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hMφ x (mem_univ x)))
    rw [smulVectorMeasure_def, smulVectorMeasure_def,
      VectorMeasure.withDensity_apply hφG, VectorMeasure.restrict_apply _ hU.measurableSet hB,
      VectorMeasure.withDensity_apply hφF,
      VectorMeasure.restrict_restrict _ hB hU.measurableSet,
      ← VectorMeasure.integral_indicator (hB.inter hU.measurableSet),
      ← VectorMeasure.integral_indicator (hB.inter hU.measurableSet)]
    refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ B ∩ U
    · simp only [hx, indicator_of_mem]
      exact (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hx.2)).symm
    · simp [hx]
  have hdiv_res_eq : (divMeasure univ G).restrict U = (divMeasure (Ω : Set _) F).restrict U := by
    refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hU
      (isConcentratedOn_restrict_self _ hU.measurableSet)
      (isConcentratedOn_restrict_self _ hU.measurableSet) fun ψ hψ hcψ hsψ ↦ ?_
    have h1 : ∫ᵛ x, ψ x ∂[mulRR; (divMeasure univ G).restrict U] =
        ∫ᵛ x, ψ x ∂[mulRR; divMeasure univ G] := by
      have hc0 : ∫ᵛ x in Uᶜ, ψ x ∂[mulRR; divMeasure univ G] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl (μ := divMeasure univ G) (B := mulRR)
        hU.measurableSet (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [hc0, add_zero] at hu
    have h2 : ∫ᵛ x, ψ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] =
        ∫ᵛ x, ψ x ∂[mulRR; divMeasure (Ω : Set _) F] := by
      have hc0 : ∫ᵛ x in Uᶜ, ψ x ∂[mulRR; divMeasure (Ω : Set _) F] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl (μ := divMeasure (Ω : Set _) F) (B := mulRR)
        hU.measurableSet (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [hc0, add_zero] at hu
    have hg0 : ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; G] = ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; F] := by
      have hc0 : ∫ᵛ x in Uᶜ, gradient ψ x ∂[innerSL ℝ; F] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          gradient_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl (μ := F) (B := innerSL ℝ) hU.measurableSet
        (integrable_grad_vecM F (hψ.of_le (by simp)) hcψ)
      rwa [hc0, add_zero] at hu
    rw [h1, h2, integral_divMeasure_eq_neg_integral_gradient_smooth isOpen_univ hFU hψ hcψ
      (subset_univ _), hg0,
      integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hF hψ hcψ (hsψ.trans hUΩ)]
  have hdiv_smul_res : (divMeasure univ (smulVectorMeasure φ G)).restrict U =
      (divMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u_Ω) F)).restrict U := by
    refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hU
      (isConcentratedOn_restrict_self _ hU.measurableSet)
      (isConcentratedOn_restrict_self _ hU.measurableSet) fun ψ hψ hcψ hsψ ↦ ?_
    have hsm_univ : IsExtendedDivMeasure univ (smulVectorMeasure φ G) := by
      simpa [hrep_top] using isExtendedDivMeasure_w1pTop_smul (⊤ : Opens _) hG_top u_top
    have hsm_Ω : IsExtendedDivMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u_Ω) F) :=
      isExtendedDivMeasure_w1pTop_smul Ω hF u_Ω
    have h1 : ∫ᵛ x, ψ x ∂[mulRR; (divMeasure univ (smulVectorMeasure φ G)).restrict U] =
        ∫ᵛ x, ψ x ∂[mulRR; divMeasure univ (smulVectorMeasure φ G)] := by
      have hc0 : ∫ᵛ x in Uᶜ, ψ x ∂[mulRR; divMeasure univ (smulVectorMeasure φ G)] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl
        (μ := divMeasure univ (smulVectorMeasure φ G)) (B := mulRR)
        hU.measurableSet (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [hc0, add_zero] at hu
    have h2 : ∫ᵛ x, ψ x
          ∂[mulRR; (divMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u_Ω) F)).restrict U] =
        ∫ᵛ x, ψ x ∂[mulRR; divMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u_Ω) F)] := by
      have hc0 : ∫ᵛ x in Uᶜ, ψ x
          ∂[mulRR; divMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u_Ω) F)] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl
        (μ := divMeasure (Ω : Set _) (smulVectorMeasure (w1pTopRep Ω u_Ω) F)) (B := mulRR)
        hU.measurableSet (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [hc0, add_zero] at hu
    have hg0 : ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; smulVectorMeasure φ G] =
        ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; smulVectorMeasure (w1pTopRep Ω u_Ω) F] := by
      rw [hsmul_eq]
      have hc0 : ∫ᵛ x in Uᶜ, gradient ψ x
          ∂[innerSL ℝ; smulVectorMeasure (w1pTopRep Ω u_Ω) F] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          gradient_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl
        (μ := smulVectorMeasure (w1pTopRep Ω u_Ω) F) (B := innerSL ℝ) hU.measurableSet
        (integrable_grad_vecM _ (hψ.of_le (by simp)) hcψ)
      rwa [hc0, add_zero] at hu
    rw [h1, h2, integral_divMeasure_eq_neg_integral_gradient_smooth isOpen_univ hsm_univ hψ hcψ
      (subset_univ _), hg0,
      integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hsm_Ω hψ hcψ (hsψ.trans hUΩ)]
  have hanz_compl0 : (anzellottiPairing (⊤ : Opens _) G u_top) Uᶜ = 0 := by
    refine signedMeasure_apply_eq_zero_of_variation_eq_zero_ext <| nonpos_iff_eq_zero.mp <|
      ((variation_anzellottiPairing_le (⊤ : Opens _) hG_top u_top) Uᶜ).trans_eq ?_
    rw [smul_apply, smul_eq_mul, show G.variation Uᶜ = 0 by
      rw [VectorMeasure.variation_restrict hU.measurableSet,
        Measure.restrict_apply hU.measurableSet.compl, compl_inter_self, measure_empty], mul_zero]
  have hanz_univ : (anzellottiPairing (⊤ : Opens _) G u_top) univ =
      (anzellottiPairing Ω F u_Ω) U := by
    have hu := (anzellottiPairing (⊤ : Opens _) G u_top).of_union disjoint_compl_right
      hU.measurableSet hU.measurableSet.compl
    rw [union_compl_self, hanz_compl0, add_zero] at hu
    rw [hu]
    have he1 := congrArg (fun σ : SignM n ↦ σ univ) hdiv_smul_res
    rw [VectorMeasure.restrict_apply _ hU.measurableSet MeasurableSet.univ,
      VectorMeasure.restrict_apply _ hU.measurableSet MeasurableSet.univ, univ_inter,
      hprod_top, divMeasure_w1pTop_smul Ω F u_Ω, add_apply, add_apply] at he1
    have hsm_U : signedSmul φ (divMeasure univ G) U =
        signedSmul (w1pTopRep Ω u_Ω) (divMeasure (Ω : Set _) F) U := by
      rw [signedSmul_apply (hφ_int _), signedSmul_apply (integrable_w1pTopRep _ Ω u_Ω)]
      change ∫ᵛ x, φ x ∂[mulRR; (divMeasure univ G).restrict U] = _
      rw [hdiv_res_eq]
      exact VectorMeasure.setIntegral_congr_fun fun x hxU ↦
        (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hxU)).symm
    linarith [he1, hsm_U]
  have heval_univ := congrArg (fun σ : SignM n ↦ σ univ) hprod_top
  rw [h0_univ, add_apply, signedSmul_apply (hφ_int _), VectorMeasure.restrict_univ,
    hanz_univ] at heval_univ
  rw [VectorMeasure.integral_sub_vectorMeasure (hφ_int _) (hφ_int _),
    normalTraceW1Infty_eq_neg_integral_sub]
  have hdiv_U : ∫ᵛ x in U, w1pTopRep Ω u_Ω x ∂[mulRR; divMeasure (Ω : Set _) F] =
      ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] :=
    VectorMeasure.setIntegral_congr_fun fun x hxU ↦
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ hxU)
  linarith [heval_univ, hdiv_U]

/-- Extended balance identity for `HasExtendedNormalTraceMeasure`: for open $U \subseteq \Omega$,
$\nu(\partial U) = \nu(\mathbb{R}^n) = -(\mathrm{div}\,\mathbf{F})(U)$. -/
theorem extendedNormalTraceMeasure_apply_frontier_eq_neg_divMeasure (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {ν : SignM n}
    (hν : HasExtendedNormalTraceMeasure Ω F U ν) :
    ν (frontier U) = -(divMeasure (Ω : Set (Euc (Fin n))) F) U ∧
    ν univ = -(divMeasure (Ω : Set (Euc (Fin n))) F) U := by
  have h1 := normalTraceW1Infty_eq_integral_of_hasExtendedNormalTraceMeasure Ω hF hU hUΩ hν
    (isBoundedLipschitzOn_const univ 1)
  rw [VectorMeasure.integral_const, mul_apply', one_mul,
    normalTraceW1Infty_w1pTopOfBoundedLipschitz_one Ω hF U] at h1
  have hc0 : ν (frontier U)ᶜ = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero_ext (isConcentratedOn_iff.mp hν.1)
  have hu := ν.of_union (disjoint_compl_right (a := frontier U))
    (isClosed_frontier (s := U)).measurableSet
    (isClosed_frontier (s := U)).isOpen_compl.measurableSet
  rw [union_compl_self, hc0, add_zero] at hu
  exact ⟨hu ▸ h1.symm, h1.symm⟩

/-- Compatibility on $U \Subset \Omega$: when an open set $U$ is compactly contained in $\Omega$,
`HasExtendedNormalTraceMeasure Ω F U ν` is equivalent to Definition 2.4's
`HasNormalTraceMeasure Ω F U ν`. -/
theorem hasExtendedNormalTraceMeasure_iff_hasNormalTraceMeasure (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {ν : SignM n} :
    HasExtendedNormalTraceMeasure Ω F U ν ↔
      HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν := by
  rw [hasExtendedNormalTraceMeasure_iff_eq_divMeasure_univ_sub Ω hF hU hUΩ.subset,
    hasNormalTraceMeasure_iff_eq_divMeasure_sub Ω.isOpen hF hU.measurableSet]
  have hsupp_FU : Measure.support (F.restrict U).variation ⊆ (Ω : Set _) :=
    (support_variation_restrict_subset_closure F hU.measurableSet).trans hUΩ.closure_subset
  have htv_le : divTotalVariation (Ω : Set _) (F.restrict U) ≤
      divTotalVariation univ (F.restrict U) := by
    rw [divTotalVariation_def, divTotalVariation_def]
    exact iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
      iSup_le fun _ ↦ le_iSup_of_le (subset_univ _) le_rfl
  constructor
  · rintro ⟨hFU_univ, rfl⟩
    have hFU_Ω : IsExtendedDivMeasure (Ω : Set _) (F.restrict U) :=
      isExtendedDivMeasure_iff.mpr
        ⟨(isConcentratedOn_restrict_self F hU.measurableSet).mono hUΩ.subset,
          htv_le.trans_lt (isExtendedDivMeasure_iff.mp hFU_univ).2⟩
    rw [divMeasure_eq_of_support_subset Ω.isOpen isOpen_univ (subset_univ _) hFU_Ω hsupp_FU]
    exact ⟨hFU_Ω, rfl⟩
  · rintro ⟨hFU_Ω, rfl⟩
    obtain ⟨hFU_univ, hdiv_eq⟩ := isExtendedDivMeasure_and_divMeasure_eq_of_support_subset
      Ω.isOpen isOpen_univ (subset_univ _) hFU_Ω hsupp_FU
    exact ⟨hFU_univ, hdiv_eq ▸ rfl⟩

/-- **Equation (10.8) (`\label{eq:localisation_meausres2}`, `main.tex` line 4642)**:
if $U, V \subseteq \Omega$ are Borel, $A \subseteq \mathbb{R}^n$ is open, $U \cap A = V \cap A$,
and `νU`, `νV` are extended normal-trace measures on $\partial U$, $\partial V$, then
$\nu_U \mathbin{\llcorner} A = \nu_V \mathbin{\llcorner} A$ and
$\nu_U \mathbin{\llcorner} (\partial U \cap A) =
\nu_V \mathbin{\llcorner} (\partial V \cap A)$. -/
theorem extendedNormalTraceMeasure_restrict_inter_frontier_eq (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U V A : Set (Euc (Fin n))} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hA : IsOpen A) (hinter : U ∩ A = V ∩ A) {νU νV : SignM n}
    (hνU : HasExtendedNormalTraceMeasure Ω F U νU)
    (hνV : HasExtendedNormalTraceMeasure Ω F V νV) :
    νU.restrict A = νV.restrict A ∧
    νU.restrict (frontier U ∩ A) = νV.restrict (frontier V ∩ A) := by
  have hresA : νU.restrict A = νV.restrict A := by
    refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hA
      (isConcentratedOn_restrict_self νU hA.measurableSet)
      (isConcentratedOn_restrict_self νV hA.measurableSet) fun ψ hψ hcψ hsψ ↦ ?_
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have h1 : ∫ᵛ x, ψ x ∂[mulRR; νU.restrict A] = ∫ᵛ x, ψ x ∂[mulRR; νU] := by
      have hc0 : ∫ᵛ x in Aᶜ, ψ x ∂[mulRR; νU] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl (μ := νU) (B := mulRR) hA.measurableSet
        (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [hc0, add_zero] at hu
    have h2 : ∫ᵛ x, ψ x ∂[mulRR; νV.restrict A] = ∫ᵛ x, ψ x ∂[mulRR; νV] := by
      have hc0 : ∫ᵛ x in Aᶜ, ψ x ∂[mulRR; νV] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsψ hm)
      have hu := VectorMeasure.setIntegral_add_compl (μ := νV) (B := mulRR) hA.measurableSet
        (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [hc0, add_zero] at hu
    rw [h1, h2, ← hνU.2 ψ hψ1 hcψ, ← hνV.2 ψ hψ1 hcψ]
    exact normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_of_inter_eq Ω hF hU hV hA hinter _ hsψ
  have hfr_eq {W : Set (Euc (Fin n))} {ν : SignM n} (hconc : IsConcentratedOn ν (frontier W)) :
      ν.restrict (frontier W ∩ A) = ν.restrict A := by
    ext B hB
    rw [VectorMeasure.restrict_apply _ (isClosed_frontier.measurableSet.inter hA.measurableSet) hB,
      VectorMeasure.restrict_apply _ hA.measurableSet hB]
    have h0 : ν ((B ∩ A) \ frontier W) = 0 :=
      signedMeasure_apply_eq_zero_of_variation_eq_zero_ext
        (measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hconc))
    have hu := ν.of_union
      (disjoint_sdiff_self_right.mono_left (inter_subset_right : (B ∩ A) ∩ frontier W ⊆ frontier W))
      ((hB.inter hA.measurableSet).inter isClosed_frontier.measurableSet)
      ((hB.inter hA.measurableSet).diff isClosed_frontier.measurableSet)
    rw [Set.inter_union_sdiff, h0, add_zero] at hu
    have hset : B ∩ (frontier W ∩ A) = B ∩ A ∩ frontier W := by ext x; simp; tauto
    rw [hset, hu]
  exact ⟨hresA, by rw [hfr_eq hνU.1, hfr_eq hνV.1, hresA]⟩

/-- Two-dimensional specialization ($n = 2 \ge 2$) of the Eq. (10.2) sign-omission counterexample
(`\label{eq:extended_balance_law}`, `main.tex` line 4468). -/
theorem exists_extended_balance_law_missing_minus_counterexample_dim_two :
    let Ω : Opens (Euc (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ F : VecM 2, IsExtendedDivMeasure (Ω : Set (Euc (Fin 2))) F ∧
      normalTraceW1Infty Ω F (Ω : Set (Euc (Fin 2))) (w1pTopOne Ω) ≠
        (divMeasure (Ω : Set (Euc (Fin 2))) F) (Ω : Set (Euc (Fin 2))) := by
  obtain ⟨F, hF, -, -, hne⟩ :=
    exists_extended_balance_law_missing_minus_counterexample (n := 2) (by decide)
  exact ⟨F, hF, hne⟩

/-- Two-dimensional witness ($n = 2 \ge 2$) for the ambient boundary concentration erratum:
on $\Omega = B_1(0) \subset \mathbb{R}^2$ and $\mathbf{F}(x) = x\,\mathcal{L}^2 \mathbin{\llcorner}
\Omega$, Definition 2.4's interior-$C_{\mathrm{c}}^1(\Omega)$ trace measure vanishes identically at
$U = \Omega$ (`HasNormalTraceMeasure Ω F Ω 0`), whereas `¬ HasExtendedNormalTraceMeasure Ω F Ω 0`
because $\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial\Omega} =
-(\mathrm{div}\,\mathbf{F})(\Omega) < 0$. -/
theorem exists_hasNormalTraceMeasure_zero_not_hasExtendedNormalTraceMeasure_self :
    let Ω : Opens (Euc (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ F : VecM 2, IsExtendedDivMeasure (Ω : Set (Euc (Fin 2))) F ∧
      HasNormalTraceMeasure (Ω : Set (Euc (Fin 2))) F (Ω : Set (Euc (Fin 2))) 0 ∧
      ¬ HasExtendedNormalTraceMeasure Ω F (Ω : Set (Euc (Fin 2))) 0 := by
  intro Ω
  obtain ⟨F, hF, hdiv_pos, -, -⟩ :=
    exists_extended_balance_law_missing_minus_counterexample (n := 2) (by decide)
  refine ⟨F, hF, hasNormalTraceMeasure_iff.mpr ⟨isConcentratedOn_zero _, fun φ hφ hcφ hsφ ↦ ?_⟩,
    fun h0 ↦ ?_⟩
  · rw [VectorMeasure.integral_zero_vectorMeasure, normalTraceC1_def]
    have hi1 : (Ω : Set (Euc (Fin 2))).indicator (gradient φ) = gradient φ := funext fun x ↦ by
      by_cases hxS : x ∈ (Ω : Set (Euc (Fin 2)))
      · exact indicator_of_mem hxS _
      · simp [hxS, gradient_eq_zero_of_notMem_tsupport fun hm ↦ hxS (hsφ hm)]
    have hi2 : (Ω : Set (Euc (Fin 2))).indicator φ = φ := funext fun x ↦ by
      by_cases hxS : x ∈ (Ω : Set (Euc (Fin 2)))
      · exact indicator_of_mem hxS _
      · simp [hxS, image_eq_zero_of_notMem_tsupport fun hm ↦ hxS (hsφ hm)]
    rw [hi1, hi2, integral_divMeasure_eq_neg_integral_gradient Ω.isOpen hF hφ hcφ hsφ]
    ring
  · have hbal := (extendedNormalTraceMeasure_apply_frontier_eq_neg_divMeasure Ω hF
      Ω.isOpen subset_rfl h0).2
    rw [zero_apply] at hbal
    change 0 < (divMeasure (Ω : Set (Euc (Fin 2))) F) (Ω : Set (Euc (Fin 2))) at hdiv_pos
    linarith

end ExtendedLocalization

/-! ### 3. Section 11 (`main.tex` lines 4876–4884): Hahn–Banach Solution Characterization for
$-\mathrm{div}\,\mathbf{F} = \sigma$ -/

section SolutionCharacterization
variable {n : ℕ}

/-- Linear map $\varphi \in \mathcal{D}(\Omega) \mapsto (\nabla\varphi)|_{\overline{\Omega}} \in
C(\overline{\Omega}, \mathbb{R}^n)$ whose range $R(A)$ is the subspace on which $-\mathrm{div}$
prescribes $\tilde{L}(\nabla\varphi) = \sigma(\varphi)$ (`main.tex` lines 4764–4884). -/
noncomputable def gradientTestMap (Ω : Opens (Euc (Fin n))) :
    𝓓(Ω, ℝ) →ₗ[ℝ] C(closure (Ω : Set (Euc (Fin n))), Euc (Fin n)) where
  toFun φ := ⟨fun y ↦ gradient (φ : Euc (Fin n) → ℝ) y.1,
    ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
      ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)).comp continuous_subtype_val⟩
  map_add' φ ψ := by
    ext y i
    have h1 := (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ)).differentiable
      one_ne_zero y.1
    have h2 := (ψ.contDiff.of_le (by simp) : ContDiff ℝ 1 (ψ : Euc (Fin n) → ℝ)).differentiable
      one_ne_zero y.1
    change (gradient ((φ : Euc (Fin n) → ℝ) + (ψ : Euc (Fin n) → ℝ)) y.1).ofLp i = _
    simp [gradient, fderiv_add h1 h2]
  map_smul' c φ := by
    ext y i
    change (gradient (c • (φ : Euc (Fin n) → ℝ)) y.1).ofLp i = _
    by_cases hd : DifferentiableAt ℝ (φ : Euc (Fin n) → ℝ) y.1
    · simp [gradient, fderiv_const_smul hd]
    · exact False.elim (hd ((φ.contDiff.of_le (by simp) :
        ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ)).differentiable one_ne_zero y.1))

private noncomputable def extendZeroClosure {K : Set (Euc (Fin n))}
    (g : C(K, Euc (Fin n))) (x : Euc (Fin n)) : Euc (Fin n) := by
  classical
  exact if hx : x ∈ K then g ⟨x, hx⟩ else 0

private lemma measurable_extendZeroClosure {K : Set (Euc (Fin n))} (hK : IsClosed K)
    (g : C(K, Euc (Fin n))) : Measurable (extendZeroClosure g) := by
  classical
  have hemb : MeasurableEmbedding (Subtype.val : K → Euc (Fin n)) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  intro S hS
  have hsplit : extendZeroClosure g ⁻¹' S =
      (Subtype.val '' (g ⁻¹' S)) ∪ (if (0 : Euc (Fin n)) ∈ S then Kᶜ else ∅) := by
    ext x; simp only [mem_preimage, extendZeroClosure, mem_union, mem_image]
    by_cases hx : x ∈ K
    · simp only [hx, ↓reduceDIte]
      exact ⟨fun h ↦ Or.inl ⟨⟨x, hx⟩, h, rfl⟩,
        fun h ↦ h.elim (fun ⟨⟨y, hy⟩, hg, hyx⟩ ↦ by subst hyx; exact hg)
          (fun hc ↦ by split_ifs at hc with h0 <;> simp_all)⟩
    · simp only [hx, ↓reduceDIte]
      exact ⟨fun h0 ↦ Or.inr (by simp [h0, hx]),
        fun h ↦ h.elim (fun ⟨⟨y, hy⟩, _, hyx⟩ ↦ False.elim (hx (hyx ▸ hy)))
          (fun hc ↦ by by_cases h0 : (0 : Euc (Fin n)) ∈ S <;> simp_all)⟩
  rw [hsplit]
  exact (hemb.measurableSet_image.mpr (g.continuous.measurable hS)).union
    (by split_ifs <;> [exact hK.isOpen_compl.measurableSet; exact MeasurableSet.empty])

/-- **Forward direction of the Section 11 solution characterization (`main.tex` lines 4876–4881)**:
if $\Omega \subseteq \mathbb{R}^n$ is bounded and open and $\mathbf{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$ solves $-\mathrm{div}\,\mathbf{F} = \sigma$, then integration
against $\mathbf{F}$ defines a continuous linear functional $L \in C(\overline{\Omega},
\mathbb{R}^n)^*$ with $\|L\| \le |\mathbf{F}|(\mathbb{R}^n)$ satisfying Eq. (11.11):
$\int_\Omega \nabla\varphi \cdot \mathrm{d}\mathbf{F} = L((\nabla\varphi)|_{\overline{\Omega}})
= \int_\Omega \varphi\,\mathrm{d}\sigma$ for all $\varphi \in \mathcal{D}(\Omega)$. -/
theorem exists_continuousLinearMap_of_isExtendedDivMeasure_neg_divMeasure_eq
    (Ω : Opens (Euc (Fin n))) (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin n))))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {σ : SignM n} (hdiv : -divMeasure (Ω : Set (Euc (Fin n))) F = σ) :
    let _ : CompactSpace (closure (Ω : Set (Euc (Fin n)))) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩)
    ∃ L : C(closure (Ω : Set (Euc (Fin n))), Euc (Fin n)) →L[ℝ] ℝ,
      ‖L‖ ≤ F.variation.real univ ∧
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F] = L (gradientTestMap Ω φ) ∧
        L (gradientTestMap Ω φ) = ∫ᵛ x, (φ : Euc (Fin n) → ℝ) x ∂[mulRR; σ] := by
  let K : Set (Euc (Fin n)) := closure (Ω : Set (Euc (Fin n)))
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩)
  have hg_int (g : C(K, Euc (Fin n))) : F.Integrable (extendZeroClosure g) :=
    Integrable.of_bound (measurable_extendZeroClosure isClosed_closure g).aestronglyMeasurable
      ‖g‖ (ae_of_all _ fun x ↦ by
        classical
        dsimp [extendZeroClosure]; split_ifs with hx
        · exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩
        · simp [norm_nonneg g])
  let L_lin : C(K, Euc (Fin n)) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ᵛ x, extendZeroClosure g x ∂[innerSL ℝ; F]
      map_add' := fun g₁ g₂ ↦ by
        have heq : extendZeroClosure (g₁ + g₂) =
            extendZeroClosure g₁ + extendZeroClosure g₂ := funext fun x ↦ by
          classical
          dsimp [extendZeroClosure]; split_ifs <;> simp
        rw [heq, VectorMeasure.integral_add (hg_int g₁) (hg_int g₂)]
      map_smul' := fun c g ↦ by
        have heq : extendZeroClosure (c • g) = c • extendZeroClosure g := funext fun x ↦ by
          classical
          dsimp [extendZeroClosure]; split_ifs <;> simp
        rw [heq, VectorMeasure.integral_smul]
        rfl }
  have hnorm_in : ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
    exact opNorm_le_bound _ (norm_nonneg u) fun w ↦ by simpa using abs_real_inner_le_norm u w
  have hL_bd (g : C(K, Euc (Fin n))) : ‖L_lin g‖ ≤ F.variation.real univ * ‖g‖ := by
    have hbd_g : ∀ᵐ x ∂F.variation, ‖extendZeroClosure g x‖ ≤ ‖g‖ := ae_of_all _ fun x ↦ by
      classical
      dsimp [extendZeroClosure]; split_ifs with hx
      · exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩
      · simp [norm_nonneg g]
    have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (μ := F) (B := innerSL ℝ) hbd_g
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg g) hnorm_in) measureReal_nonneg).trans_eq (mul_comm _ _))
  let L : C(K, Euc (Fin n)) →L[ℝ] ℝ := L_lin.mkContinuous (F.variation.real univ) hL_bd
  refine ⟨L, LinearMap.mkContinuous_norm_le _ measureReal_nonneg hL_bd, fun φ ↦ ?_⟩
  have hext_grad : extendZeroClosure (gradientTestMap Ω φ) =
      gradient (φ : Euc (Fin n) → ℝ) := funext fun x ↦ by
    classical
    dsimp [extendZeroClosure, gradientTestMap]
    split_ifs with hx
    · rfl
    · exact (gradient_eq_zero_of_notMem_tsupport fun hm ↦
        hx (subset_closure (φ.tsupport_subset hm))).symm
  have hl1 : ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F] = L (gradientTestMap Ω φ) := by
    change _ = ∫ᵛ x, extendZeroClosure (gradientTestMap Ω φ) x ∂[innerSL ℝ; F]
    rw [hext_grad]
  have hl2 : ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F] =
      ∫ᵛ x, (φ : Euc (Fin n) → ℝ) x ∂[mulRR; σ] := by
    rw [← hdiv, VectorMeasure.integral_neg_vectorMeasure,
      integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hF φ.contDiff
        φ.hasCompactSupport φ.tsupport_subset, neg_neg]
  exact ⟨hl1, hl1.symm.trans hl2⟩

/-- **Converse Riesz construction of the Section 11 solution characterization (`main.tex` lines
4876–4884)**: on any bounded open $\Omega \subseteq \mathbb{R}^n$, every continuous linear
functional $L \in C(\overline{\Omega}, \mathbb{R}^n)^*$ satisfying
$L((\nabla\varphi)|_{\overline{\Omega}})
= \int_\Omega \varphi\,\mathrm{d}\sigma$ for all $\varphi \in \mathcal{D}(\Omega)$ (with `σ`
concentrated on `Ω`) induces an explicit $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$
solving $-\mathrm{div}\,\mathbf{F} = \sigma$ and
$\int_\Omega \nabla\varphi \cdot \mathrm{d}\mathbf{F}
= L((\nabla\varphi)|_{\overline{\Omega}})$. -/
theorem exists_isExtendedDivMeasure_of_extension_gradientTestMap
    (Ω : Opens (Euc (Fin n))) (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin n))))
    {σ : SignM n} (hσ : IsConcentratedOn σ (Ω : Set (Euc (Fin n)))) :
    let _ : CompactSpace (closure (Ω : Set (Euc (Fin n)))) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩)
    ∀ L : C(closure (Ω : Set (Euc (Fin n))), Euc (Fin n)) →L[ℝ] ℝ,
      (∀ φ : 𝓓(Ω, ℝ), L (gradientTestMap Ω φ) = ∫ᵛ x, (φ : Euc (Fin n) → ℝ) x ∂[mulRR; σ]) →
      ∃ F : VecM n, IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧
        -divMeasure (Ω : Set (Euc (Fin n))) F = σ ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F] =
          L (gradientTestMap Ω φ) := by
  let K : Set (Euc (Fin n)) := closure (Ω : Set (Euc (Fin n)))
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩)
  dsimp only
  intro L hL
  let ι (i : Fin n) : C(K, ℝ) →ₗ[ℝ] C(K, Euc (Fin n)) :=
    { toFun := fun u ↦ ⟨fun y ↦ u y • EuclideanSpace.single i 1,
        u.continuous.smul continuous_const⟩
      map_add' := fun _ _ ↦ by ext y j; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext y j; simp [mul_smul] }
  have hι_norm (i : Fin n) (u : C(K, ℝ)) : ‖ι i u‖ ≤ ‖u‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun y ↦ by
      simpa [ι, norm_smul] using ContinuousMap.norm_coe_le_norm u y
  let Λ (i : Fin n) : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ L (ι i u.toContinuousMap)
      map_add' := fun u v ↦ by change L (ι i (u.toContinuousMap + v.toContinuousMap)) = _; simp
      map_smul' := fun c u ↦ by change L (ι i (c • u.toContinuousMap)) = _; simp }
  have hΛ_bdd (i : Fin n) (f : C_c(K, ℝ)) : BddAbove (Λ i '' Icc 0 f) := by
    refine ⟨‖L‖ * ‖f.toContinuousMap‖, ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hgnorm : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg f.toContinuousMap)).mpr fun y ↦ by
        change ‖g y‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (CompactlySupportedContinuousMap.le_def.mp hg0 y)]
        exact (CompactlySupportedContinuousMap.le_def.mp hgf y).trans
          ((le_abs_self (f y)).trans (ContinuousMap.norm_coe_le_norm f.toContinuousMap y))
    exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hι_norm i _).trans hgnorm) (norm_nonneg L))
  let μp (i : Fin n) : Measure K :=
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (Λ i) (hΛ_bdd i))
  let μm (i : Fin n) : Measure K :=
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (Λ i) (hΛ_bdd i))
  let mp (i : Fin n) : Measure (Euc (Fin n)) := ((μp i).map Subtype.val).restrict (Ω : Set _)
  let mm (i : Fin n) : Measure (Euc (Fin n)) := ((μm i).map Subtype.val).restrict (Ω : Set _)
  let e (i : Fin n) : Euc (Fin n) := EuclideanSpace.single i 1
  let F : VecM n :=
    ∑ i : Fin n, ((mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i))
  have hconc_piece (ν : Measure (Euc (Fin n))) (v : Euc (Fin n)) :
      IsConcentratedOn ((ν.restrict (Ω : Set _)).withDensityᵥ (fun _ ↦ v)) (Ω : Set _) := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans_eq ?_
    rw [withDensity_apply _ Ω.isOpen.measurableSet.compl,
      Measure.restrict_restrict Ω.isOpen.measurableSet.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hF_conc : IsConcentratedOn F (Ω : Set _) := by
    change IsConcentratedOn (∑ i ∈ Finset.univ,
      ((mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i))) (Ω : Set _)
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    rw [Finset.sum_insert hi]
    exact ((hconc_piece _ _).sub (hconc_piece _ _)).add ih
  have hgrad_L (φ : 𝓓(Ω, ℝ)) :
      ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F] = L (gradientTestMap Ω φ) := by
    have hφ1 : ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
    have hcont_coord (i : Fin n) : Continuous (fun y : K ↦ (gradientTestMap Ω φ y).ofLp i) :=
      (EuclideanSpace.proj i).continuous.comp (gradientTestMap Ω φ).continuous
    let g_coord (i : Fin n) : C(K, ℝ) :=
      { toFun := fun y ↦ (gradientTestMap Ω φ y).ofLp i
        continuous_toFun := hcont_coord i }
    change ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; ∑ i ∈ Finset.univ,
      ((mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i))] = _
    rw [VectorMeasure.integral_finsetSum_vectorMeasure
      (fun _ _ ↦ integrable_grad_vecM _ hφ1 φ.hasCompactSupport)]
    have hterm (i : Fin n) :
        ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ;
            (mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i)] =
          L (ι i (g_coord i)) := by
      rw [VectorMeasure.integral_sub_vectorMeasure
          (integrable_grad_vecM _ hφ1 φ.hasCompactSupport)
          (integrable_grad_vecM _ hφ1 φ.hasCompactSupport),
        VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const _)
          (integrable_grad_vecM _ hφ1 φ.hasCompactSupport),
        VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const _)
          (integrable_grad_vecM _ hφ1 φ.hasCompactSupport)]
      have heval_meas (ν : Measure K) [IsFiniteMeasure ν] :
          ∫ x in (Ω : Set _), innerSL ℝ (gradient (φ : Euc (Fin n) → ℝ) x) (e i)
              ∂(ν.map Subtype.val) =
            ∫ y : K, (gradientTestMap Ω φ y).ofLp i ∂ν := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            simp [gradient_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (φ.tsupport_subset hm)],
          integral_map continuous_subtype_val.measurable.aemeasurable
            (continuous_inner.comp (((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
              (hφ1.continuous_fderiv one_ne_zero)).prodMk continuous_const)).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        change ⟪gradient (φ : Euc (Fin n) → ℝ) y.1, EuclideanSpace.single i 1⟫ = _
        rw [EuclideanSpace.inner_single_right, one_mul]
        rfl
      rw [heval_meas (μp i), heval_meas (μm i)]
      exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
        (hΛ_bdd i) (CompactlySupportedContinuousMap.continuousMapEquiv (g_coord i))
    have hsum_eq : ∑ i ∈ Finset.univ, ∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ;
        (mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i)] =
        ∑ i ∈ Finset.univ, L (ι i (g_coord i)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_eq, ← _root_.map_sum]
    congr 1
    ext y j
    have heval : ((∑ i : Fin n, ι i (g_coord i)) y).ofLp j =
          ∑ i : Fin n, (gradientTestMap Ω φ y).ofLp i *
            Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j := by
      simp [ι, g_coord, ContinuousMap.coe_sum, Finset.sum_apply, EuclideanSpace.single]
    rw [heval, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hij.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hrep : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set _) →
      ∫ᵛ x, φ x ∂[mulRR; -σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := by
    intro φ hφ hc hsupp
    let φ₀ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hc, hsupp⟩
    rw [VectorMeasure.integral_neg_vectorMeasure, neg_inj]
    exact (hL φ₀).symm.trans (hgrad_L φ₀).symm
  obtain ⟨hF_ext, hdiv⟩ :=
    isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq Ω.isOpen hF_conc hσ.neg hrep
  exact ⟨F, hF_ext, by rw [hdiv, neg_neg], hgrad_L⟩

/-- **Equivalence form of the Section 11 solution characterization (`main.tex` lines 4876–4884)**:
on a bounded open $\Omega \subseteq \mathbb{R}^n$, a signed measure $\sigma$ concentrated on
$\Omega$ admits $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ solving
$-\mathrm{div}\,\mathbf{F} = \sigma$ if and only if $\nabla\varphi \mapsto \sigma(\varphi)$ extends
to a continuous linear functional on $C(\overline{\Omega}, \mathbb{R}^n)$. -/
theorem isExtendedDivMeasure_and_neg_divMeasure_eq_iff_exists_extension
    (Ω : Opens (Euc (Fin n))) (hbdd : Bornology.IsBounded (Ω : Set (Euc (Fin n))))
    {σ : SignM n} (hσ : IsConcentratedOn σ (Ω : Set (Euc (Fin n)))) :
    let _ : CompactSpace (closure (Ω : Set (Euc (Fin n)))) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩)
    (∃ F : VecM n, IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧
      -divMeasure (Ω : Set (Euc (Fin n))) F = σ) ↔
    (∃ L : C(closure (Ω : Set (Euc (Fin n))), Euc (Fin n)) →L[ℝ] ℝ,
      ∀ φ : 𝓓(Ω, ℝ), L (gradientTestMap Ω φ) = ∫ᵛ x, (φ : Euc (Fin n) → ℝ) x ∂[mulRR; σ]) := by
  have : CompactSpace (closure (Ω : Set (Euc (Fin n)))) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩)
  constructor
  · rintro ⟨F, hF, hdiv⟩
    obtain ⟨L, -, hL⟩ :=
      exists_continuousLinearMap_of_isExtendedDivMeasure_neg_divMeasure_eq Ω hbdd hF hdiv
    exact ⟨L, fun φ ↦ (hL φ).2⟩
  · rintro ⟨L, hL⟩
    obtain ⟨F, hF, hdiv, -⟩ := exists_isExtendedDivMeasure_of_extension_gradientTestMap Ω hbdd hσ
      L hL
    exact ⟨F, hF, hdiv⟩

end SolutionCharacterization

end Papers.arxiv_2410_09214

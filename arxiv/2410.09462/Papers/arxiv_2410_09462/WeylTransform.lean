module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritika Singhal, N. Shravan Kumar,
   "Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform",
   arXiv:2410.09462, https://arxiv.org/abs/2410.09462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Plancherel
public import PaperLib.Analysis.Fourier.QuantumHarmonic.ReverseHausdorffYoung
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2410_09462.ApproxIdentity
public import Papers.arxiv_2410_09462.WeylTransformModels
public import TauCeti.MeasureTheory.Group.TypeTags
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# The Weyl Transform: Theorem 2.1, Lemma 2.2, Counterexample for `p > 2`, and Vector Extensions

This module formalizes Section 2 (`CWM.tex:95-171`) of Singhal and Shravan Kumar (arXiv:2410.09462)
on top of the Schrödinger representation and $L^1$ Weyl transform in `WeylTransformModels`:

1. **$L^2$ Plancherel, $L^p$ Hausdorff–Young ($1 < p \le 2$), and Theorem 2.1 (`CWM.tex:119-125`)**:
   `weylTransformL2`, `weylTransformLp`, `weylTransformL1_injective`, `twistedConvL2`,
   `theorem_2_1_banachAlgebra_L1`, `theorem_2_1_banachAlgebra_L2`, `theorem_2_1_plancherel`,
   `theorem_2_1_riemannLebesgue`, and `theorem_2_1_hausdorffYoung`.
2. **Lemma 2.2 (`CWM.tex:141-162`) and Case-1 counterexample for $p > 2$**:
   `lemma_2_2_twistedRightTranslate_Lp`, `lemma_2_2_twistedLeftTranslate_Lp`, and
   `erratum_lemma_2_2_p_gt_two_counterexample` on $G = \mathrm{Multiplicative}\,\mathbb{Z}$.
3. **Vector-valued and measure Weyl transforms (`CWM.tex:102-103, 170`)**: `vecWeylTransformL1`
   (multiplicativity and injectivity under `HasBoundedApproxIdentity A`), `twistedConvMeasureL1`,
   `vecWeylTransformMeasure`, and `scalarWeylTransformMeasure` (with injectivity).
-/

public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped CompactlySupported ENNReal InnerProductSpace NNReal QuantumHarmonic VectorMeasure

namespace Papers.arxiv_2410_09462

/-! ### Section 1: $L^2$ Plancherel, $L^p$ Hausdorff–Young, Injectivity, and Theorem 2.1 -/

section ScalarWeylPlancherel

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Plancherel Weyl transform $W_2 : L^2(G \times \widehat{G}) \simeq_{\mathrm{li}} S_2(L^2(G))$
(`CWM.tex:121`). -/
def weylTransformL2 (μG : Measure G) [μG.IsHaarMeasure] :
    Lp ℂ 2 (phaseMeasure μG) ≃ₗᵢ[ℂ]
      TauCeti.SchattenEnd ℂ (Lp ℂ 2 μG) 2 one_le_two :=
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
  (phaseToPlancherelLp μG 2).trans
    (QuantumHarmonic.quantumFourierPlancherel
      (isHeisenbergMultiplier_schrodinger μG)
      (isTopIrreducible_schrodinger μG)
      (isSquareIntegrableProjRep_schrodinger μG)).symm

/-- Compatibility between `weylTransformL2` and `weylTransformL1` on $L^1 \cap L^2$. -/
theorem weylTransformL2_eq_weylTransformL1 (μG : Measure G) [μG.IsHaarMeasure]
    (f₁ : Lp ℂ 1 (phaseMeasure μG)) (f₂ : Lp ℂ 2 (phaseMeasure μG))
    (hfg : (f₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (f₂ : G × PontryaginDual G → ℂ)) :
    (weylTransformL2 μG f₂).toContinuousLinearMap = weylTransformL1 μG f₁ := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
  let hm := isHeisenbergMultiplier_schrodinger μG
  let hirr := isTopIrreducible_schrodinger μG
  let hsq := isSquareIntegrableProjRep_schrodinger μG
  rw [weylTransformL1_eq_invQuantumFourier μG f₁]
  refine QuantumHarmonic.eq_invQuantumFourier_of_ae_eq hm hirr hsq (weylTransformL2 μG f₂)
    (L1.integrable_coeFn (phaseToPlancherelLp μG 1 f₁)) ?_
  have hq : QuantumHarmonic.quantumFourierPlancherel hm hirr hsq (weylTransformL2 μG f₂) =
      phaseToPlancherelLp μG 2 f₂ := by
    change QuantumHarmonic.quantumFourierPlancherel hm hirr hsq
      ((QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).symm
        (phaseToPlancherelLp μG 2 f₂)) = _
    exact (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).apply_symm_apply _
  rw [hq]
  have hmps := measurePreserving_symplecticEquiv_symm_schrodinger μG
  filter_upwards [coeFn_phaseToPlancherelLp μG 2 f₂, coeFn_phaseToPlancherelLp μG 1 f₁,
    hmps.quasiMeasurePreserving.ae hfg] with ξ h2 h1 heq
  rw [h2, h1, Function.comp_apply, Function.comp_apply, heq]

/-- Every simple function in $L^{q_1}$ also lies in $L^{q_2}$ for any $0 < q_1, q_2 < \infty$. -/
private lemma simpleFunc_memLp_change (μG : Measure G) [μG.IsHaarMeasure]
    {q₁ : ℝ≥0∞} (hq₁0 : q₁ ≠ 0) (hq₁top : q₁ ≠ ∞) (s : Lp.simpleFunc ℂ q₁ (phaseMeasure μG))
    {q₂ : ℝ≥0∞} (hq₂0 : q₂ ≠ 0) (hq₂top : q₂ ≠ ∞) :
    MemLp (s : G × PontryaginDual G → ℂ) q₂ (phaseMeasure μG) := by
  have hsf := Lp.simpleFunc.memLp s
  have h2 : MemLp (Lp.simpleFunc.toSimpleFunc s) q₂ (phaseMeasure μG) :=
    (SimpleFunc.memLp_iff hq₂0 hq₂top).mpr fun c hc ↦
      (SimpleFunc.memLp_iff hq₁0 hq₁top).mp hsf c hc
  exact h2.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun s)

/-- Compatibility of `twistedConvLp` and `twistedConvLpLeft 2` when the right factor lies in
$L^1 \cap L^2$. -/
private lemma twistedConvLp_ae_eq_twistedConvLpLeft_two (μG : Measure G) [μG.IsHaarMeasure]
    (f₁ g₁ : Lp ℂ 1 (phaseMeasure μG)) (g₂ : Lp ℂ 2 (phaseMeasure μG))
    (hg : (g₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (g₂ : G × PontryaginDual G → ℂ)) :
    (twistedConvLp μG f₁ g₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      (twistedConvLpLeft μG 2 f₁ g₂ : G × PontryaginDual G → ℂ) := by
  rw [twistedConvLp_def]
  filter_upwards [coeFn_twistedConvLpLeft μG ENNReal.one_ne_top f₁ g₁,
    coeFn_twistedConvLpLeft μG (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f₁ g₂] with p h1 h2
  rw [h1, h2, twistedConv_apply, twistedConv_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg] with q hq
  rw [hq]

/-- **Injectivity** of the scalar Weyl transform
$W : L^1(G \times \widehat{G}) \to \mathcal{B}(L^2(G))$. -/
theorem weylTransformL1_injective (μG : Measure G) [μG.IsHaarMeasure] :
    Function.Injective (weylTransformL1 μG) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hconv_simple : ∀ s : Lp.simpleFunc ℂ 1 (phaseMeasure μG),
      twistedConvLp μG f (s : Lp ℂ 1 (phaseMeasure μG)) = 0 := fun s ↦ by
    have hs2 := simpleFunc_memLp_change μG one_ne_zero ENNReal.one_ne_top s (q₂ := 2)
      (by norm_num) (by norm_num)
    set s₂ : Lp ℂ 2 (phaseMeasure μG) := hs2.toLp (s : G × PontryaginDual G → ℂ)
    have hae := twistedConvLp_ae_eq_twistedConvLpLeft_two μG f (s : Lp ℂ 1 (phaseMeasure μG)) s₂
      hs2.coeFn_toLp.symm
    have hW2 : (weylTransformL2 μG (twistedConvLpLeft μG 2 f s₂)).toContinuousLinearMap = 0 := by
      rw [weylTransformL2_eq_weylTransformL1 μG _ _ hae,
        weylTransformL1_twistedConv, hf, ContinuousLinearMap.zero_comp]
    have hc2_zero : twistedConvLpLeft μG 2 f s₂ = 0 := by
      apply (weylTransformL2 μG).injective
      apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
      rw [hW2, map_zero, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero]
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 1 (phaseMeasure μG),
      Lp.coeFn_zero ℂ 2 (phaseMeasure μG)] with p hp hz1 hz2
    rw [hp, hc2_zero, hz2, hz1]
  have hconv_all : ∀ g : Lp ℂ 1 (phaseMeasure μG), twistedConvLp μG f g = 0 := fun g ↦ by
    have hdense := Lp.simpleFunc.denseRange ENNReal.one_ne_top (E := ℂ) (μ := phaseMeasure μG)
    have hcont : Continuous (fun x : Lp ℂ 1 (phaseMeasure μG) ↦ twistedConvLp μG f x) := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / (‖f‖ + 1), by positivity, fun y hy ↦ ?_⟩
      rw [dist_eq_norm, twistedConvLp_def, twistedConvLp_def]
      have hsub : twistedConvLpLeft μG 1 f y - twistedConvLpLeft μG 1 f x =
          twistedConvLpLeft μG 1 f (y - x) := by
        have := twistedConvLpLeft_add_right μG ENNReal.one_ne_top f (y - x) x
        rw [sub_add_cancel] at this; exact (eq_sub_of_add_eq this.symm).symm
      rw [hsub]
      calc ‖twistedConvLpLeft μG 1 f (y - x)‖
          ≤ ‖f‖ * ‖y - x‖ := norm_twistedConvLpLeft_le μG f (y - x)
        _ ≤ (‖f‖ + 1) * ‖y - x‖ := by gcongr; linarith
        _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) := by gcongr; simpa [dist_eq_norm] using hy
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact congrFun (DenseRange.equalizer hdense hcont continuous_const (funext hconv_simple)) g
  have hten := tendsto_scalarTwistedApproxId_right μG ENNReal.one_ne_top f
  have hzero : ∀ U : TopologicalSpace.OpenNhdsOf (1 : G × PontryaginDual G),
      scalarTwistedConvLpRight μG 1 f (scalarTwistedApproxId μG U) = 0 := fun U ↦ by
    have heq : scalarTwistedConvLpRight μG 1 f (scalarTwistedApproxId μG U) =
        twistedConvLp μG f (scalarTwistedApproxId μG U) := by
      rw [scalarTwistedConvLpRight_def, twistedConvLp_eq_right, twistedConvLpRight_def]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (scalarTwistedApproxId μG U p)
          (twistedRightTranslateLp μG 1 p f),
        coeFn_rightMulLp μG 1 (scalarTwistedApproxId μG U p)
          (twistedRightTranslateLp μG 1 p f)] with q h1 h2
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact hconv_all (scalarTwistedApproxId μG U)
  exact tendsto_nhds_unique (hten.congr hzero) tendsto_const_nhds

/-- Operator-valued composition in the Hilbert–Schmidt class $S_2(H)$. -/
def schattenTwoComp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : TauCeti.SchattenEnd ℂ H 2 one_le_two) :
    TauCeti.SchattenEnd ℂ H 2 one_le_two :=
  ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
    TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule
      S.toContinuousLinearMap T.mem_finiteSubmodule⟩

/-- Underlying continuous linear map of `schattenTwoComp`. -/
@[simp]
theorem toContinuousLinearMap_schattenTwoComp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : TauCeti.SchattenEnd ℂ H 2 one_le_two) :
    (schattenTwoComp S T).toContinuousLinearMap =
      S.toContinuousLinearMap.comp T.toContinuousLinearMap := by rfl

/-- Submultiplicativity of the Hilbert–Schmidt norm:
$\|S \circ T\|_{S_2} \le \|S\|_{S_2} \|T\|_{S_2}$. -/
theorem norm_schattenTwoComp_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : TauCeti.SchattenEnd ℂ H 2 one_le_two) :
    ‖schattenTwoComp S T‖ ≤ ‖S‖ * ‖T‖ := by
  have hen : ‖schattenTwoComp S T‖ₑ ≤ ‖S‖ₑ * ‖T‖ₑ := by
    rw [TauCeti.SchattenSpace.enorm_eq_gauge, toContinuousLinearMap_schattenTwoComp]
    calc (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
            (S.toContinuousLinearMap.comp T.toContinuousLinearMap)
        ≤ ‖S.toContinuousLinearMap‖ₑ *
            (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
              T.toContinuousLinearMap :=
          TauCeti.OperatorIdealFamily.gauge_comp_left_le _ _ _
      _ ≤ ‖S‖ₑ * ‖T‖ₑ := by
          rw [← TauCeti.SchattenSpace.enorm_eq_gauge]
          gcongr
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le S)
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) hen
  simpa only [toReal_eNorm, ENNReal.toReal_mul] using h1

/-- Twisted convolution on $L^2(G \times \widehat{G})$ transported from Hilbert–Schmidt
composition via the Plancherel isomorphism `weylTransformL2` (`CWM.tex:120-121`). -/
def twistedConvL2 (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp ℂ 2 (phaseMeasure μG)) : Lp ℂ 2 (phaseMeasure μG) :=
  (weylTransformL2 μG).symm (schattenTwoComp (weylTransformL2 μG f) (weylTransformL2 μG g))

/-- Definitional unfolding of `twistedConvL2`. -/
lemma twistedConvL2_def (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp ℂ 2 (phaseMeasure μG)) :
    twistedConvL2 μG f g =
      (weylTransformL2 μG).symm
        (schattenTwoComp (weylTransformL2 μG f) (weylTransformL2 μG g)) := by rfl

/-- On $L^1 \cap L^2$, `twistedConvL2` agrees almost everywhere with `twistedConvLp`. -/
theorem twistedConvL2_eq_twistedConvLp (μG : Measure G) [μG.IsHaarMeasure]
    (f₁ g₁ : Lp ℂ 1 (phaseMeasure μG)) (f₂ g₂ : Lp ℂ 2 (phaseMeasure μG))
    (hf : (f₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (f₂ : G × PontryaginDual G → ℂ))
    (hg : (g₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (g₂ : G × PontryaginDual G → ℂ)) :
    (twistedConvL2 μG f₂ g₂ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      (twistedConvLp μG f₁ g₁ : G × PontryaginDual G → ℂ) := by
  set c₂ : Lp ℂ 2 (phaseMeasure μG) := twistedConvLpLeft μG 2 f₁ g₂
  have hc_ae := twistedConvLp_ae_eq_twistedConvLpLeft_two μG f₁ g₁ g₂ hg
  have hclm : (weylTransformL2 μG (twistedConvL2 μG f₂ g₂)).toContinuousLinearMap =
      (weylTransformL2 μG c₂).toContinuousLinearMap := by
    rw [twistedConvL2_def, LinearIsometryEquiv.apply_symm_apply,
      toContinuousLinearMap_schattenTwoComp,
      weylTransformL2_eq_weylTransformL1 μG f₁ f₂ hf,
      weylTransformL2_eq_weylTransformL1 μG g₁ g₂ hg,
      ← weylTransformL1_twistedConv,
      weylTransformL2_eq_weylTransformL1 μG (twistedConvLp μG f₁ g₁) c₂ hc_ae]
  have heq : twistedConvL2 μG f₂ g₂ = c₂ :=
    (weylTransformL2 μG).injective
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective hclm)
  rw [heq]
  exact hc_ae.symm

/-- Hausdorff–Young Weyl transform $W_p : L^p(G \times \widehat{G}) \toL[\mathbb{C}] S_q(L^2(G))$
for $1 < p \le 2$ and $1/p + 1/q = 1$ (`CWM.tex:123`). -/
def weylTransformLp (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
    Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) →L[ℂ]
      TauCeti.SchattenEnd ℂ (Lp ℂ 2 μG) q
        (QuantumHarmonic.one_le_of_le_two_holderConjugate hp1 hp2 hpq) :=
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  (QuantumHarmonic.invQuantumFourierLp
      (isHeisenbergMultiplier_schrodinger μG)
      (isTopIrreducible_schrodinger μG)
      (isSquareIntegrableProjRep_schrodinger μG) hp1 hp2 hpq).comp
    (phaseToPlancherelLp μG (ENNReal.ofReal p)).toLinearIsometry.toContinuousLinearMap

/-- Contraction bound $\|W_p(f)\|_{S_q} \le \|f\|_p$ for $1 < p \le 2$. -/
theorem norm_weylTransformLp_le (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    (f : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
    ‖weylTransformLp μG hp1 hp2 hpq f‖ ≤ ‖f‖ := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  have h := QuantumHarmonic.invQuantumFourierLp_apply_norm_le
    (isHeisenbergMultiplier_schrodinger μG)
    (isTopIrreducible_schrodinger μG)
    (isSquareIntegrableProjRep_schrodinger μG) hp1 hp2 hpq
    (phaseToPlancherelLp μG (ENNReal.ofReal p) f)
  simpa [weylTransformLp, LinearIsometryEquiv.norm_map] using h

/-- Compatibility between `weylTransformLp` and `weylTransformL2` on $L^p \cap L^2$. -/
theorem weylTransformLp_eq_weylTransformL2 (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    (f : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG))
    (g : Lp ℂ 2 (phaseMeasure μG))
    (hfg : (f : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (g : G × PontryaginDual G → ℂ)) :
    (weylTransformLp μG hp1 hp2 hpq f).toContinuousLinearMap =
      (weylTransformL2 μG g).toContinuousLinearMap := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  have hmps := measurePreserving_symplecticEquiv_symm_schrodinger μG
  refine QuantumHarmonic.invQuantumFourierLp_eq_plancherel_symm
    (isHeisenbergMultiplier_schrodinger μG)
    (isTopIrreducible_schrodinger μG)
    (isSquareIntegrableProjRep_schrodinger μG) hp1 hp2 hpq
    (phaseToPlancherelLp μG (ENNReal.ofReal p) f)
    (phaseToPlancherelLp μG 2 g) ?_
  filter_upwards [coeFn_phaseToPlancherelLp μG (ENNReal.ofReal p) f,
    coeFn_phaseToPlancherelLp μG 2 g, hmps.quasiMeasurePreserving.ae hfg] with ξ h1 h2 heq
  rw [h1, h2, Function.comp_apply, Function.comp_apply, heq]

private lemma continuous_weylTransformLp_toCLM (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
    Continuous fun x : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) ↦
      (weylTransformLp μG hp1 hp2 hpq x).toContinuousLinearMap := by
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  have hc := (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.schatten ℂ q
      (QuantumHarmonic.one_le_of_le_two_holderConjugate hp1 hp2 hpq)).operatorGauge
      (Lp ℂ 2 μG) (Lp ℂ 2 μG))).continuous.comp (weylTransformLp μG hp1 hp2 hpq).continuous
  exact hc.congr fun x ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply _

/-- Compatibility of `weylTransformLp` and `weylTransformL1` on $L^1 \cap L^p$ ($1 < p \le 2$). -/
theorem weylTransformLp_eq_weylTransformL1 (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    (f₁ : Lp ℂ 1 (phaseMeasure μG))
    (fp : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG))
    (hfg : (f₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (fp : G × PontryaginDual G → ℂ)) :
    (weylTransformLp μG hp1 hp2 hpq fp).toContinuousLinearMap = weylTransformL1 μG f₁ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  let μ := phaseMeasure μG
  let g := (Lp.aestronglyMeasurable f₁).mk f₁
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable f₁).stronglyMeasurable_mk
  have hfg1 : (f₁ : G × PontryaginDual G → ℂ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f₁).ae_eq_mk
  have hfgp : (fp : G × PontryaginDual G → ℂ) =ᵐ[μ] g := hfg.symm.trans hfg1
  let fn (n : ℕ) (x : G × PontryaginDual G) : ℂ := if ‖g x‖ ≤ (n : ℝ) then g x else 0
  have hfn_sm : ∀ n, StronglyMeasurable (fn n) := fun n ↦
    StronglyMeasurable.ite (measurableSet_le hg_sm.norm.measurable measurable_const)
      hg_sm stronglyMeasurable_const
  have hfn_le : ∀ n x, ‖fn n x‖ ≤ ‖g x‖ := fun n x ↦ by
    dsimp [fn]; split_ifs <;> simp [norm_nonneg]
  have hfn_sub : ∀ n x, ‖fn n x - g x‖ₑ ≤ (1 : ℝ≥0) * ‖g x‖ₑ := fun n x ↦ by
    dsimp [fn]; split_ifs <;> simp
  have hfn_bd : ∀ n x, ‖fn n x‖ ≤ (n : ℝ) := fun n x ↦ by
    dsimp [fn]; split_ifs with h
    · exact h
    · simp
  have hfn_m1 : ∀ n, MemLp (fn n) 1 μ := fun n ↦
    ((Lp.memLp f₁).ae_eq hfg1).norm.mono' (hfn_sm n).aestronglyMeasurable (.of_forall (hfn_le n))
  have hfn_mp : ∀ n, MemLp (fn n) (ENNReal.ofReal p) μ := fun n ↦
    ((Lp.memLp fp).ae_eq hfgp).norm.mono' (hfn_sm n).aestronglyMeasurable (.of_forall (hfn_le n))
  have hfn_m2 : ∀ n, MemLp (fn n) 2 μ := fun n ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hfn_sm n).aestronglyMeasurable).mpr ?_
    have hint1 : Integrable (fun x ↦ (n : ℝ) * ‖g x‖) μ :=
      ((L1.integrable_coeFn f₁).congr hfg1).norm.const_mul (n : ℝ)
    refine hint1.mono' ((hfn_sm n).norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul (hfn_bd n x) (hfn_le n x) (norm_nonneg _) (Nat.cast_nonneg n)
  have hpt : ∀ x, Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 (g x)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖g x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    simp [fn, hN.trans (Nat.cast_le.mpr hn)]
  have hten1 : Tendsto (fun n ↦ (hfn_m1 n).toLp (fn n)) atTop (𝓝 f₁) := by
    have hf1_eq : ((Lp.memLp f₁).ae_eq hfg1).toLp g = f₁ :=
      Lp.ext (((Lp.memLp f₁).ae_eq hfg1).coeFn_toLp.trans hfg1.symm)
    rw [← hf1_eq, Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top
      (.of_forall fun n ↦ (hfn_sm n).aestronglyMeasurable) ((Lp.memLp f₁).ae_eq hfg1)
      (.of_forall fun n ↦ .of_forall (hfn_sub n)) (.of_forall hpt)
  have htenp : Tendsto (fun n ↦ (hfn_mp n).toLp (fn n)) atTop (𝓝 fp) := by
    have hfp_eq : ((Lp.memLp fp).ae_eq hfgp).toLp g = fp :=
      Lp.ext (((Lp.memLp fp).ae_eq hfgp).coeFn_toLp.trans hfgp.symm)
    rw [← hfp_eq, Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
      (.of_forall fun n ↦ (hfn_sm n).aestronglyMeasurable) ((Lp.memLp fp).ae_eq hfgp)
      (.of_forall fun n ↦ .of_forall (hfn_sub n)) (.of_forall hpt)
  have heq_n : ∀ n : ℕ,
      (weylTransformLp μG hp1 hp2 hpq ((hfn_mp n).toLp (fn n))).toContinuousLinearMap =
        weylTransformL1 μG ((hfn_m1 n).toLp (fn n)) := fun n ↦ by
    rw [weylTransformLp_eq_weylTransformL2 μG hp1 hp2 hpq
        ((hfn_mp n).toLp (fn n)) ((hfn_m2 n).toLp (fn n))
        ((hfn_mp n).coeFn_toLp.trans (hfn_m2 n).coeFn_toLp.symm),
      weylTransformL2_eq_weylTransformL1 μG
        ((hfn_m1 n).toLp (fn n)) ((hfn_m2 n).toLp (fn n))
        ((hfn_m1 n).coeFn_toLp.trans (hfn_m2 n).coeFn_toLp.symm)]
  have hlimL := (continuous_weylTransformLp_toCLM μG hp1 hp2 hpq).continuousAt.tendsto.comp htenp
  have hlimR := (weylTransformL1 μG).continuous.continuousAt.tendsto.comp hten1
  exact tendsto_nhds_unique (hlimL.congr heq_n) hlimR

/-- **Theorem 2.1(i) ($p = 1$)** (`CWM.tex:120`): $L^1(G \times \widehat{G})$ is a Banach algebra
under twisted convolution (`twistedConvLp`): associative and submultiplicative. -/
theorem theorem_2_1_banachAlgebra_L1 (μG : Measure G) [μG.IsHaarMeasure] :
    (∀ f g h : Lp ℂ 1 (phaseMeasure μG),
      twistedConvLp μG (twistedConvLp μG f g) h = twistedConvLp μG f (twistedConvLp μG g h)) ∧
    (∀ f g : Lp ℂ 1 (phaseMeasure μG), ‖twistedConvLp μG f g‖ ≤ ‖f‖ * ‖g‖) :=
  ⟨fun f g h ↦ by
      conv_lhs => rw [twistedConvLp_def]
      conv_rhs => rw [twistedConvLp_def, twistedConvLp_def]
      exact twistedConvLpLeft_assoc μG ENNReal.one_ne_top f g h,
   fun f g ↦ by rw [twistedConvLp_def]; exact norm_twistedConvLpLeft_le μG f g⟩

/-- **Theorem 2.1(i) ($p = 2$)** (`CWM.tex:120`): $L^2(G \times \widehat{G})$ is a Banach algebra
under twisted convolution (`twistedConvL2`): associative and submultiplicative. -/
theorem theorem_2_1_banachAlgebra_L2 (μG : Measure G) [μG.IsHaarMeasure] :
    (∀ f g h : Lp ℂ 2 (phaseMeasure μG),
      twistedConvL2 μG (twistedConvL2 μG f g) h = twistedConvL2 μG f (twistedConvL2 μG g h)) ∧
    (∀ f g : Lp ℂ 2 (phaseMeasure μG), ‖twistedConvL2 μG f g‖ ≤ ‖f‖ * ‖g‖) := by
  refine ⟨fun f g h ↦ ?_, fun f g ↦ ?_⟩
  · apply (weylTransformL2 μG).injective
    apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
    simp [twistedConvL2, ContinuousLinearMap.comp_assoc]
  · rw [twistedConvL2_def, LinearIsometryEquiv.norm_map]
    calc ‖schattenTwoComp (weylTransformL2 μG f) (weylTransformL2 μG g)‖
        ≤ ‖weylTransformL2 μG f‖ * ‖weylTransformL2 μG g‖ := norm_schattenTwoComp_le _ _
      _ = ‖f‖ * ‖g‖ := by simp

/-- **Theorem 2.1(ii) (Plancherel Theorem)** (`CWM.tex:121`): `weylTransformL2` is an isometric
Banach-algebra isomorphism from $(L^2(G \times \widehat{G}), \times)$ onto
$(S_2(L^2(G)), \circ)$. -/
theorem theorem_2_1_plancherel (μG : Measure G) [μG.IsHaarMeasure] :
    (∀ f : Lp ℂ 2 (phaseMeasure μG), ‖weylTransformL2 μG f‖ = ‖f‖) ∧
    Function.Bijective (weylTransformL2 μG) ∧
    (∀ f g : Lp ℂ 2 (phaseMeasure μG),
      weylTransformL2 μG (twistedConvL2 μG f g) =
        schattenTwoComp (weylTransformL2 μG f) (weylTransformL2 μG g)) :=
  ⟨fun f ↦ (weylTransformL2 μG).norm_map f,
   (weylTransformL2 μG).bijective,
   fun f g ↦ by rw [twistedConvL2_def, LinearIsometryEquiv.apply_symm_apply]⟩

/-- **Theorem 2.1(iii) (Riemann–Lebesgue Lemma)** (`CWM.tex:122`): for every
$f \in L^1(G \times \widehat{G})$, $W(f)$ is a compact operator on $L^2(G)$, and $W$ is a bounded
Banach-algebra homomorphism $L^1(G \times \widehat{G}) \to \mathcal{B}_\infty(L^2(G))$. -/
theorem theorem_2_1_riemannLebesgue (μG : Measure G) [μG.IsHaarMeasure] :
    (∀ f : Lp ℂ 1 (phaseMeasure μG), IsCompactOperator (weylTransformL1 μG f)) ∧
    (∀ f : Lp ℂ 1 (phaseMeasure μG), ‖weylTransformL1 μG f‖ ≤ ‖f‖) ∧
    (∀ f g : Lp ℂ 1 (phaseMeasure μG),
      weylTransformL1 μG (twistedConvLp μG f g) =
        (weylTransformL1 μG f).comp (weylTransformL1 μG g)) := by
  refine ⟨fun f ↦ ?_, norm_weylTransformL1_le μG, weylTransformL1_twistedConv μG⟩
  have hdense := Lp.simpleFunc.denseRange ENNReal.one_ne_top (E := ℂ) (μ := phaseMeasure μG)
  have hmem : ∀ s : Lp.simpleFunc ℂ 1 (phaseMeasure μG),
      IsCompactOperator (weylTransformL1 μG (s : Lp ℂ 1 (phaseMeasure μG))) := fun s ↦ by
    have hs2 := simpleFunc_memLp_change μG one_ne_zero ENNReal.one_ne_top s (q₂ := 2)
      (by norm_num) (by norm_num)
    rw [← weylTransformL2_eq_weylTransformL1 μG (s : Lp ℂ 1 (phaseMeasure μG))
      (hs2.toLp (s : G × PontryaginDual G → ℂ)) hs2.coeFn_toLp.symm]
    have hlt := (weylTransformL2 μG (hs2.toLp (s : G × PontryaginDual G → ℂ))).gauge_lt_top
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    exact TauCeti.isCompactOperator_of_gauge_schatten_lt_top one_le_two hlt
  obtain ⟨u, hu_mem, hu_ten⟩ := mem_closure_iff_seq_limit.mp (hdense f)
  have hclosed : IsClosed {T : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  exact hclosed.mem_of_tendsto ((weylTransformL1 μG).continuous.continuousAt.tendsto.comp hu_ten)
    (.of_forall fun n ↦ by
      obtain ⟨s, hs⟩ := hu_mem n
      change IsCompactOperator (weylTransformL1 μG (u n))
      rw [← hs]
      exact hmem s)

/-- **Theorem 2.1(iv) (Hausdorff–Young Inequality)** (`CWM.tex:123`): for $1 < p < 2$ and
conjugate exponent $q$ ($1/p + 1/q = 1$), the Weyl transform maps $L^p(G \times \widehat{G})$
contractively into $S_q(L^2(G))$ and agrees with `weylTransformL1` on $L^1 \cap L^p$. -/
theorem theorem_2_1_hausdorffYoung (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
    (∀ f : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG),
      ‖weylTransformLp μG hp1 hp2.le hpq f‖ ≤ ‖f‖) ∧
    (∀ (f₁ : Lp ℂ 1 (phaseMeasure μG)) (fp : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)),
      (f₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG] (fp : G × PontryaginDual G → ℂ) →
      (weylTransformLp μG hp1 hp2.le hpq fp).toContinuousLinearMap = weylTransformL1 μG f₁) :=
  ⟨norm_weylTransformLp_le μG hp1 hp2.le hpq,
   weylTransformLp_eq_weylTransformL1 μG hp1 hp2.le hpq⟩

/-- **Lemma 2.2(i)** for $1 < p \le 2$ (`CWM.tex:145`):
$W(T^t_r f) = W(f)\,\rho(r)$ in $\mathcal{B}(L^2(G))$. -/
theorem lemma_2_2_twistedRightTranslate_Lp (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    (r : G × PontryaginDual G) (f : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
    (weylTransformLp μG hp1 hp2 hpq
        (twistedRightTranslateLp μG (ENNReal.ofReal p) r f)).toContinuousLinearMap =
      (weylTransformLp μG hp1 hp2 hpq f).toContinuousLinearMap.comp (schrodingerRepCLM μG r) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  have hdense := Lp.simpleFunc.denseRange (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (E := ℂ) (μ := phaseMeasure μG)
  have hcontW := continuous_weylTransformLp_toCLM μG hp1 hp2 hpq
  have hcontL : Continuous fun x : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) ↦
      (weylTransformLp μG hp1 hp2 hpq
        (twistedRightTranslateLp μG (ENNReal.ofReal p) r x)).toContinuousLinearMap :=
    hcontW.comp (twistedRightTranslateLp μG (ENNReal.ofReal p) r).continuous
  have hcontR : Continuous fun x : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) ↦
      (weylTransformLp μG hp1 hp2 hpq x).toContinuousLinearMap.comp (schrodingerRepCLM μG r) :=
    ((ContinuousLinearMap.compL ℂ (Lp ℂ 2 μG) (Lp ℂ 2 μG) (Lp ℂ 2 μG)).flip
      (schrodingerRepCLM μG r)).continuous.comp hcontW
  refine congrFun (DenseRange.equalizer hdense hcontL hcontR (funext fun s ↦ ?_)) f
  have hs1 := simpleFunc_memLp_change μG (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top s (q₂ := 1) one_ne_zero ENNReal.one_ne_top
  set s₁ : Lp ℂ 1 (phaseMeasure μG) := hs1.toLp (s : G × PontryaginDual G → ℂ)
  have hae_s : (s₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      ((s : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) : G × PontryaginDual G → ℂ) :=
    hs1.coeFn_toLp
  have hae_tr : (twistedRightTranslateLp μG 1 r s₁ : G × PontryaginDual G → ℂ)
      =ᵐ[phaseMeasure μG]
      (twistedRightTranslateLp μG (ENNReal.ofReal p) r
        (s : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) : G × PontryaginDual G → ℂ) := by
    have hmp := measurePreserving_mul_right (phaseMeasure μG) r⁻¹
    filter_upwards [coeFn_twistedRightTranslateLp μG 1 r s₁,
      coeFn_twistedRightTranslateLp μG (ENNReal.ofReal p) r
        (s : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)),
      hmp.quasiMeasurePreserving.ae hae_s] with x h1 h2 h3
    rw [h1, h2, twistedRightTranslate_apply, twistedRightTranslate_apply, h3]
  dsimp only [Function.comp_apply]
  rw [weylTransformLp_eq_weylTransformL1 μG hp1 hp2 hpq _ _ hae_tr,
    weylTransformLp_eq_weylTransformL1 μG hp1 hp2 hpq _ _ hae_s,
    lemma_2_2_twistedRightTranslate_L1]

/-- **Lemma 2.2(ii)** for $1 < p \le 2$ (`CWM.tex:146`):
$W(L^t_r f) = \rho(r)\,W(f)$ in $\mathcal{B}(L^2(G))$. -/
theorem lemma_2_2_twistedLeftTranslate_Lp (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    (r : G × PontryaginDual G) (f : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
    (weylTransformLp μG hp1 hp2 hpq
        (twistedLeftTranslateLp μG (ENNReal.ofReal p) r f)).toContinuousLinearMap =
      (schrodingerRepCLM μG r).comp (weylTransformLp μG hp1 hp2 hpq f).toContinuousLinearMap := by
  have : Fact (1 ≤ ENNReal.ofReal p) := QuantumHarmonic.fact_one_le_ofReal hp1.le
  have hdense := Lp.simpleFunc.denseRange (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (E := ℂ) (μ := phaseMeasure μG)
  have hcontW := continuous_weylTransformLp_toCLM μG hp1 hp2 hpq
  have hcontL : Continuous fun x : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) ↦
      (weylTransformLp μG hp1 hp2 hpq
        (twistedLeftTranslateLp μG (ENNReal.ofReal p) r x)).toContinuousLinearMap :=
    hcontW.comp (twistedLeftTranslateLp μG (ENNReal.ofReal p) r).continuous
  have hcontR : Continuous fun x : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG) ↦
      (schrodingerRepCLM μG r).comp (weylTransformLp μG hp1 hp2 hpq x).toContinuousLinearMap :=
    (ContinuousLinearMap.compL ℂ (Lp ℂ 2 μG) (Lp ℂ 2 μG) (Lp ℂ 2 μG)
      (schrodingerRepCLM μG r)).continuous.comp hcontW
  refine congrFun (DenseRange.equalizer hdense hcontL hcontR (funext fun s ↦ ?_)) f
  have hs1 := simpleFunc_memLp_change μG (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top s (q₂ := 1) one_ne_zero ENNReal.one_ne_top
  set s₁ : Lp ℂ 1 (phaseMeasure μG) := hs1.toLp (s : G × PontryaginDual G → ℂ)
  have hae_s : (s₁ : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      ((s : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) : G × PontryaginDual G → ℂ) :=
    hs1.coeFn_toLp
  have hae_tl : (twistedLeftTranslateLp μG 1 r s₁ : G × PontryaginDual G → ℂ)
      =ᵐ[phaseMeasure μG]
      (twistedLeftTranslateLp μG (ENNReal.ofReal p) r
        (s : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)) : G × PontryaginDual G → ℂ) := by
    have hmp := measurePreserving_mul_right (phaseMeasure μG) r⁻¹
    filter_upwards [coeFn_twistedLeftTranslateLp μG 1 r s₁,
      coeFn_twistedLeftTranslateLp μG (ENNReal.ofReal p) r
        (s : Lp ℂ (ENNReal.ofReal p) (phaseMeasure μG)),
      hmp.quasiMeasurePreserving.ae hae_s] with x h1 h2 h3
    rw [h1, h2, twistedLeftTranslate_apply, twistedLeftTranslate_apply, h3]
  dsimp only [Function.comp_apply]
  rw [weylTransformLp_eq_weylTransformL1 μG hp1 hp2 hpq _ _ hae_tl,
    weylTransformLp_eq_weylTransformL1 μG hp1 hp2 hpq _ _ hae_s,
    lemma_2_2_twistedLeftTranslate_L1]

end ScalarWeylPlancherel

/-! ### Section 2: Case-1 Disproof — Unboundedness of $W$ on $L^p$ for $p > 2$ -/

section CounterexamplePgtTwo

/-- **Case-1 Disproof** (`CWM.tex:101, 142`, arXiv:2410.09462): on
$G = \mathrm{Multiplicative}\,\mathbb{Z}$ with counting Haar measure, for every $p > 2$, the
Weyl transform $W$ on $L^1(G \times \widehat{G}) \cap L^p(G \times \widehat{G})$ is unbounded in
the $L^p \to \mathcal{B}(L^2(G))$ norm; hence $W$ does not extend continuously to $L^p$ for
$p > 2$ (contrary to the stated range $1 \le p < \infty$ in `CWM.tex:101, 142`). -/
theorem erratum_lemma_2_2_p_gt_two_counterexample :
    ∀ p : ℝ, 2 < p → ∀ C : ℝ,
      ∃ f : Lp ℂ 1 (phaseMeasure (Measure.count : Measure (Multiplicative ℤ))),
        MemLp (f : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ) → ℂ)
            (ENNReal.ofReal p) (phaseMeasure (Measure.count : Measure (Multiplicative ℤ))) ∧
          C * (eLpNorm (f : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ) → ℂ)
              (ENNReal.ofReal p)
              (phaseMeasure (Measure.count : Measure (Multiplicative ℤ)))).toReal <
            ‖weylTransformL1 (Measure.count : Measure (Multiplicative ℤ)) f‖ := by
  intro p hp C
  let μG : Measure (Multiplicative ℤ) := Measure.count
  let μD : Measure (PontryaginDual (Multiplicative ℤ)) := PontryaginDual.dualMeasure μG
  have hcompD : CompactSpace (PontryaginDual (Multiplicative ℤ)) :=
    TauCeti.circleEquivPontryaginDualInt.toHomeomorph.compactSpace
  have hμD_lt : μD Set.univ < ∞ := isCompact_univ.measure_lt_top
  have hμD_pos : 0 < μD Set.univ := isOpen_univ.measure_pos μD Set.univ_nonempty
  set c : ℝ := (μD Set.univ).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hμD_pos.ne' hμD_lt.ne
  have hp_pos : 0 < p := by linarith
  have hexp_pos : 0 < (1 : ℝ) / 2 - 1 / p := by
    rwa [sub_pos, one_div_lt_one_div hp_pos (by norm_num : (0 : ℝ) < 2)]
  have hten : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop.mp hten
    ((|C| + 1) * c ^ ((1 : ℝ) / p - 1) + 1)).exists_forall_of_atTop
  set N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have hN_big : (|C| + 1) * c ^ ((1 : ℝ) / p - 1) < (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    linarith [hN₀ N (le_max_left _ _)]
  let emb : ℤ ↪ Multiplicative ℤ := ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
  let S : Finset (Multiplicative ℤ) := (Finset.Icc (1 : ℤ) (N : ℤ)).map emb
  have hS_card : S.card = N := by rw [Finset.card_map, Int.card_Icc]; omega
  have hμG_S : μG (S : Set (Multiplicative ℤ)) = (N : ℝ≥0∞) := by
    rw [show μG = Measure.count from rfl, Measure.count_apply_finset, hS_card]
  have hμG_S_lt : μG (S : Set (Multiplicative ℤ)) < ∞ := hμG_S ▸ ENNReal.natCast_lt_top N
  let Aset : Set (Multiplicative ℤ × PontryaginDual (Multiplicative ℤ)) :=
    (S : Set (Multiplicative ℤ)) ×ˢ Set.univ
  have hA_meas : MeasurableSet Aset := (S.finite_toSet.measurableSet).prod MeasurableSet.univ
  have hμ_A : phaseMeasure μG Aset = (N : ℝ≥0∞) * μD Set.univ := by
    rw [phaseMeasure_def, Measure.prod_prod, hμG_S]
  have hμ_A_lt : phaseMeasure μG Aset < ∞ :=
    hμ_A ▸ ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hμD_lt
  let f : Lp ℂ 1 (phaseMeasure μG) := indicatorConstLp 1 hA_meas hμ_A_lt.ne (1 : ℂ)
  have hf_ae : (f : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ) → ℂ)
      =ᵐ[phaseMeasure μG] Aset.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  have hf_memp : MemLp (f : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ) → ℂ)
      (ENNReal.ofReal p) (phaseMeasure μG) :=
    (memLp_indicator_const (ENNReal.ofReal p) hA_meas.nullMeasurableSet (1 : ℂ)
      (Or.inr hμ_A_lt.ne)).ae_eq hf_ae.symm
  have hf_normp : (eLpNorm (f : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ) → ℂ)
      (ENNReal.ofReal p) (phaseMeasure μG)).toReal = ((N : ℝ) * c) ^ ((1 : ℝ) / p) := by
    rw [eLpNorm_congr_ae hf_ae,
      eLpNorm_indicator_const hA_meas.nullMeasurableSet
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]
    simp only [eNorm_one, one_mul, ENNReal.toReal_ofReal hp_pos.le, hμ_A]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div]
  let φ : Lp ℂ 2 μG := indicatorConstLp 2 S.finite_toSet.measurableSet hμG_S_lt.ne (1 : ℂ)
  have hφ_norm : ‖φ‖ = Real.sqrt (N : ℝ) := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      Measure.real, hμG_S, ENNReal.toReal_natCast, Real.sqrt_eq_rpow]
    norm_num
  have hμG_one : μG ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)) = 1 :=
    Measure.count_singleton 1
  have hμG_one_lt : μG ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)) < ∞ := by
    rw [hμG_one]; exact ENNReal.one_lt_top
  let δ : Lp ℂ 2 μG := indicatorConstLp 2 (MeasurableSet.singleton 1) hμG_one_lt.ne (1 : ℂ)
  have hδ_norm : ‖δ‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      Measure.real, hμG_one, ENNReal.toReal_one, Real.one_rpow]
  have count_ae_iff : ∀ {P : Multiplicative ℤ → Prop}, (∀ᵐ y ∂μG, P y) → ∀ y, P y := by
    intro P hP y; by_contra hny
    exact one_ne_zero ((Measure.count_singleton y : μG {y} = 1).symm.trans
      (measure_mono_null (Set.singleton_subset_iff.mpr hny) hP))
  have hφ_pt : ∀ y, φ y = (S : Set (Multiplicative ℤ)).indicator (fun _ ↦ (1 : ℂ)) y :=
    count_ae_iff indicatorConstLp_coeFn
  have hδ_pt : ∀ y, δ y = ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)).indicator
      (fun _ ↦ (1 : ℂ)) y := count_ae_iff indicatorConstLp_coeFn
  have hinner_pt : ∀ p' : Multiplicative ℤ × PontryaginDual (Multiplicative ℤ),
      ⟪δ, schrodingerRep μG p' φ⟫_ℂ =
        (S : Set (Multiplicative ℤ)).indicator (fun _ ↦ (1 : ℂ)) p'.1 := fun p' ↦ by
    have hrep_pt := count_ae_iff (coeFn_schrodingerRep μG p' φ)
    rw [L2.inner_def]
    have hfun : (fun y ↦ ⟪δ y, (schrodingerRep μG p' φ) y⟫_ℂ) =
        ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)).indicator
          (fun _ ↦ (S : Set (Multiplicative ℤ)).indicator (fun _ ↦ (1 : ℂ)) p'.1) := by
      funext y; rw [hδ_pt y, hrep_pt y]
      by_cases hy : y ∈ ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ))
      · rw [Set.mem_singleton_iff] at hy; subst hy; simp [Set.indicator_of_mem, hφ_pt]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, inner_zero_left]
    rw [hfun, integral_indicator_const _ (MeasurableSet.singleton 1),
      Measure.real, hμG_one, ENNReal.toReal_one, one_smul]
  have hpair : ⟪δ, weylTransformL1 μG f φ⟫_ℂ = (((N : ℝ) * c : ℝ) : ℂ) := by
    rw [weylTransformL1_apply]
    change (innerSL ℂ δ) (∫ p', f p' • schrodingerRep μG p' φ ∂phaseMeasure μG) = _
    rw [← (innerSL ℂ δ).integral_comp_comm (integrable_smul_schrodingerRep μG f φ)]
    have hfun : (fun p' ↦ (innerSL ℂ δ) (f p' • schrodingerRep μG p' φ))
        =ᵐ[phaseMeasure μG] Aset.indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hf_ae] with p' hp'
      rw [innerSL_apply_apply, inner_smul_right, hp', hinner_pt p']
      by_cases hx : p'.1 ∈ (S : Set (Multiplicative ℤ))
      · rw [Set.indicator_of_mem (show p' ∈ Aset from ⟨hx, Set.mem_univ _⟩),
          Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem (show p' ∉ Aset from fun h ↦ hx h.1),
          Set.indicator_of_notMem hx, mul_zero]
    rw [integral_congr_ae hfun, integral_indicator_const _ hA_meas, Measure.real,
      hμ_A, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.real_smul, mul_one]
  have hW_lower : c * Real.sqrt (N : ℝ) ≤ ‖weylTransformL1 μG f‖ := by
    have hcs : (N : ℝ) * c ≤ ‖weylTransformL1 μG f‖ * Real.sqrt (N : ℝ) := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) δ (weylTransformL1 μG f φ)
      rw [hpair, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hN_pos.le hc_pos.le),
        hδ_norm, one_mul] at h1
      exact h1.trans ((weylTransformL1 μG f).le_opNorm φ |>.trans_eq (by rw [hφ_norm]))
    rw [show (N : ℝ) * c = (c * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) by
      rw [mul_assoc, Real.mul_self_sqrt hN_pos.le, mul_comm]] at hcs
    exact le_of_mul_le_mul_right hcs (Real.sqrt_pos.mpr hN_pos)
  refine ⟨f, hf_memp, ?_⟩
  rw [hf_normp]
  have hstrict : C * ((N : ℝ) * c) ^ ((1 : ℝ) / p) < c * Real.sqrt (N : ℝ) := by
    have hrp : 0 < ((N : ℝ) * c) ^ ((1 : ℝ) / p) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : C * ((N : ℝ) * c) ^ ((1 : ℝ) / p) < (|C| + 1) * ((N : ℝ) * c) ^ ((1 : ℝ) / p) := by
      nlinarith [le_abs_self C]
    have h3 : (|C| + 1) * ((N : ℝ) * c) ^ ((1 : ℝ) / p) < c * Real.sqrt (N : ℝ) := by
      rw [Real.mul_rpow hN_pos.le hc_pos.le, Real.sqrt_eq_rpow]
      have hmul := mul_lt_mul_of_pos_right hN_big
        (mul_pos hc_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / p)))
      have hc1 : c ^ ((1 : ℝ) / p - 1) * c = c ^ ((1 : ℝ) / p) := by
        conv_lhs => arg 2; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc_pos]; ring_nf
      have hN1 : (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (N : ℝ) ^ ((1 : ℝ) / p) =
          (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hN_pos]; ring_nf
      linarith [show (|C| + 1) * c ^ ((1 : ℝ) / p - 1) * (c * (N : ℝ) ^ ((1 : ℝ) / p)) =
          (|C| + 1) * ((N : ℝ) ^ ((1 : ℝ) / p) * c ^ ((1 : ℝ) / p)) by rw [← hc1]; ring,
        show (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (c * (N : ℝ) ^ ((1 : ℝ) / p)) =
          c * (N : ℝ) ^ ((1 : ℝ) / 2) by rw [← hN1]; ring]
    exact h1.trans h3
  exact hstrict.trans_le hW_lower

end CounterexamplePgtTwo

/-! ### Section 3: Vector-Valued Weyl Transform on $L^1(G \times \widehat{G}; A)$ (`CWM.tex:170`) -/

section VectorWeyl

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]

private def vecWeylTransformL1Op (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) : Lp A 2 μG →L[ℂ] Lp A 2 μG :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ p, leftMulLpG μG (f p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG
      map_add' := fun φ ψ ↦ by
        simp_rw [map_add]
        exact integral_add (integrable_leftMulLpG_vecSchrodingerRep μG f φ)
          (integrable_leftMulLpG_vecSchrodingerRep μG f ψ)
      map_smul' := fun c φ ↦ by
        simp_rw [map_smul, RingHom.id_apply]
        exact integral_smul c (fun p ↦ leftMulLpG μG (f p) (vecSchrodingerRep μG p φ)) }
    ‖f‖
    fun φ ↦ by
      calc ‖∫ p, leftMulLpG μG (f p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG‖
          ≤ ∫ p, ‖leftMulLpG μG (f p) (vecSchrodingerRep μG p φ)‖ ∂phaseMeasure μG :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p, ‖f p‖ * ‖φ‖ ∂phaseMeasure μG :=
            integral_mono (integrable_leftMulLpG_vecSchrodingerRep μG f φ).norm
              ((L1.integrable_coeFn f).norm.mul_const ‖φ‖) fun p ↦
                (norm_leftMulLpG_le μG (f p) _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
        _ = ‖f‖ * ‖φ‖ := by rw [integral_mul_const, L1.norm_eq_integral_norm]

omit [CompleteSpace A] in
private lemma norm_vecWeylTransformL1Op_le (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) : ‖vecWeylTransformL1Op μG f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- Vector-valued Weyl transform
$W_A : L^1(G \times \widehat{G}; A) \toL[\mathbb{C}] \mathcal{B}(L^2(G; A))$ (`CWM.tex:170`). -/
def vecWeylTransformL1 (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →L[ℂ] (Lp A 2 μG →L[ℂ] Lp A 2 μG) :=
  LinearMap.mkContinuous
    { toFun := vecWeylTransformL1Op μG
      map_add' := fun f g ↦ ContinuousLinearMap.ext fun φ ↦ by
        change ∫ p, leftMulLpG μG ((f + g : Lp A 1 (phaseMeasure μG)) p)
            (vecSchrodingerRep μG p φ) ∂phaseMeasure μG =
          (∫ p, leftMulLpG μG (f p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG) +
            ∫ p, leftMulLpG μG (g p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG
        rw [← integral_add (integrable_leftMulLpG_vecSchrodingerRep μG f φ)
          (integrable_leftMulLpG_vecSchrodingerRep μG g φ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with p hp
        rw [hp, Pi.add_apply, ← leftMulLpGBilin_apply, map_add, add_apply,
          leftMulLpGBilin_apply, leftMulLpGBilin_apply]
      map_smul' := fun c f ↦ ContinuousLinearMap.ext fun φ ↦ by
        change ∫ p, leftMulLpG μG ((c • f : Lp A 1 (phaseMeasure μG)) p)
            (vecSchrodingerRep μG p φ) ∂phaseMeasure μG =
          c • ∫ p, leftMulLpG μG (f p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with p hp
        rw [hp, Pi.smul_apply, ← leftMulLpGBilin_apply, map_smul, smul_apply,
          leftMulLpGBilin_apply] }
    1
    fun f ↦ by
      rw [one_mul]
      exact norm_vecWeylTransformL1Op_le μG f

omit [CompleteSpace A] in
/-- Evaluation formula for `vecWeylTransformL1`. -/
theorem vecWeylTransformL1_apply (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) (φ : Lp A 2 μG) :
    vecWeylTransformL1 μG f φ =
      ∫ p, leftMulLpG μG (f p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG := by rfl

omit [CompleteSpace A] in
/-- Contraction bound $\|W_A(f)\|_{\mathrm{op}} \le \|f\|_1$. -/
theorem norm_vecWeylTransformL1_le (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    ‖vecWeylTransformL1 μG f‖ ≤ ‖f‖ :=
  norm_vecWeylTransformL1Op_le μG f

omit [CompleteSpace A] in
/-- Vector-valued Lemma 2.2(i): $W_A(T^t_p f) = W_A(f)\,\rho_A(p)$. -/
theorem vecWeylTransformL1_twistedRightTranslate (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)) :
    vecWeylTransformL1 μG (twistedRightTranslateLp μG 1 p f) =
      (vecWeylTransformL1 μG f).comp (vecSchrodingerRepCLM μG p) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, vecSchrodingerRepCLM_apply, vecWeylTransformL1_apply,
    vecWeylTransformL1_apply]
  have h1 : (∫ q, leftMulLpG μG (f q)
        (vecSchrodingerRep μG q (vecSchrodingerRep μG p φ)) ∂phaseMeasure μG) =
      ∫ q, leftMulLpG μG ((schrodingerMultiplier q p : ℂ) • f q)
        (vecSchrodingerRep μG (q * p) φ) ∂phaseMeasure μG := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [vecSchrodingerRep_comp, map_smul]
    symm
    rw [← leftMulLpGBilin_apply, map_smul, smul_apply, leftMulLpGBilin_apply]
  rw [h1]
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  have h2 := hmp.integral_comp (Homeomorph.mulRight p⁻¹).toMeasurableEquiv.measurableEmbedding
    (fun q ↦ leftMulLpG μG ((schrodingerMultiplier q p : ℂ) • f q)
      (vecSchrodingerRep μG (q * p) φ))
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_twistedRightTranslateLp μG 1 p f] with q hq
  rw [hq, twistedRightTranslate_apply, inv_mul_cancel_right, schrodingerMultiplier_apply]
  simp only [Prod.fst_mul, Prod.fst_inv]

/-- Vector-valued Lemma 2.2(ii): $W_A(L^t_p f) = \rho_A(p)\,W_A(f)$. -/
theorem vecWeylTransformL1_twistedLeftTranslate (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)) :
    vecWeylTransformL1 μG (twistedLeftTranslateLp μG 1 p f) =
      (vecSchrodingerRepCLM μG p).comp (vecWeylTransformL1 μG f) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, vecWeylTransformL1_apply, vecWeylTransformL1_apply]
  rw [← (vecSchrodingerRepCLM μG p).integral_comp_comm
    (integrable_leftMulLpG_vecSchrodingerRep μG f φ)]
  have h1 : (∫ q, vecSchrodingerRepCLM μG p
        (leftMulLpG μG (f q) (vecSchrodingerRep μG q φ)) ∂phaseMeasure μG) =
      ∫ q, leftMulLpG μG ((schrodingerMultiplier p q : ℂ) • f q)
        (vecSchrodingerRep μG (p * q) φ) ∂phaseMeasure μG := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [vecSchrodingerRepCLM_apply, ← leftMulLpG_vecSchrodingerRep, vecSchrodingerRep_comp,
      map_smul]
    symm
    rw [← leftMulLpGBilin_apply, map_smul, smul_apply, leftMulLpGBilin_apply]
  rw [h1]
  have hmp := measurePreserving_mul_left (phaseMeasure μG) p⁻¹
  have h2 := hmp.integral_comp (Homeomorph.mulLeft p⁻¹).toMeasurableEquiv.measurableEmbedding
    (fun q ↦ leftMulLpG μG ((schrodingerMultiplier p q : ℂ) • f q)
      (vecSchrodingerRep μG (p * q) φ))
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p f] with q hq
  rw [hq, twistedLeftTranslate_apply, mul_inv_cancel_left, schrodingerMultiplier_apply,
    mul_comm p⁻¹ q, Prod.snd_mul, Prod.snd_inv]

/-- Intertwining of `vecWeylTransformL1` with left multiplication by $a \in A$. -/
theorem vecWeylTransformL1_leftMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (a : A) (f : Lp A 1 (phaseMeasure μG)) :
    vecWeylTransformL1 μG (leftMulLp μG 1 a f) =
      (leftMulLpG μG a).comp (vecWeylTransformL1 μG f) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, vecWeylTransformL1_apply, vecWeylTransformL1_apply,
    ← (leftMulLpG μG a).integral_comp_comm (integrable_leftMulLpG_vecSchrodingerRep μG f φ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_leftMulLp μG 1 a f] with p hp
  rw [hp, leftMulLpG_mul]

/-- Multiplicativity of `vecWeylTransformL1`:
$W_A(f \times g) = W_A(f) \circ W_A(g)$ (`CWM.tex:170`). -/
theorem vecWeylTransformL1_twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) :
    vecWeylTransformL1 μG (twistedConvLp μG f g) =
      (vecWeylTransformL1 μG f).comp (vecWeylTransformL1 μG g) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, twistedConvLp_def, twistedConvLpLeft_def]
  let ev : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A 2 μG :=
    (ContinuousLinearMap.apply ℂ (Lp A 2 μG) φ).comp (vecWeylTransformL1 μG)
  change ev (∫ p, leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g) ∂phaseMeasure μG) =
    vecWeylTransformL1 μG f (vecWeylTransformL1 μG g φ)
  rw [← ev.integral_comp_comm
    (integrable_leftMul_twistedLeftTranslateLp μG ENNReal.one_ne_top f g),
    vecWeylTransformL1_apply]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  change vecWeylTransformL1 μG (leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g)) φ = _
  rw [vecWeylTransformL1_leftMulLp, ContinuousLinearMap.comp_apply,
    vecWeylTransformL1_twistedLeftTranslate, ContinuousLinearMap.comp_apply,
    vecSchrodingerRepCLM_apply]

/-- Injectivity of the vector-valued Weyl transform $W_A$ on $L^1(G \times \widehat{G}; A)$
whenever $A$ has a bounded approximate identity. -/
theorem vecWeylTransformL1_injective (μG : Measure G) [μG.IsHaarMeasure]
    (hA : HasBoundedApproxIdentity A) :
    Function.Injective (vecWeylTransformL1 (A := A) μG) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hright_zero : ∀ a : A, rightMulLp μG 1 a f = 0 := by
    intro a
    have hcomp_zero : ∀ ℓ : StrongDual ℂ A,
        ℓ.compLpL 1 (phaseMeasure μG) (rightMulLp μG 1 a f) = 0 := by
      intro ℓ
      apply weylTransformL1_injective μG
      refine ContinuousLinearMap.ext fun φ ↦ ?_
      rw [map_zero, zero_apply, weylTransformL1_apply]
      let ιa : ℂ →L[ℂ] A := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a
      let φa : Lp A 2 μG := ιa.compLpL 2 μG φ
      let Lℓ : Lp A 2 μG →L[ℂ] Lp ℂ 2 μG := ℓ.compLpL 2 μG
      have h0 : Lℓ (vecWeylTransformL1 μG f φa) = 0 := by
        rw [hf, zero_apply, map_zero]
      rw [← h0, vecWeylTransformL1_apply,
        ← Lℓ.integral_comp_comm (integrable_leftMulLpG_vecSchrodingerRep μG f φa)]
      refine integral_congr_ae ?_
      filter_upwards [ℓ.coeFn_compLpL (rightMulLp μG 1 a f),
        coeFn_rightMulLp μG 1 a f] with p hp1 hp2
      apply Lp.ext
      have hmp := measurePreserving_mul_left μG p.1
      filter_upwards [Lp.coeFn_smul
          ((ℓ.compLpL 1 (phaseMeasure μG) (rightMulLp μG 1 a f)) p)
          (schrodingerRep μG p φ),
        coeFn_schrodingerRep μG p φ,
        ℓ.coeFn_compLpL (leftMulLpG μG (f p) (vecSchrodingerRep μG p φa)),
        coeFn_leftMulLpG μG (f p) (vecSchrodingerRep μG p φa),
        coeFn_vecSchrodingerRep μG p φa,
        hmp.quasiMeasurePreserving.ae (ιa.coeFn_compLpL φ)]
        with y h1 h2 h3 h4 h5 h6
      dsimp only [Lℓ, φa] at h3 h4 h5 ⊢
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, hp1, hp2, h3, h4, h5,
        vecSchrodingerAction_apply, h6]
      change ℓ (f p * a) * ((p.2 y : ℂ) * φ (p.1 * y)) =
        ℓ (f p * ((p.2 y : ℂ) • (φ (p.1 * y) • a)))
      rw [smul_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    set g : Lp A 1 (phaseMeasure μG) := rightMulLp μG 1 a f
    have hset : ∀ s : Set (G × PontryaginDual G), MeasurableSet s → phaseMeasure μG s < ∞ →
        ∫ p in s, g p ∂phaseMeasure μG = 0 := fun s _ _ ↦ by
      refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ℓ ↦ ?_
      rw [← ℓ.integral_comp_comm (L1.integrable_coeFn g).integrableOn]
      have hae : (fun p ↦ ℓ (g p)) =ᵐ[(phaseMeasure μG).restrict s]
          (fun _ : G × PontryaginDual G ↦ (0 : ℂ)) :=
        ae_restrict_of_ae (by
          filter_upwards [ℓ.coeFn_compLpL g,
            Lp.coeFn_zero ℂ 1 (phaseMeasure μG)] with p hp1 hp2
          rw [← hp1, hcomp_zero ℓ, hp2, Pi.zero_apply])
      rw [integral_congr_ae hae, integral_zero]
    have hae0 : (g : G × PontryaginDual G → A) =ᵐ[phaseMeasure μG] 0 :=
      ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ _ ↦ (L1.integrable_coeFn g).integrableOn) hset
    exact Lp.ext (hae0.trans (Lp.coeFn_zero A 1 (phaseMeasure μG)).symm)
  obtain ⟨C, l, hC, hl, hbd, _, hR⟩ := (hasBoundedApproxIdentity_iff A).mp hA
  have hten := tendsto_rightMulLp_of_boundedApproxId μG ENNReal.one_ne_top hC hbd hR f
  exact tendsto_nhds_unique (hten.congr hright_zero) tendsto_const_nhds

/-! ### Section 4: Vector-Valued and Scalar Measure Weyl Transforms (`CWM.tex:102-103, 170`) -/

/-- Real-bilinear left multiplication pairing $L^2(G; A) \times A \to L^2(G; A)$. -/
def leftMulLpGBilinReal (μG : Measure G) :
    Lp A 2 μG →L[ℝ] A →L[ℝ] Lp A 2 μG :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ((leftMulLpGBilin μG).flip φ).restrictScalars ℝ
      map_add' := fun φ ψ ↦ ContinuousLinearMap.ext fun a ↦ by
        change (leftMulLpGBilin μG).flip (φ + ψ) a =
          (leftMulLpGBilin μG).flip φ a + (leftMulLpGBilin μG).flip ψ a
        simp only [add_apply, ContinuousLinearMap.flip_apply, leftMulLpGBilin_apply, map_add]
      map_smul' := fun c φ ↦ ContinuousLinearMap.ext fun a ↦ by
        change (leftMulLpGBilin μG).flip (c • φ) a = c • (leftMulLpGBilin μG).flip φ a
        simp only [ContinuousLinearMap.flip_apply, leftMulLpGBilin_apply]
        exact ((leftMulLpG μG a).restrictScalars ℝ).map_smul c φ }
    1
    fun φ ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun a ↦ ?_
      change ‖(leftMulLpGBilin μG).flip φ a‖ ≤ ‖φ‖ * ‖a‖
      rw [ContinuousLinearMap.flip_apply, leftMulLpGBilin_apply, mul_comm]
      exact norm_leftMulLpG_le μG a φ

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] in
/-- Evaluation of `leftMulLpGBilinReal`. -/
lemma leftMulLpGBilinReal_apply (μG : Measure G)
    (φ : Lp A 2 μG) (a : A) : leftMulLpGBilinReal μG φ a = leftMulLpG μG a φ :=
  (ContinuousLinearMap.flip_apply _ _ _).trans (leftMulLpGBilin_apply μG a φ)

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] in
private lemma norm_leftMulLpGBilinReal_le (μG : Measure G) :
    ‖leftMulLpGBilinReal (A := A) μG‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Real-bilinear left multiplication pairing
$L^1(G \times \widehat{G}; A) \times A \to L^1(G \times \widehat{G}; A)$. -/
def leftMulLp1BilinReal (μG : Measure G) [μG.IsHaarMeasure] :
    Lp A 1 (phaseMeasure μG) →L[ℝ] A →L[ℝ] Lp A 1 (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((leftMulLpBilin μG 1).flip g).restrictScalars ℝ
      map_add' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun a ↦ by
        change (leftMulLpBilin μG 1).flip (g₁ + g₂) a =
          (leftMulLpBilin μG 1).flip g₁ a + (leftMulLpBilin μG 1).flip g₂ a
        simp only [add_apply, ContinuousLinearMap.flip_apply, leftMulLpBilin_apply, map_add]
      map_smul' := fun c g ↦ ContinuousLinearMap.ext fun a ↦ by
        change (leftMulLpBilin μG 1).flip (c • g) a = c • (leftMulLpBilin μG 1).flip g a
        simp only [ContinuousLinearMap.flip_apply, leftMulLpBilin_apply]
        exact ((leftMulLp μG 1 a).restrictScalars ℝ).map_smul c g }
    1
    fun g ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun a ↦ ?_
      change ‖(leftMulLpBilin μG 1).flip g a‖ ≤ ‖g‖ * ‖a‖
      rw [ContinuousLinearMap.flip_apply, leftMulLpBilin_apply, mul_comm]
      exact norm_leftMulLp_le μG 1 a g

omit [CompleteSpace A] in
/-- Evaluation of `leftMulLp1BilinReal`. -/
lemma leftMulLp1BilinReal_apply (μG : Measure G) [μG.IsHaarMeasure]
    (g : Lp A 1 (phaseMeasure μG)) (a : A) :
    leftMulLp1BilinReal μG g a = leftMulLp μG 1 a g :=
  (ContinuousLinearMap.flip_apply _ _ _).trans (congrArg (· g) (leftMulLpBilin_apply μG 1 a))

omit [CompleteSpace A] in
private lemma norm_leftMulLp1BilinReal_le (μG : Measure G) [μG.IsHaarMeasure] :
    ‖leftMulLp1BilinReal (A := A) μG‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma integrable_vecSchrodingerRep_variation (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A) (φ : Lp A 2 μG) :
    (ν : VectorMeasure (G × PontryaginDual G) A).Integrable
      (fun p ↦ vecSchrodingerRep μG p φ) := by
  have : IsFiniteMeasure (ν : VectorMeasure (G × PontryaginDual G) A).variation := inferInstance
  exact Integrable.of_bound (continuous_vecSchrodingerRep μG φ).aestronglyMeasurable ‖φ‖
    (.of_forall fun p ↦ by rw [LinearIsometryEquiv.norm_map])

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma integrable_twistedLeftTranslate_variation (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A)
    (f : Lp A 1 (phaseMeasure μG)) :
    (ν : VectorMeasure (G × PontryaginDual G) A).Integrable
      (fun p ↦ twistedLeftTranslateLp μG 1 p f) := by
  have : IsFiniteMeasure (ν : VectorMeasure (G × PontryaginDual G) A).variation := inferInstance
  exact Integrable.of_bound
    (continuous_twistedLeftTranslateLp μG ENNReal.one_ne_top f).aestronglyMeasurable ‖f‖
    (.of_forall fun p ↦ by rw [LinearIsometryEquiv.norm_map])

/-- Twisted convolution $\nu \times f \in L^1(G \times \widehat{G}; A)$ of a bounded-variation
vector measure $\nu \in M(G \times \widehat{G}; A)$ with $f \in L^1(G \times \widehat{G}; A)$. -/
def twistedConvMeasureL1 (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A)
    (f : Lp A 1 (phaseMeasure μG)) : Lp A 1 (phaseMeasure μG) :=
  ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
    ∂[leftMulLp1BilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)]

omit [CompleteSpace A] in
/-- Definitional unfolding of `twistedConvMeasureL1`. -/
lemma twistedConvMeasureL1_def (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A)
    (f : Lp A 1 (phaseMeasure μG)) :
    twistedConvMeasureL1 μG ν f =
      ∫ᵛ p, twistedLeftTranslateLp μG 1 p f
        ∂[leftMulLp1BilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)] := by rfl

omit [CompleteSpace A] in
/-- Norm bound $\|\nu \times f\|_1 \le \|\nu\|\,\|f\|_1$. -/
theorem norm_twistedConvMeasureL1_le (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A)
    (f : Lp A 1 (phaseMeasure μG)) :
    ‖twistedConvMeasureL1 μG ν f‖ ≤ ‖ν‖ * ‖f‖ := by
  have : IsFiniteMeasure (ν : VectorMeasure (G × PontryaginDual G) A).variation := inferInstance
  have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (B := leftMulLp1BilinReal μG)
    (μ := (ν : VectorMeasure (G × PontryaginDual G) A))
    (.of_forall fun p ↦ show ‖twistedLeftTranslateLp μG 1 p f‖ ≤ ‖f‖ by
      rw [LinearIsometryEquiv.norm_map])
  calc ‖twistedConvMeasureL1 μG ν f‖
      ≤ ‖f‖ * ‖leftMulLp1BilinReal (A := A) μG‖ *
          (ν : VectorMeasure (G × PontryaginDual G) A).variation.real Set.univ := h1
    _ ≤ ‖f‖ * 1 * ‖ν‖ := by
        rw [VectorMeasure.boundedVariationSubmodule.norm_def]
        gcongr; exact norm_leftMulLp1BilinReal_le μG
    _ = ‖ν‖ * ‖f‖ := by ring

/-- Vector-valued Weyl transform $W_A(\nu) \in \mathcal{B}(L^2(G; A))$ of a bounded-variation
vector measure $\nu \in M(G \times \widehat{G}; A)$ (`CWM.tex:102-103, 170`). -/
def vecWeylTransformMeasure (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A) :
    Lp A 2 μG →L[ℂ] Lp A 2 μG :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ∫ᵛ p, vecSchrodingerRep μG p φ
          ∂[leftMulLpGBilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)]
      map_add' := fun φ ψ ↦ by
        simp_rw [map_add]
        exact VectorMeasure.integral_fun_add
          (integrable_vecSchrodingerRep_variation μG ν φ)
          (integrable_vecSchrodingerRep_variation μG ν ψ)
      map_smul' := fun c φ ↦ by
        simp_rw [map_smul, RingHom.id_apply]
        let S : Lp A 2 μG →L[ℝ] Lp A 2 μG := (c • (1 : Lp A 2 μG →L[ℂ] Lp A 2 μG)).restrictScalars ℝ
        have hcomp : ((ContinuousLinearMap.compL ℝ A (Lp A 2 μG) (Lp A 2 μG) S).comp
            (leftMulLpGBilinReal μG)) = (leftMulLpGBilinReal μG).comp S := by
          refine ContinuousLinearMap.ext fun ψ ↦ ContinuousLinearMap.ext fun a ↦ ?_
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
            leftMulLpGBilinReal_apply]
          change c • leftMulLpG μG a ψ = leftMulLpG μG a (c • ψ); rw [map_smul]
        have hL := VectorMeasure.continuousLinearMap_apply_integral
          (B := leftMulLpGBilinReal μG) (C := S) (integrable_vecSchrodingerRep_variation μG ν φ)
        have hR := VectorMeasure.integral_continuousLinearMap_comp
          (B := leftMulLpGBilinReal μG) (C := S) (integrable_vecSchrodingerRep_variation μG ν φ)
        rw [← hcomp] at hR; exact hR.trans hL.symm }
    ‖ν‖
    fun φ ↦ by
      have : IsFiniteMeasure (ν : VectorMeasure (G × PontryaginDual G) A).variation := inferInstance
      have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (B := leftMulLpGBilinReal μG)
        (μ := (ν : VectorMeasure (G × PontryaginDual G) A))
        (.of_forall fun p ↦ show ‖vecSchrodingerRep μG p φ‖ ≤ ‖φ‖ by
          rw [LinearIsometryEquiv.norm_map])
      calc ‖∫ᵛ p, vecSchrodingerRep μG p φ
              ∂[leftMulLpGBilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)]‖
          ≤ ‖φ‖ * ‖leftMulLpGBilinReal (A := A) μG‖ *
              (ν : VectorMeasure (G × PontryaginDual G) A).variation.real Set.univ := h1
        _ ≤ ‖φ‖ * 1 * ‖ν‖ := by
            rw [VectorMeasure.boundedVariationSubmodule.norm_def]
            gcongr; exact norm_leftMulLpGBilinReal_le μG
        _ = ‖ν‖ * ‖φ‖ := by ring

/-- Evaluation of `vecWeylTransformMeasure`. -/
lemma vecWeylTransformMeasure_apply (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A) (φ : Lp A 2 μG) :
    vecWeylTransformMeasure μG ν φ =
      ∫ᵛ p, vecSchrodingerRep μG p φ
        ∂[leftMulLpGBilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)] := by rfl

/-- Operator norm bound $\|W_A(\nu)\|_{\mathrm{op}} \le \|\nu\|$. -/
theorem norm_vecWeylTransformMeasure_le (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A) :
    ‖vecWeylTransformMeasure μG ν‖ ≤ ‖ν‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ν) _

/-- Compatibility of `vecWeylTransformMeasure` with `vecWeylTransformL1` on absolutely continuous
measures $\nu_f = f\,d(\mu_G \otimes \widehat{\mu}_G)$. -/
theorem vecWeylTransformMeasure_withDensityᵥ (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) :
    vecWeylTransformMeasure μG
        ⟨(phaseMeasure μG).withDensityᵥ f,
          VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩ =
      vecWeylTransformL1 μG f := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  change ∫ᵛ p, vecSchrodingerRep μG p φ
      ∂[leftMulLpGBilinReal μG; (phaseMeasure μG).withDensityᵥ f] =
    ∫ p, leftMulLpG μG (f p) (vecSchrodingerRep μG p φ) ∂phaseMeasure μG
  have hint : ((phaseMeasure μG).withDensityᵥ f).Integrable
      (fun p ↦ vecSchrodingerRep μG p φ) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound
      (continuous_vecSchrodingerRep μG φ).aestronglyMeasurable ‖φ‖
      (.of_forall fun p ↦ by rw [LinearIsometryEquiv.norm_map])
  rw [VectorMeasure.integral_withDensityᵥ (leftMulLpGBilinReal μG) (L1.integrable_coeFn f) hint]
  simp_rw [leftMulLpGBilinReal_apply]

/-- Multiplicativity of `vecWeylTransformMeasure` on $L^1(G \times \widehat{G}; A)$:
$W_A(\nu \times f) = W_A(\nu) \circ W_A(f)$. -/
theorem vecWeylTransformMeasure_comp_L1 (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) A)
    (f : Lp A 1 (phaseMeasure μG)) :
    vecWeylTransformL1 μG (twistedConvMeasureL1 μG ν f) =
      (vecWeylTransformMeasure μG ν).comp (vecWeylTransformL1 μG f) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  let L : Lp A 1 (phaseMeasure μG) →L[ℝ] Lp A 2 μG :=
    ((ContinuousLinearMap.apply ℂ (Lp A 2 μG) φ).comp (vecWeylTransformL1 μG)).restrictScalars ℝ
  have hL_apply : ∀ g : Lp A 1 (phaseMeasure μG), L g = vecWeylTransformL1 μG g φ := fun _ ↦ rfl
  change L (∫ᵛ p, twistedLeftTranslateLp μG 1 p f
      ∂[leftMulLp1BilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)]) =
    ∫ᵛ p, vecSchrodingerRep μG p (vecWeylTransformL1 μG f φ)
      ∂[leftMulLpGBilinReal μG; (ν : VectorMeasure (G × PontryaginDual G) A)]
  have hcomp : ((ContinuousLinearMap.compL ℝ A (Lp A 1 (phaseMeasure μG)) (Lp A 2 μG) L).comp
      (leftMulLp1BilinReal μG)) = (leftMulLpGBilinReal μG).comp L := by
    refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun a ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      leftMulLp1BilinReal_apply, leftMulLpGBilinReal_apply, hL_apply]
    rw [vecWeylTransformL1_leftMulLp, ContinuousLinearMap.comp_apply]
  rw [VectorMeasure.continuousLinearMap_apply_integral
      (integrable_twistedLeftTranslate_variation μG ν f),
    hcomp, ← VectorMeasure.integral_continuousLinearMap_comp
      (integrable_twistedLeftTranslate_variation μG ν f)]
  refine VectorMeasure.integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [hL_apply, vecWeylTransformL1_twistedLeftTranslate, ContinuousLinearMap.comp_apply,
    vecSchrodingerRepCLM_apply]

/-- Scalar measure Weyl transform
$W(\nu) \in \mathcal{B}(L^2(G))$ for a complex Borel measure $\nu \in M(G \times \widehat{G})$
(`CWM.tex:102-103`). -/
def scalarWeylTransformMeasure (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ) :
    Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG :=
  vecWeylTransformMeasure μG ν

/-- Definitional unfolding of `scalarWeylTransformMeasure`. -/
lemma scalarWeylTransformMeasure_def (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ) :
    scalarWeylTransformMeasure μG ν = vecWeylTransformMeasure μG ν := by rfl

/-- Norm bound $\|W(\nu)\|_{\mathrm{op}} \le \|\nu\|$ for complex Borel measures. -/
theorem norm_scalarWeylTransformMeasure_le (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ) :
    ‖scalarWeylTransformMeasure μG ν‖ ≤ ‖ν‖ :=
  norm_vecWeylTransformMeasure_le μG ν

private lemma vecWeylTransformL1_eq_weylTransformL1 (μG : Measure G) [μG.IsHaarMeasure] :
    vecWeylTransformL1 (A := ℂ) μG = weylTransformL1 μG := by
  refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun φ ↦ ?_
  rw [vecWeylTransformL1_apply, weylTransformL1_apply]
  refine integral_congr_ae (.of_forall fun p ↦ Lp.ext ?_)
  filter_upwards [coeFn_leftMulLpG μG (g p) (vecSchrodingerRep μG p φ),
    Lp.coeFn_smul (g p) (schrodingerRep μG p φ)] with y h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, schrodingerRep_def]

/-- Compatibility of `scalarWeylTransformMeasure` with `weylTransformL1` on $L^1$ densities. -/
theorem scalarWeylTransformMeasure_withDensityᵥ (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) :
    scalarWeylTransformMeasure μG
        ⟨(phaseMeasure μG).withDensityᵥ f,
          VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩ =
      weylTransformL1 μG f := by
  rw [scalarWeylTransformMeasure_def, vecWeylTransformMeasure_withDensityᵥ,
    vecWeylTransformL1_eq_weylTransformL1]

/-- Multiplicativity of `scalarWeylTransformMeasure` on $L^1(G \times \widehat{G})$. -/
theorem scalarWeylTransformMeasure_comp_L1 (μG : Measure G) [μG.IsHaarMeasure]
    (ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ)
    (f : Lp ℂ 1 (phaseMeasure μG)) :
    weylTransformL1 μG (twistedConvMeasureL1 μG ν f) =
      (scalarWeylTransformMeasure μG ν).comp (weylTransformL1 μG f) := by
  rw [← vecWeylTransformL1_eq_weylTransformL1, scalarWeylTransformMeasure_def]
  exact vecWeylTransformMeasure_comp_L1 μG ν f

/-- Injectivity of the scalar measure Weyl transform
$W : M(G \times \widehat{G}) \to \mathcal{B}(L^2(G))$. -/
theorem scalarWeylTransformMeasure_injective (μG : Measure G) [μG.IsHaarMeasure] :
    Function.Injective (scalarWeylTransformMeasure μG) := by
  intro ν₁ ν₂ hν
  suffices hzero : ∀ ν : VectorMeasure.boundedVariationSubmodule (G × PontryaginDual G) ℂ,
      scalarWeylTransformMeasure μG ν = 0 → ν = 0 by
    have hsub : scalarWeylTransformMeasure μG (ν₁ - ν₂) = 0 := by
      refine ContinuousLinearMap.ext fun φ ↦ ?_
      change ∫ᵛ p, vecSchrodingerRep μG p φ
          ∂[leftMulLpGBilinReal μG; (ν₁ : VectorMeasure _ ℂ) - (ν₂ : VectorMeasure _ ℂ)] = 0
      rw [VectorMeasure.integral_sub_vectorMeasure
        (integrable_vecSchrodingerRep_variation μG ν₁ φ)
        (integrable_vecSchrodingerRep_variation μG ν₂ φ)]
      exact sub_eq_zero.mpr (congr_arg (fun T : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG ↦ T φ) hν)
    exact sub_eq_zero.mp (hzero (ν₁ - ν₂) hsub)
  intro ν hν0
  apply Subtype.ext
  have : IsFiniteMeasure (ν : VectorMeasure (G × PontryaginDual G) ℂ).variation := inferInstance
  have : (ν : VectorMeasure (G × PontryaginDual G) ℂ).variation.Regular :=
    Measure.regular_of_locallyCompact_secondCountable _
  refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported
    (ν : VectorMeasure (G × PontryaginDual G) ℂ) fun ψ ↦ ?_
  obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 (1 : G × PontryaginDual G))
  have hU_anti : Antitone U := hU_basis.antitone
  have hK_exists : ∀ n : ℕ, ∃ K : Set (G × PontryaginDual G),
      IsCompact K ∧ (1 : G × PontryaginDual G) ∈ interior K ∧ K ⊆ U n := fun n ↦ by
    obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (hU_basis.mem n)
    obtain ⟨K, hKc, h1K, hKV⟩ := exists_compact_subset hV_open h1V
    exact ⟨K, hKc, h1K, hKV.trans hV_sub⟩
  choose K hKc h1K hKU using hK_exists
  have hμK_pos : ∀ n, 0 < phaseMeasure μG (K n) := fun n ↦
    (isOpen_interior.measure_pos (phaseMeasure μG) ⟨1, h1K n⟩).trans_le
      (measure_mono interior_subset)
  have hμK_lt : ∀ n, phaseMeasure μG (K n) < ∞ := fun n ↦ (hKc n).measure_lt_top
  let φn (n : ℕ) : Lp ℂ 1 (phaseMeasure μG) :=
    (((phaseMeasure μG (K n)).toReal⁻¹ : ℝ) : ℂ) •
      indicatorConstLp 1 (hKc n).isClosed.measurableSet (hμK_lt n).ne (1 : ℂ)
  have hφn_ae : ∀ n, (φn n : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      fun r ↦ (((phaseMeasure μG (K n)).toReal⁻¹ : ℝ) : ℂ) *
        (K n).indicator (fun _ ↦ (1 : ℂ)) r := fun n ↦ by
    filter_upwards [Lp.coeFn_smul (((phaseMeasure μG (K n)).toReal⁻¹ : ℝ) : ℂ)
        (indicatorConstLp 1 (hKc n).isClosed.measurableSet (hμK_lt n).ne (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure μG)
        (hs := (hKc n).isClosed.measurableSet) (hμs := (hμK_lt n).ne) (c := (1 : ℂ))] with r h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hφn_int : ∀ n, ∫ r, φn n r ∂phaseMeasure μG = 1 := fun n ↦ by
    have hr := ENNReal.toReal_pos (hμK_pos n).ne' (hμK_lt n).ne
    rw [integral_congr_ae (hφn_ae n), integral_const_mul,
      integral_indicator_const _ (hKc n).isClosed.measurableSet, Measure.real,
      Complex.real_smul, mul_one]
    exact_mod_cast inv_mul_cancel₀ hr.ne'
  have hφn_norm : ∀ n, ‖φn n‖ = 1 := fun n ↦ by
    have hr := ENNReal.toReal_pos (hμK_pos n).ne' (hμK_lt n).ne
    rw [norm_smul, norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hconv0 : ∀ n, twistedConvMeasureL1 μG ν (φn n) = 0 := fun n ↦ by
    apply weylTransformL1_injective μG
    rw [scalarWeylTransformMeasure_comp_L1, hν0, ContinuousLinearMap.zero_comp, map_zero]
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 1)).trans (hM 1)
  have hint_ψ : ∀ g : Lp ℂ 1 (phaseMeasure μG),
      Integrable (fun q ↦ (ψ q : ℂ) * g q) (phaseMeasure μG) := fun g ↦
    ((L1.integrable_coeFn g).norm.const_mul M).mono'
      ((Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g))
      (.of_forall fun q ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _))
  let Λ : Lp ℂ 1 (phaseMeasure μG) →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ q, (ψ q : ℂ) * g q ∂phaseMeasure μG
        map_add' := fun g₁ g₂ ↦ by
          rw [← integral_add (hint_ψ g₁) (hint_ψ g₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add g₁ g₂] with q hq
          rw [hq, Pi.add_apply, mul_add]
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c g] with q hq
          rw [hq, Pi.smul_apply, Complex.real_smul, Complex.real_smul]; ring }
      M
      fun g ↦ by
        calc ‖∫ q, (ψ q : ℂ) * g q ∂phaseMeasure μG‖
            ≤ ∫ q, ‖(ψ q : ℂ) * g q‖ ∂phaseMeasure μG := norm_integral_le_integral_norm _
          _ ≤ ∫ q, M * ‖g q‖ ∂phaseMeasure μG :=
              integral_mono (hint_ψ g).norm ((L1.integrable_coeFn g).norm.const_mul M) fun q ↦ by
                rw [norm_mul, Complex.norm_real]
                exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)
          _ = M * ‖g‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]
  have hcompΛ : ((ContinuousLinearMap.compL ℝ ℂ (Lp ℂ 1 (phaseMeasure μG)) ℂ Λ).comp
      (leftMulLp1BilinReal μG)) = (ContinuousLinearMap.mul ℝ ℂ).comp Λ := by
    refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun c ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      leftMulLp1BilinReal_apply]
    change ∫ q, (ψ q : ℂ) * (leftMulLp μG 1 c g) q ∂phaseMeasure μG =
      (∫ q, (ψ q : ℂ) * g q ∂phaseMeasure μG) * c
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_leftMulLp μG 1 c g] with q hq
    rw [hq]; ring
  let F (n : ℕ) (p : G × PontryaginDual G) : ℂ := Λ (twistedLeftTranslateLp μG 1 p (φn n))
  have hF_int0 : ∀ n, ∫ᵛ p, F n p ∂[ContinuousLinearMap.mul ℝ ℂ;
      (ν : VectorMeasure (G × PontryaginDual G) ℂ)] = 0 := fun n ↦ by
    have h0 : Λ (twistedConvMeasureL1 μG ν (φn n)) = 0 := by rw [hconv0 n, map_zero]
    rw [← h0, twistedConvMeasureL1,
      VectorMeasure.continuousLinearMap_apply_integral
        (integrable_twistedLeftTranslate_variation μG ν (φn n)),
      hcompΛ, ← VectorMeasure.integral_continuousLinearMap_comp
        (integrable_twistedLeftTranslate_variation μG ν (φn n))]
  have hF_eq : ∀ n p, F n p =
      ∫ r, ((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) * φn n r ∂phaseMeasure μG := fun n p ↦ by
    change ∫ q, (ψ q : ℂ) * (twistedLeftTranslateLp μG 1 p (φn n)) q ∂phaseMeasure μG = _
    have h1 : (fun q ↦ (ψ q : ℂ) * (twistedLeftTranslateLp μG 1 p (φn n)) q) =ᵐ[phaseMeasure μG]
        fun q ↦ (ψ q : ℂ) * (((q * p⁻¹).2 p.1 : ℂ) * φn n (q * p⁻¹)) := by
      filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p (φn n)] with q hq
      rw [hq, twistedLeftTranslate_apply, smul_eq_mul, Prod.snd_mul, Prod.snd_inv]
    rw [integral_congr_ae h1]
    have h2 := (measurePreserving_mul_left (phaseMeasure μG) p).integral_comp
      (Homeomorph.mulLeft p).toMeasurableEquiv.measurableEmbedding
      (fun q ↦ (ψ q : ℂ) * (((q * p⁻¹).2 p.1 : ℂ) * φn n (q * p⁻¹)))
    rw [← h2]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    rw [show p * r * p⁻¹ = r by rw [mul_comm p r, mul_assoc, mul_inv_cancel, mul_one], mul_assoc]
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦
    Λ.continuous.comp (continuous_twistedLeftTranslateLp μG ENNReal.one_ne_top (φn n))
  have hF_bound : ∀ n p, ‖F n p‖ ≤ M := fun n p ↦
    (Λ.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM0 _) (norm_nonneg _)).trans_eq
        (by rw [LinearIsometryEquiv.norm_map, hφn_norm n, mul_one])
  have hF_tendsto : ∀ p, Tendsto (fun n ↦ F n p) atTop (𝓝 (ψ p : ℂ)) := fun p ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hcont_r : Continuous (fun r : G × PontryaginDual G ↦ (ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) :=
      (Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_char_eval.comp (continuous_snd.prodMk continuous_const))
    have hnhds : {r : G × PontryaginDual G |
        ‖(ψ (p * r) : ℂ) * (r.2 p.1 : ℂ) - (ψ p : ℂ)‖ < ε / 2} ∈ 𝓝 (1 : G × PontryaginDual G) := by
      filter_upwards [Metric.tendsto_nhds.mp (hcont_r.continuousAt (x := 1)).tendsto (ε / 2)
        (half_pos hε)] with r hr
      simpa [dist_eq_norm] using hr
    obtain ⟨N, hN⟩ := hU_basis.mem_iff.mp hnhds
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, hF_eq n p]
    have hint1 : Integrable (fun r ↦ ((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) * φn n r)
        (phaseMeasure μG) :=
      ((L1.integrable_coeFn (φn n)).norm.const_mul M).mono'
        (hcont_r.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (φn n)))
        (.of_forall fun r ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    have hint2 : Integrable (fun r ↦ (ψ p : ℂ) * φn n r) (phaseMeasure μG) :=
      (L1.integrable_coeFn (φn n)).const_mul (ψ p : ℂ)
    have hint_sub : Integrable (fun r ↦ (((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) - (ψ p : ℂ)) * φn n r)
        (phaseMeasure μG) :=
      (hint1.sub hint2).congr (.of_forall fun r ↦ (sub_mul _ _ _).symm)
    have hsub : (∫ r, ((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) * φn n r ∂phaseMeasure μG) - (ψ p : ℂ) =
        ∫ r, (((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) - (ψ p : ℂ)) * φn n r ∂phaseMeasure μG := by
      have h1 : (ψ p : ℂ) = ∫ r, (ψ p : ℂ) * φn n r ∂phaseMeasure μG := by
        rw [integral_const_mul, hφn_int n, mul_one]
      conv_lhs => rw [h1]
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (.of_forall fun r ↦ (sub_mul _ _ _).symm)
    rw [hsub]
    calc ‖∫ r, (((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) - (ψ p : ℂ)) * φn n r ∂phaseMeasure μG‖
        ≤ ∫ r, ‖(((ψ (p * r) : ℂ) * (r.2 p.1 : ℂ)) - (ψ p : ℂ)) * φn n r‖ ∂phaseMeasure μG :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r, (ε / 2) * ‖φn n r‖ ∂phaseMeasure μG := by
          refine integral_mono_ae hint_sub.norm
            ((L1.integrable_coeFn (φn n)).norm.const_mul (ε / 2)) ?_
          filter_upwards [hφn_ae n] with r hr
          by_cases hrK : r ∈ K n
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (le_of_lt (hN (hU_anti hn (hKU n hrK)))) (norm_nonneg _)
          · rw [hr, Set.indicator_of_notMem hrK, mul_zero, mul_zero, norm_zero, mul_zero]
      _ = ε / 2 := by rw [integral_const_mul, ← L1.norm_eq_integral_norm, hφn_norm n, mul_one]
      _ < ε := half_lt_self hε
  have hlim : Tendsto (fun n ↦ ∫ᵛ p, F n p ∂[ContinuousLinearMap.mul ℝ ℂ;
        (ν : VectorMeasure (G × PontryaginDual G) ℂ)]) atTop
      (𝓝 (∫ᵛ p, (ψ p : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        (ν : VectorMeasure (G × PontryaginDual G) ℂ)])) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (.of_forall fun n ↦ (hF_cont n).aestronglyMeasurable)
      ⟨M, .of_forall fun n ↦ .of_forall (hF_bound n)⟩ (.of_forall hF_tendsto)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hF_int0 n).symm)

end VectorWeyl

end Papers.arxiv_2410_09462

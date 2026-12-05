module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Shapiro, Yan Li,
   "Distributionally robust stochastic optimal control", arXiv:2406.05648,
   https://arxiv.org/abs/2406.05648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import PaperLib.Probability.Decision.RiskMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.Probability.Quantile

/-!
# Distributionally Robust Risk Functionals, Average Value-at-Risk Duality, and Wasserstein Balls

This module formalizes the static risk-measure and ambiguity-set foundations for distributionally
robust stochastic optimal control under standard Lean axioms:

* Bounded measurable random variables `BoundedRV Ξ` with pointwise algebraic, order, and uniform
  integrability properties across all probability measures.
* The distributionally robust risk functional $\mathcal{R}(Z) := \sup_{P \in \mathcal{P}}
  \mathbb{E}_P[Z]$, its coherence over nonempty ambiguity sets, and almost-everywhere invariance
  when all $P \in \mathcal{P}$ are absolutely continuous with respect to a reference probability
  measure $\mathbb{P}$.
* Law invariance with respect to a reference probability measure $\mathbb{P}$, equivalence
  between matching cumulative distribution functions $H_Z(z) := \mathbb{P}(Z \le z)$ and matching
  pushforward laws, and factorization of law-invariant functionals through $H_Z$.
* Value-at-Risk $\mathrm{V@R}_\tau(Z)$, Average Value-at-Risk
  $\mathrm{AV@R}_\alpha(Z) := (1 - \alpha)^{-1} \int_\alpha^1 \mathrm{V@R}_\tau(Z)\,d\tau$ for
  $\alpha \in [0, 1)$, its bridge to Expected Shortfall, law invariance and coherence, properties
  of the Radon–Nikodym ambiguity set
  $\mathcal{P}_\alpha(\mathbb{P}) = \{P \ll \mathbb{P} : dP/d\mathbb{P} \le (1-\alpha)^{-1}\}$,
  and exact dual representation with worst-case attainment.
* Wasserstein ambiguity balls $\mathcal{P}_r^{\mathrm{W}}(\mathbb{P}_0) = \{P : W_p(P, \mathbb{P}_0)
  \le r\}$ together with nonemptiness, weak closedness on Polish Borel spaces, and convexity.

## Main declarations

* `Papers.arxiv_2406_05648.BoundedRV`, `Papers.arxiv_2406_05648.drRiskFunctional`,
  `Papers.arxiv_2406_05648.drRawFunctional`
* `Papers.arxiv_2406_05648.isCoherentRiskMeasure_drRiskFunctional`,
  `Papers.arxiv_2406_05648.drRiskFunctional_congr_ae`
* `Papers.arxiv_2406_05648.rvCdf`, `Papers.arxiv_2406_05648.DistEquiv`,
  `Papers.arxiv_2406_05648.distEquiv_iff_map_eq`,
  `Papers.arxiv_2406_05648.IsLawInvariantRisk`,
  `Papers.arxiv_2406_05648.exists_cdf_factorization_of_isLawInvariantRisk`
* `Papers.arxiv_2406_05648.varRisk`, `Papers.arxiv_2406_05648.avarRisk`,
  `Papers.arxiv_2406_05648.avarRisk_eq_intervalIntegral`,
  `Papers.arxiv_2406_05648.avarRisk_eq_rvExpectedShortfall`,
  `Papers.arxiv_2406_05648.avarAmbiguitySet`,
  `Papers.arxiv_2406_05648.isClosed_avarAmbiguitySet_of_fintype`,
  `Papers.arxiv_2406_05648.integral_le_avarRisk_of_mem_avarAmbiguitySet`,
  `Papers.arxiv_2406_05648.exists_mem_avarAmbiguitySet_integral_eq_avarRisk`,
  `Papers.arxiv_2406_05648.avarRisk_eq_drRiskFunctional_avarAmbiguitySet`
* `Papers.arxiv_2406_05648.wassersteinAmbiguitySet`,
  `Papers.arxiv_2406_05648.mem_wassersteinAmbiguitySet_self`,
  `Papers.arxiv_2406_05648.isClosed_wassersteinAmbiguitySet`,
  `Papers.arxiv_2406_05648.convex_wassersteinAmbiguitySet`

## Source correspondence

* `\label{rismes}` and surrounding discussion in `DR-SOC-Rev.tex`
  (construction of ambiguity sets, law invariance, Average Value-at-Risk dual representation, and
  Wasserstein ambiguity sets):
  `Papers.arxiv_2406_05648.BoundedRV`, `Papers.arxiv_2406_05648.drRiskFunctional`,
  `Papers.arxiv_2406_05648.drRawFunctional`,
  `Papers.arxiv_2406_05648.isCoherentRiskMeasure_drRiskFunctional`,
  `Papers.arxiv_2406_05648.drRiskFunctional_congr_ae`, `Papers.arxiv_2406_05648.rvCdf`,
  `Papers.arxiv_2406_05648.DistEquiv`, `Papers.arxiv_2406_05648.distEquiv_iff_map_eq`,
  `Papers.arxiv_2406_05648.IsLawInvariantRisk`,
  `Papers.arxiv_2406_05648.exists_cdf_factorization_of_isLawInvariantRisk`,
  `Papers.arxiv_2406_05648.varRisk`, `Papers.arxiv_2406_05648.avarRisk`,
  `Papers.arxiv_2406_05648.avarAmbiguitySet`,
  `Papers.arxiv_2406_05648.isClosed_avarAmbiguitySet_of_fintype`,
  `Papers.arxiv_2406_05648.avarRisk_eq_drRiskFunctional_avarAmbiguitySet`,
  `Papers.arxiv_2406_05648.wassersteinAmbiguitySet`,
  `Papers.arxiv_2406_05648.isClosed_wassersteinAmbiguitySet`,
  `Papers.arxiv_2406_05648.convex_wassersteinAmbiguitySet`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_05648

/-! ### Space of bounded random variables and distributionally robust risk functional -/

section BoundedRVAndDRRisk

/-- Space of bounded measurable real-valued random variables on a measurable space `Ξ`. -/
def BoundedRV (Ξ : Type*) [MeasurableSpace Ξ] : Type _ :=
  {Z : Ξ → ℝ // Measurable Z ∧ ∃ M : ℝ, ∀ ξ : Ξ, |Z ξ| ≤ M}

/-- Definitional equality for `BoundedRV`. -/
lemma boundedRV_def (Ξ : Type*) [MeasurableSpace Ξ] :
    BoundedRV Ξ = {Z : Ξ → ℝ // Measurable Z ∧ ∃ M : ℝ, ∀ ξ : Ξ, |Z ξ| ≤ M} := rfl

namespace BoundedRV

variable {Ξ : Type*} [MeasurableSpace Ξ]

instance instFunLike : FunLike (BoundedRV Ξ) Ξ ℝ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

@[ext]
theorem ext {Z₁ Z₂ : BoundedRV Ξ} (h : ∀ ξ : Ξ, Z₁ ξ = Z₂ ξ) : Z₁ = Z₂ := DFunLike.ext Z₁ Z₂ h

@[simp]
lemma coe_mk (f : Ξ → ℝ) (hf : Measurable f ∧ ∃ M : ℝ, ∀ ξ, |f ξ| ≤ M) :
    ((⟨f, hf⟩ : BoundedRV Ξ) : Ξ → ℝ) = f := rfl

/-- Every `Z : BoundedRV Ξ` is measurable. -/
@[fun_prop]
theorem measurable (Z : BoundedRV Ξ) : Measurable (Z : Ξ → ℝ) := Z.2.1

/-- Every `Z : BoundedRV Ξ` is uniformly bounded in absolute value. -/
theorem exists_abs_le (Z : BoundedRV Ξ) : ∃ M : ℝ, ∀ ξ : Ξ, |Z ξ| ≤ M := Z.2.2

/-- Every `Z : BoundedRV Ξ` admits a nonnegative uniform bound on `|Z ξ|`. -/
theorem exists_nonneg_abs_le (Z : BoundedRV Ξ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Ξ, |Z ξ| ≤ M := by
  rcases Z.exists_abs_le with ⟨M, hM⟩
  exact ⟨max M 0, le_max_right M 0, fun ξ ↦ (hM ξ).trans (le_max_left M 0)⟩

/-- Constant bounded random variable `ξ ↦ c`. -/
def const (c : ℝ) : BoundedRV Ξ := ⟨fun _ ↦ c, measurable_const, |c|, fun _ ↦ le_rfl⟩

/-- Definitional equality for `BoundedRV.const`. -/
lemma const_def (c : ℝ) :
    (const c : BoundedRV Ξ) = ⟨fun _ ↦ c, measurable_const, |c|, fun _ ↦ le_rfl⟩ := rfl

@[simp, grind =] lemma const_apply (c : ℝ) (ξ : Ξ) : (const c : BoundedRV Ξ) ξ = c := rfl
@[simp] lemma coe_const (c : ℝ) : ((const c : BoundedRV Ξ) : Ξ → ℝ) = fun _ ↦ c := rfl

/-- Unit constant bounded random variable `ξ ↦ 1`, serving as the cash-loss unit. -/
def one : BoundedRV Ξ := const 1

/-- Definitional equality for `BoundedRV.one`. -/
lemma one_def : (one : BoundedRV Ξ) = const 1 := rfl

@[simp, grind =] lemma one_apply (ξ : Ξ) : (one : BoundedRV Ξ) ξ = 1 := rfl
@[simp] lemma coe_one : ((one : BoundedRV Ξ) : Ξ → ℝ) = fun _ ↦ 1 := rfl

instance instZero : Zero (BoundedRV Ξ) := ⟨const 0⟩

@[simp, grind =] lemma zero_apply (ξ : Ξ) : (0 : BoundedRV Ξ) ξ = 0 := rfl
@[simp] lemma coe_zero : ((0 : BoundedRV Ξ) : Ξ → ℝ) = 0 := rfl

instance instAdd : Add (BoundedRV Ξ) where
  add Z₁ Z₂ := ⟨fun ξ ↦ Z₁ ξ + Z₂ ξ, Z₁.measurable.add Z₂.measurable, by
    rcases Z₁.exists_abs_le with ⟨M₁, h₁⟩; rcases Z₂.exists_abs_le with ⟨M₂, h₂⟩
    exact ⟨M₁ + M₂, fun ξ ↦ (abs_add_le _ _).trans (add_le_add (h₁ ξ) (h₂ ξ))⟩⟩

@[simp, grind =]
lemma add_apply (Z₁ Z₂ : BoundedRV Ξ) (ξ : Ξ) : (Z₁ + Z₂) ξ = Z₁ ξ + Z₂ ξ := rfl
@[simp]
lemma coe_add (Z₁ Z₂ : BoundedRV Ξ) : ((Z₁ + Z₂ : BoundedRV Ξ) : Ξ → ℝ) = Z₁ + Z₂ := rfl

instance instNeg : Neg (BoundedRV Ξ) where
  neg Z := ⟨fun ξ ↦ -Z ξ, Z.measurable.neg, by
    rcases Z.exists_abs_le with ⟨M, hM⟩
    exact ⟨M, fun ξ ↦ by simpa only [abs_neg] using hM ξ⟩⟩

@[simp, grind =] lemma neg_apply (Z : BoundedRV Ξ) (ξ : Ξ) : (-Z) ξ = -Z ξ := rfl
@[simp] lemma coe_neg (Z : BoundedRV Ξ) : ((-Z : BoundedRV Ξ) : Ξ → ℝ) = -Z := rfl

instance instSub : Sub (BoundedRV Ξ) where
  sub Z₁ Z₂ := ⟨fun ξ ↦ Z₁ ξ - Z₂ ξ, Z₁.measurable.sub Z₂.measurable, by
    rcases Z₁.exists_abs_le with ⟨M₁, h₁⟩; rcases Z₂.exists_abs_le with ⟨M₂, h₂⟩
    exact ⟨M₁ + M₂, fun ξ ↦ (abs_sub _ _).trans (add_le_add (h₁ ξ) (h₂ ξ))⟩⟩

@[simp, grind =]
lemma sub_apply (Z₁ Z₂ : BoundedRV Ξ) (ξ : Ξ) : (Z₁ - Z₂) ξ = Z₁ ξ - Z₂ ξ := rfl
@[simp]
lemma coe_sub (Z₁ Z₂ : BoundedRV Ξ) : ((Z₁ - Z₂ : BoundedRV Ξ) : Ξ → ℝ) = Z₁ - Z₂ := rfl

instance instSMulReal : SMul ℝ (BoundedRV Ξ) where
  smul c Z := ⟨fun ξ ↦ c * Z ξ, Z.measurable.const_mul c, by
    rcases Z.exists_nonneg_abs_le with ⟨M, _, hM⟩
    exact ⟨|c| * M, fun ξ ↦ (abs_mul c (Z ξ)).trans_le
      (mul_le_mul_of_nonneg_left (hM ξ) (abs_nonneg c))⟩⟩

@[simp, grind =]
lemma smul_apply (c : ℝ) (Z : BoundedRV Ξ) (ξ : Ξ) : (c • Z) ξ = c * Z ξ := rfl
@[simp]
lemma coe_smul (c : ℝ) (Z : BoundedRV Ξ) : ((c • Z : BoundedRV Ξ) : Ξ → ℝ) = c • (Z : Ξ → ℝ) := rfl

instance instAddCommGroup : AddCommGroup (BoundedRV Ξ) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

instance instModuleReal : Module ℝ (BoundedRV Ξ) where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

instance instPartialOrder : PartialOrder (BoundedRV Ξ) :=
  PartialOrder.lift (fun Z : BoundedRV Ξ ↦ (Z : Ξ → ℝ)) DFunLike.coe_injective

@[simp, grind =]
lemma le_iff {Z₁ Z₂ : BoundedRV Ξ} : Z₁ ≤ Z₂ ↔ ∀ ξ : Ξ, Z₁ ξ ≤ Z₂ ξ := Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedRV Ξ) where
  add_le_add_left _ _ h Z₃ := le_iff.mpr fun ξ ↦ add_le_add_left (le_iff.mp h ξ) (Z₃ ξ)

/-- Every bounded measurable random variable is integrable with respect to any finite measure. -/
theorem integrable (Z : BoundedRV Ξ) (μ : Measure Ξ) [IsFiniteMeasure μ] :
    Integrable (Z : Ξ → ℝ) μ := by
  rcases Z.exists_abs_le with ⟨M, hM⟩
  exact Integrable.of_bound Z.measurable.aestronglyMeasurable M
    (ae_of_all _ fun ξ ↦ by simpa only [Real.norm_eq_abs] using hM ξ)

/-- If `|Z ξ| ≤ M` everywhere, then `|∫ ξ, Z ξ ∂P| ≤ M` for every probability measure `P`. -/
theorem abs_integral_le_of_abs_le (Z : BoundedRV Ξ) (P : ProbabilityMeasure Ξ)
    {M : ℝ} (hM : ∀ ξ : Ξ, |Z ξ| ≤ M) : |∫ ξ, Z ξ ∂(P : Measure Ξ)| ≤ M :=
  abs_integral_le_integral_abs.trans
    ((integral_mono (Z.integrable (P : Measure Ξ)).abs (integrable_const M) hM).trans_eq
      (by simp [probReal_univ]))

end BoundedRV

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Distributionally robust functional on raw functions:
`sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet)`. -/
noncomputable def drRawFunctional (PSet : Set (ProbabilityMeasure Ξ)) (Z : Ξ → ℝ) : ℝ :=
  sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet)

/-- Definitional equality for `drRawFunctional`. -/
lemma drRawFunctional_def (PSet : Set (ProbabilityMeasure Ξ)) :
    drRawFunctional PSet =
      fun Z : Ξ → ℝ ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet) :=
  rfl

/-- Pointwise evaluation of `drRawFunctional`. -/
@[simp, grind =]
lemma drRawFunctional_apply (PSet : Set (ProbabilityMeasure Ξ)) (Z : Ξ → ℝ) :
    drRawFunctional PSet Z =
      sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet) := rfl

/-- Distributionally robust risk functional on bounded random variables:
`sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet)`. -/
noncomputable def drRiskFunctional (PSet : Set (ProbabilityMeasure Ξ)) (Z : BoundedRV Ξ) : ℝ :=
  sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet)

/-- Definitional equality for `drRiskFunctional`. -/
lemma drRiskFunctional_def (PSet : Set (ProbabilityMeasure Ξ)) :
    drRiskFunctional PSet = fun Z : BoundedRV Ξ ↦
      sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet) := rfl

/-- Pointwise evaluation of `drRiskFunctional`. -/
@[simp, grind =]
lemma drRiskFunctional_apply (PSet : Set (ProbabilityMeasure Ξ)) (Z : BoundedRV Ξ) :
    drRiskFunctional PSet Z =
      sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet) := rfl

/-- `drRiskFunctional` agrees with `drRawFunctional` on the underlying function. -/
theorem drRiskFunctional_eq_drRawFunctional (PSet : Set (ProbabilityMeasure Ξ))
    (Z : BoundedRV Ξ) : drRiskFunctional PSet Z = drRawFunctional PSet Z := rfl

/-- Expectations of a `BoundedRV Ξ` over any set of probability measures are bounded above. -/
theorem bddAbove_integral_image_of_boundedRV (PSet : Set (ProbabilityMeasure Ξ))
    (Z : BoundedRV Ξ) :
    BddAbove ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, Z ξ ∂(P : Measure Ξ)) '' PSet) := by
  rcases Z.exists_abs_le with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨P, -, rfl⟩; exact (le_abs_self _).trans (Z.abs_integral_le_of_abs_le P hM)⟩

/-- Every `P ∈ PSet` gives a lower bound on `drRiskFunctional PSet Z`. -/
theorem integral_le_drRiskFunctional {PSet : Set (ProbabilityMeasure Ξ)} {P : ProbabilityMeasure Ξ}
    (hP : P ∈ PSet) (Z : BoundedRV Ξ) :
    ∫ ξ, Z ξ ∂(P : Measure Ξ) ≤ drRiskFunctional PSet Z :=
  le_csSup (bddAbove_integral_image_of_boundedRV PSet Z) ⟨P, hP, rfl⟩

/-- Upper-bound characterization of `drRiskFunctional PSet Z` over a nonempty ambiguity set. -/
theorem drRiskFunctional_le_iff {PSet : Set (ProbabilityMeasure Ξ)} (hPSet : PSet.Nonempty)
    (Z : BoundedRV Ξ) (c : ℝ) :
    drRiskFunctional PSet Z ≤ c ↔ ∀ P ∈ PSet, ∫ ξ, Z ξ ∂(P : Measure Ξ) ≤ c := by
  rw [drRiskFunctional_apply, csSup_le_iff (bddAbove_integral_image_of_boundedRV PSet Z)
    (hPSet.image _)]
  simp

/-- **Coherence of the distributionally robust risk functional** over any nonempty set of
probability measures. -/
theorem isCoherentRiskMeasure_drRiskFunctional {PSet : Set (ProbabilityMeasure Ξ)}
    (hPSet : PSet.Nonempty) :
    ProbabilityTheory.IsCoherentRiskMeasure (BoundedRV.one : BoundedRV Ξ)
      (drRiskFunctional PSet) := by
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun Z₁ Z₂ hle ↦ ?_, fun Z c ↦ ?_⟩, fun c hc Z ↦ ?_, fun Z₁ Z₂ ↦ ?_⟩
  · exact (drRiskFunctional_le_iff hPSet _ _).mpr fun P hP ↦
      (integral_mono (Z₁.integrable _) (Z₂.integrable _) hle).trans
        (integral_le_drRiskFunctional hP Z₂)
  · have hfun : (fun ξ ↦ ((Z + c • BoundedRV.one : BoundedRV Ξ) : Ξ → ℝ) ξ) =
        fun ξ ↦ Z ξ + c := by ext ξ; simp
    refine le_antisymm ((drRiskFunctional_le_iff hPSet _ _).mpr fun P hP ↦ ?_) ?_
    · rw [hfun, integral_add (Z.integrable _) (integrable_const c), integral_const]
      simpa only [probReal_univ, one_smul] using
        add_le_add_left (integral_le_drRiskFunctional hP Z) c
    · have hsub : ∀ P ∈ PSet, ∫ ξ, Z ξ ∂(P : Measure Ξ) ≤
          drRiskFunctional PSet (Z + c • BoundedRV.one) - c := fun P hP ↦ by
        have hle := integral_le_drRiskFunctional hP (Z + c • BoundedRV.one)
        rw [hfun, integral_add (Z.integrable _) (integrable_const c), integral_const] at hle
        simp only [probReal_univ, one_smul] at hle; linarith
      linarith [(drRiskFunctional_le_iff hPSet Z _).mpr hsub]
  · rcases hc.eq_or_lt with rfl | hc_pos
    · obtain ⟨P₀, hP₀⟩ := hPSet
      rw [zero_smul, zero_mul, drRiskFunctional_apply]
      have himg : ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, (0 : BoundedRV Ξ) ξ ∂(P : Measure Ξ)) ''
          PSet) = {0} := by
        ext y; simp only [BoundedRV.zero_apply, integral_zero, mem_image, mem_singleton_iff]
        exact ⟨by rintro ⟨_, -, rfl⟩; rfl, fun hy ↦ ⟨P₀, hP₀, hy.symm⟩⟩
      rw [himg, csSup_singleton]
    · refine le_antisymm ((drRiskFunctional_le_iff hPSet _ _).mpr fun P hP ↦ ?_) ?_
      · simp only [BoundedRV.smul_apply, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_le_drRiskFunctional hP Z) hc_pos.le
      · have hdiv : drRiskFunctional PSet Z ≤ c⁻¹ * drRiskFunctional PSet (c • Z) :=
          (drRiskFunctional_le_iff hPSet _ _).mpr fun P hP ↦ by
            have hle := integral_le_drRiskFunctional hP (c • Z)
            simp only [BoundedRV.smul_apply, integral_const_mul] at hle
            exact (le_inv_mul_iff₀ hc_pos).mpr hle
        exact (mul_le_mul_of_nonneg_left hdiv hc_pos.le).trans_eq
          (mul_inv_cancel_left₀ hc_pos.ne' _)
  · refine (drRiskFunctional_le_iff hPSet _ _).mpr fun P hP ↦ ?_
    simp only [BoundedRV.add_apply]
    rw [integral_add (Z₁.integrable _) (Z₂.integrable _)]
    exact add_le_add (integral_le_drRiskFunctional hP Z₁) (integral_le_drRiskFunctional hP Z₂)

/-- Almost-everywhere invariance of `drRiskFunctional` when every `P ∈ PSet` is absolutely
continuous with respect to a reference probability measure `P₀`. -/
theorem drRiskFunctional_congr_ae {PSet : Set (ProbabilityMeasure Ξ)} {P₀ : ProbabilityMeasure Ξ}
    (hAC : ∀ P ∈ PSet, (P : Measure Ξ) ≪ (P₀ : Measure Ξ)) {Z₁ Z₂ : BoundedRV Ξ}
    (hZ : (Z₁ : Ξ → ℝ) =ᵐ[(P₀ : Measure Ξ)] (Z₂ : Ξ → ℝ)) :
    drRiskFunctional PSet Z₁ = drRiskFunctional PSet Z₂ := by
  simp only [drRiskFunctional_apply]; congr 1; ext y; simp only [mem_image]
  exact exists_congr fun P ↦ and_congr_right fun hP ↦ by
    rw [integral_congr_ae ((hAC P hP).ae_eq hZ)]

end BoundedRVAndDRRisk

/-! ### Law invariance and cumulative distribution function characterization -/

section LawInvariance

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Cumulative distribution function $H_Z(z) := \mathbb{P}(Z \le z)$ of `Z : Ξ → ℝ` under a
reference probability measure `P₀`. -/
noncomputable def rvCdf (P₀ : ProbabilityMeasure Ξ) (Z : Ξ → ℝ) (z : ℝ) : ℝ :=
  (P₀ : Measure Ξ).real {ξ | Z ξ ≤ z}

/-- Definitional equality for `rvCdf`. -/
lemma rvCdf_def (P₀ : ProbabilityMeasure Ξ) (Z : Ξ → ℝ) :
    rvCdf P₀ Z = fun z : ℝ ↦ (P₀ : Measure Ξ).real {ξ | Z ξ ≤ z} := rfl

/-- Pointwise evaluation of `rvCdf`. -/
@[simp, grind =]
lemma rvCdf_apply (P₀ : ProbabilityMeasure Ξ) (Z : Ξ → ℝ) (z : ℝ) :
    rvCdf P₀ Z z = (P₀ : Measure Ξ).real {ξ | Z ξ ≤ z} := rfl

/-- For measurable `Z`, `rvCdf P₀ Z z` agrees with
`ProbabilityTheory.cdf ((P₀ : Measure Ξ).map Z) z`. -/
theorem rvCdf_eq_cdf_map (P₀ : ProbabilityMeasure Ξ) {Z : Ξ → ℝ} (hZ : Measurable Z) (z : ℝ) :
    rvCdf P₀ Z z = ProbabilityTheory.cdf ((P₀ : Measure Ξ).map Z) z := by
  rw [Measure.cdf_map (P₀ : Measure Ξ) Z hZ.aemeasurable z]; rfl

/-- `rvCdf` is nondecreasing in `z`. -/
theorem monotone_rvCdf (P₀ : ProbabilityMeasure Ξ) (Z : Ξ → ℝ) : Monotone (rvCdf P₀ Z) :=
  fun _ _ h₁₂ ↦ measureReal_mono fun _ hξ ↦ hξ.trans h₁₂

/-- Distributional equivalence of bounded random variables with respect to `P₀`:
matching cumulative distribution functions at all `z : ℝ`. -/
def DistEquiv (P₀ : ProbabilityMeasure Ξ) (Z Z' : BoundedRV Ξ) : Prop :=
  ∀ z : ℝ, rvCdf P₀ Z z = rvCdf P₀ Z' z

/-- Definitional equality for `DistEquiv`. -/
lemma distEquiv_def (P₀ : ProbabilityMeasure Ξ) (Z Z' : BoundedRV Ξ) :
    DistEquiv P₀ Z Z' = (∀ z : ℝ, rvCdf P₀ Z z = rvCdf P₀ Z' z) := rfl

/-- Equivalence characterization of `DistEquiv`. -/
@[simp, grind =]
lemma distEquiv_iff {P₀ : ProbabilityMeasure Ξ} {Z Z' : BoundedRV Ξ} :
    DistEquiv P₀ Z Z' ↔ ∀ z : ℝ, rvCdf P₀ Z z = rvCdf P₀ Z' z := Iff.rfl

/-- `DistEquiv P₀` is reflexive. -/
theorem DistEquiv.refl (P₀ : ProbabilityMeasure Ξ) (Z : BoundedRV Ξ) : DistEquiv P₀ Z Z :=
  fun _ ↦ rfl

/-- `DistEquiv P₀` is symmetric. -/
theorem DistEquiv.symm {P₀ : ProbabilityMeasure Ξ} {Z Z' : BoundedRV Ξ} (h : DistEquiv P₀ Z Z') :
    DistEquiv P₀ Z' Z := fun z ↦ (h z).symm

/-- `DistEquiv P₀` is transitive. -/
theorem DistEquiv.trans {P₀ : ProbabilityMeasure Ξ} {Z₁ Z₂ Z₃ : BoundedRV Ξ}
    (h₁₂ : DistEquiv P₀ Z₁ Z₂) (h₂₃ : DistEquiv P₀ Z₂ Z₃) : DistEquiv P₀ Z₁ Z₃ :=
  fun z ↦ (h₁₂ z).trans (h₂₃ z)

/-- Two bounded random variables are distributionally equivalent under `P₀` if and only if they
induce the same pushforward law on `ℝ`. -/
theorem distEquiv_iff_map_eq (P₀ : ProbabilityMeasure Ξ) (Z Z' : BoundedRV Ξ) :
    DistEquiv P₀ Z Z' ↔ (P₀ : Measure Ξ).map Z = (P₀ : Measure Ξ).map Z' := by
  have _ : IsProbabilityMeasure ((P₀ : Measure Ξ).map Z) :=
    (Measure.isProbabilityMeasure_map_iff Z.measurable.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((P₀ : Measure Ξ).map Z') :=
    (Measure.isProbabilityMeasure_map_iff Z'.measurable.aemeasurable).mpr inferInstance
  rw [← Measure.cdf_eq_iff, StieltjesFunction.ext_iff]
  exact forall_congr' fun z ↦ by
    rw [← rvCdf_eq_cdf_map P₀ Z.measurable z, ← rvCdf_eq_cdf_map P₀ Z'.measurable z]

/-- Law invariance of a functional `R : BoundedRV Ξ → ℝ` with respect to `P₀`:
distributionally equivalent bounded random variables have equal risk. -/
def IsLawInvariantRisk (P₀ : ProbabilityMeasure Ξ) (R : BoundedRV Ξ → ℝ) : Prop :=
  ∀ Z Z' : BoundedRV Ξ, DistEquiv P₀ Z Z' → R Z = R Z'

/-- Definitional equality for `IsLawInvariantRisk`. -/
lemma isLawInvariantRisk_def (P₀ : ProbabilityMeasure Ξ) (R : BoundedRV Ξ → ℝ) :
    IsLawInvariantRisk P₀ R = (∀ Z Z' : BoundedRV Ξ, DistEquiv P₀ Z Z' → R Z = R Z') := rfl

/-- Equivalence characterization of `IsLawInvariantRisk`. -/
@[simp, grind =]
lemma isLawInvariantRisk_iff {P₀ : ProbabilityMeasure Ξ} {R : BoundedRV Ξ → ℝ} :
    IsLawInvariantRisk P₀ R ↔ ∀ Z Z' : BoundedRV Ξ, DistEquiv P₀ Z Z' → R Z = R Z' := Iff.rfl

/-- A risk functional `R : BoundedRV Ξ → ℝ` is law invariant with respect to `P₀` if and only if
`R` factors as a function of the cumulative distribution function `rvCdf P₀`. -/
theorem exists_cdf_factorization_of_isLawInvariantRisk (P₀ : ProbabilityMeasure Ξ)
    (R : BoundedRV Ξ → ℝ) :
    IsLawInvariantRisk P₀ R ↔ ∃ Φ : (ℝ → ℝ) → ℝ, ∀ Z : BoundedRV Ξ, R Z = Φ (rvCdf P₀ Z) := by
  constructor
  · intro hLaw; classical
    refine ⟨fun H ↦ if h : ∃ W : BoundedRV Ξ, rvCdf P₀ W = H then R h.choose else 0, fun Z ↦ ?_⟩
    dsimp only
    have hex : ∃ W : BoundedRV Ξ, rvCdf P₀ W = rvCdf P₀ Z := ⟨Z, rfl⟩
    rw [dite_eq_left hex]
    exact hLaw Z hex.choose fun z ↦ (congrFun hex.choose_spec z).symm
  · rintro ⟨Φ, hΦ⟩ Z Z' hZZ'; rw [hΦ Z, hΦ Z', funext hZZ']

end LawInvariance

/-! ### Value-at-Risk, Average Value-at-Risk, and Radon–Nikodym dual representation -/

section AVaRDuality

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Value-at-Risk** $\mathrm{V@R}_\tau(Z) := \inf\{z \in \mathbb{R} : \mathbb{P}(Z \le z) \ge
\tau\}$ with respect to a reference probability measure `P₀`. -/
noncomputable def varRisk (P₀ : ProbabilityMeasure Ξ) (τ : ℝ) (Z : Ξ → ℝ) : ℝ :=
  sInf {z : ℝ | τ ≤ rvCdf P₀ Z z}

/-- Definitional equality for `varRisk`. -/
lemma varRisk_def (P₀ : ProbabilityMeasure Ξ) (τ : ℝ) :
    varRisk P₀ τ = fun Z : Ξ → ℝ ↦ sInf {z : ℝ | τ ≤ rvCdf P₀ Z z} := rfl

/-- Pointwise evaluation of `varRisk`. -/
@[simp, grind =]
lemma varRisk_apply (P₀ : ProbabilityMeasure Ξ) (τ : ℝ) (Z : Ξ → ℝ) :
    varRisk P₀ τ Z = sInf {z : ℝ | τ ≤ rvCdf P₀ Z z} := rfl

/-- For measurable `Z`, `varRisk P₀ τ Z` equals
`ProbabilityTheory.rvValueAtRisk (P₀ : Measure Ξ) τ Z` at every level `τ : ℝ`. -/
theorem varRisk_eq_rvValueAtRisk_of_measurable (P₀ : ProbabilityMeasure Ξ) (τ : ℝ)
    {Z : Ξ → ℝ} (hZ : Measurable Z) :
    varRisk P₀ τ Z = ProbabilityTheory.rvValueAtRisk (P₀ : Measure Ξ) τ Z := by
  rw [varRisk_apply, ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    Measure.quantile_def]
  congr 1; ext z; simp only [Set.mem_ofPred_eq, rvCdf_eq_cdf_map P₀ hZ z]

/-- **Average Value-at-Risk**
$\mathrm{AV@R}_\alpha(Z) := (1 - \alpha)^{-1} \int_{\alpha}^1 \mathrm{V@R}_\tau(Z)\,d\tau$ on
bounded random variables. -/
noncomputable def avarRisk (P₀ : ProbabilityMeasure Ξ) (α : ℝ) (Z : BoundedRV Ξ) : ℝ :=
  (1 - α)⁻¹ * ∫ τ in Set.Ioo α 1, varRisk P₀ τ Z

/-- Definitional equality for `avarRisk`. -/
lemma avarRisk_def (P₀ : ProbabilityMeasure Ξ) (α : ℝ) :
    avarRisk P₀ α = fun Z : BoundedRV Ξ ↦ (1 - α)⁻¹ * ∫ τ in Set.Ioo α 1, varRisk P₀ τ Z := rfl

/-- Pointwise evaluation of `avarRisk`. -/
@[simp, grind =]
lemma avarRisk_apply (P₀ : ProbabilityMeasure Ξ) (α : ℝ) (Z : BoundedRV Ξ) :
    avarRisk P₀ α Z = (1 - α)⁻¹ * ∫ τ in Set.Ioo α 1, varRisk P₀ τ Z := rfl

/-- Interval-integral form of Average Value-at-Risk:
for `α ∈ Set.Ico 0 1`, `avarRisk P₀ α Z = (1 - α)⁻¹ * ∫ τ in α..1, varRisk P₀ τ Z`. -/
theorem avarRisk_eq_intervalIntegral (P₀ : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (Z : BoundedRV Ξ) :
    avarRisk P₀ α Z = (1 - α)⁻¹ * ∫ τ in α..1, varRisk P₀ τ Z := by
  rw [avarRisk_apply, intervalIntegral.integral_of_le hα.2.le, integral_Ioc_eq_integral_Ioo]

/-- Exact identification of `avarRisk` with `ProbabilityTheory.rvExpectedShortfall`. -/
theorem avarRisk_eq_rvExpectedShortfall (P₀ : ProbabilityMeasure Ξ) (α : ℝ) (Z : BoundedRV Ξ) :
    avarRisk P₀ α Z = ProbabilityTheory.rvExpectedShortfall (P₀ : Measure Ξ) α Z := by
  rw [avarRisk_apply, ProbabilityTheory.rvExpectedShortfall_apply,
    ProbabilityTheory.expectedShortfall_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [varRisk_eq_rvValueAtRisk_of_measurable P₀ τ Z.measurable,
    ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply]

/-- At `α = 0`, Average Value-at-Risk reduces to the expectation under `P₀`. -/
theorem avarRisk_zero (P₀ : ProbabilityMeasure Ξ) (Z : BoundedRV Ξ) :
    avarRisk P₀ 0 Z = ∫ ξ, Z ξ ∂(P₀ : Measure Ξ) := by
  have _ : IsProbabilityMeasure ((P₀ : Measure Ξ).map Z) :=
    (Measure.isProbabilityMeasure_map_iff Z.measurable.aemeasurable).mpr inferInstance
  rw [avarRisk_eq_rvExpectedShortfall P₀ 0 Z,
    ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.expectedShortfall_zero]
  exact integral_map Z.measurable.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id

/-- Average Value-at-Risk is law invariant with respect to `P₀`. -/
theorem isLawInvariantRisk_avarRisk (P₀ : ProbabilityMeasure Ξ) (α : ℝ) :
    IsLawInvariantRisk P₀ (avarRisk P₀ α) := fun Z Z' hZZ' ↦ by
  rw [avarRisk_eq_rvExpectedShortfall P₀ α Z, avarRisk_eq_rvExpectedShortfall P₀ α Z',
    ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.rvExpectedShortfall_apply,
    (distEquiv_iff_map_eq P₀ Z Z').mp hZZ']

/-- **Coherence of Average Value-at-Risk** on `BoundedRV Ξ` for every `α ∈ Set.Ico 0 1`. -/
theorem isCoherentRiskMeasure_avarRisk (P₀ : ProbabilityMeasure Ξ) {α : ℝ}
    (hα : α ∈ Set.Ico 0 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (BoundedRV.one : BoundedRV Ξ) (avarRisk P₀ α) := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · have heq : avarRisk P₀ 0 = drRiskFunctional {P₀} := by
      ext Z; rw [avarRisk_zero, drRiskFunctional_apply, image_singleton, csSup_singleton]
    exact heq ▸ isCoherentRiskMeasure_drRiskFunctional (singleton_nonempty P₀)
  · have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα_pos, hα.2⟩
    rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
    refine ⟨⟨fun Z₁ Z₂ hle ↦ ?_, fun Z c ↦ ?_⟩, fun c hc Z ↦ ?_, fun Z₁ Z₂ ↦ ?_⟩
    · rw [avarRisk_eq_rvExpectedShortfall P₀ α, avarRisk_eq_rvExpectedShortfall P₀ α]
      exact ProbabilityTheory.rvExpectedShortfall_mono_ae hα_Ioo
        (Z₁.integrable _) (Z₂.integrable _) (ae_of_all _ hle)
    · rw [avarRisk_eq_rvExpectedShortfall P₀ α, avarRisk_eq_rvExpectedShortfall P₀ α]
      have hfun : ((Z + c • BoundedRV.one : BoundedRV Ξ) : Ξ → ℝ) = fun ξ ↦ Z ξ + c := by
        ext ξ; simp
      rw [hfun]
      exact ProbabilityTheory.rvExpectedShortfall_add_const hα_Ioo (Z.integrable _) c
    · rw [avarRisk_eq_rvExpectedShortfall P₀ α, avarRisk_eq_rvExpectedShortfall P₀ α,
        BoundedRV.coe_smul]
      exact ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg hα_Ioo (Z.integrable _) hc
    · rw [avarRisk_eq_rvExpectedShortfall P₀ α, avarRisk_eq_rvExpectedShortfall P₀ α,
        avarRisk_eq_rvExpectedShortfall P₀ α, BoundedRV.coe_add]
      exact ProbabilityTheory.rvExpectedShortfall_add_le hα_Ioo
        (Z₁.integrable _) (Z₂.integrable _)

/-- Radon–Nikodym ambiguity set for $\mathrm{AV@R}_\alpha$:
$\mathcal{P}_\alpha(P_0) = \{P \ll P_0 : dP/dP_0 \le (1 - \alpha)^{-1}\}$. -/
def avarAmbiguitySet (P₀ : ProbabilityMeasure Ξ) (α : ℝ) : Set (ProbabilityMeasure Ξ) :=
  {P : ProbabilityMeasure Ξ | (P : Measure Ξ) ≪ (P₀ : Measure Ξ) ∧
    ∀ᵐ ξ ∂(P₀ : Measure Ξ),
      (P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ ≤ ENNReal.ofReal (1 - α)⁻¹}

/-- Definitional equality for `avarAmbiguitySet`. -/
lemma avarAmbiguitySet_def (P₀ : ProbabilityMeasure Ξ) (α : ℝ) :
    avarAmbiguitySet P₀ α =
      {P : ProbabilityMeasure Ξ | (P : Measure Ξ) ≪ (P₀ : Measure Ξ) ∧
        ∀ᵐ ξ ∂(P₀ : Measure Ξ),
          (P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ ≤ ENNReal.ofReal (1 - α)⁻¹} := rfl

/-- Membership characterization for `avarAmbiguitySet`. -/
@[simp, grind =]
lemma mem_avarAmbiguitySet_iff {P₀ P : ProbabilityMeasure Ξ} {α : ℝ} :
    P ∈ avarAmbiguitySet P₀ α ↔
      (P : Measure Ξ) ≪ (P₀ : Measure Ξ) ∧
        ∀ᵐ ξ ∂(P₀ : Measure Ξ),
          (P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ ≤ ENNReal.ofReal (1 - α)⁻¹ := Iff.rfl

/-- For `α ∈ Set.Ico 0 1`, the reference measure `P₀` belongs to `avarAmbiguitySet P₀ α`. -/
theorem mem_avarAmbiguitySet_self (P₀ : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    P₀ ∈ avarAmbiguitySet P₀ α := by
  refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
  have h1le : (1 : ℝ) ≤ (1 - α)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one (sub_pos.mpr hα.2)]; linarith [hα.1]
  filter_upwards [(P₀ : Measure Ξ).rnDeriv_self] with ξ hξ
  rw [hξ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1le

/-- `avarAmbiguitySet P₀ α` is nonempty whenever `α ∈ Set.Ico 0 1`. -/
theorem nonempty_avarAmbiguitySet (P₀ : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    (avarAmbiguitySet P₀ α).Nonempty := ⟨P₀, mem_avarAmbiguitySet_self P₀ hα⟩

/-- Convexity of the measure image of `avarAmbiguitySet P₀ α` over `ℝ≥0`. -/
theorem convex_avarAmbiguitySet (P₀ : ProbabilityMeasure Ξ) (α : ℝ) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Ξ → Measure Ξ) '' avarAmbiguitySet P₀ α) := by
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b _ _ hab
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  let Q : ProbabilityMeasure Ξ := ProbabilityMeasure.convexComb hab_enn P₁ P₂
  have hQ_coe : (Q : Measure Ξ) = a • (P₁ : Measure Ξ) + b • (P₂ : Measure Ξ) := by
    rw [ProbabilityMeasure.toMeasure_convexComb, ENNReal.smul_def, ENNReal.smul_def]
  refine ⟨Q, ⟨hQ_coe ▸ Measure.AbsolutelyContinuous.add_left
    (hP₁.1.smul_left a) (hP₂.1.smul_left b), ?_⟩, hQ_coe⟩
  have h_add := Measure.rnDeriv_add' (a • (P₁ : Measure Ξ)) (b • (P₂ : Measure Ξ)) (P₀ : Measure Ξ)
  have h_smul₁ := Measure.rnDeriv_smul_left' (P₁ : Measure Ξ) (P₀ : Measure Ξ) a
  have h_smul₂ := Measure.rnDeriv_smul_left' (P₂ : Measure Ξ) (P₀ : Measure Ξ) b
  filter_upwards [h_add, h_smul₁, h_smul₂, hP₁.2, hP₂.2] with ξ hadd hs₁ hs₂ h₁ h₂
  rw [hQ_coe, hadd, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)).trans_eq
    (by rw [← add_mul, hab_enn, one_mul])

/-- Characterization of `avarAmbiguitySet P₀ α` by setwise mass bounds:
`P ∈ avarAmbiguitySet P₀ α` iff `(P : Measure Ξ) s ≤ ENNReal.ofReal (1 - α)⁻¹ * (P₀ : Measure Ξ) s`
for every measurable set `s`. -/
theorem mem_avarAmbiguitySet_iff_forall_measure_le (P₀ P : ProbabilityMeasure Ξ) {α : ℝ} :
    P ∈ avarAmbiguitySet P₀ α ↔
      ∀ s : Set Ξ, MeasurableSet s →
        (P : Measure Ξ) s ≤ ENNReal.ofReal (1 - α)⁻¹ * (P₀ : Measure Ξ) s := by
  constructor
  · rintro ⟨hAC, hrn⟩ s hs
    rw [← Measure.setLIntegral_rnDeriv' hAC hs]
    exact (setLIntegral_mono_ae aemeasurable_const (hrn.mono fun _ hξ _ ↦ hξ)).trans_eq (by simp)
  · intro hle
    have hAC : (P : Measure Ξ) ≪ (P₀ : Measure Ξ) :=
      Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
        have h := hle s hs; rwa [hs0, mul_zero, nonpos_iff_eq_zero] at h
    refine ⟨hAC, ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _) fun s hs _ ↦ ?_⟩
    rw [Measure.setLIntegral_rnDeriv' hAC hs]; simpa using hle s hs

/-- On a finite discrete Borel space, `avarAmbiguitySet P₀ α` is weakly closed in
`ProbabilityMeasure Ξ` for `α ∈ Set.Ico 0 1`. -/
theorem isClosed_avarAmbiguitySet_of_fintype [TopologicalSpace Ξ] [DiscreteTopology Ξ]
    [Finite Ξ] [BorelSpace Ξ] (P₀ : ProbabilityMeasure Ξ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    IsClosed (avarAmbiguitySet P₀ α) := by
  let _ : Fintype Ξ := Fintype.ofFinite Ξ
  have hchar : avarAmbiguitySet P₀ α =
      ⋂ ξ₀ : Ξ, {P : ProbabilityMeasure Ξ |
        ∫ ξ, (Set.indicator {ξ₀} (1 : Ξ → ℝ)) ξ ∂(P : Measure Ξ) ≤
          (1 - α)⁻¹ * (P₀ : Measure Ξ).real {ξ₀}} := by
    ext P
    rw [mem_avarAmbiguitySet_iff_forall_measure_le P₀ P, mem_iInter]
    have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
    constructor
    · intro hle ξ₀
      simp only [Set.mem_ofPred_eq, integral_indicator_one (MeasurableSet.singleton ξ₀)]
      have hfin : ENNReal.ofReal (1 - α)⁻¹ * (P₀ : Measure Ξ) {ξ₀} ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).mpr
        (hle {ξ₀} (MeasurableSet.singleton ξ₀))
      simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α] using hreal
    · intro hpt s _
      classical
      have hs_eq : s = ⋃ x ∈ (Finset.univ.filter (· ∈ s)), ({x} : Set Ξ) := by ext x; simp
      rw [hs_eq, measure_biUnion_finset
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ MeasurableSet.singleton x),
        measure_biUnion_finset
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ MeasurableSet.singleton x),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx := hpt x
      simp only [Set.mem_ofPred_eq, integral_indicator_one (MeasurableSet.singleton x),
        Measure.real] at hx
      have hx' := ENNReal.ofReal_le_ofReal hx
      rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul h1α,
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at hx'
  rw [hchar]
  refine isClosed_iInter fun ξ₀ ↦ ?_
  let f : C(Ξ, ℝ) := ⟨Set.indicator {ξ₀} (1 : Ξ → ℝ), continuous_of_discreteTopology⟩
  exact isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap f) continuous_const

/-- Pointwise Radon–Nikodym integral identity for functions when `P ≪ P₀`. -/
private lemma integral_eq_integral_mul_toReal_rnDeriv {P₀ P : ProbabilityMeasure Ξ}
    (hAC : (P : Measure Ξ) ≪ (P₀ : Measure Ξ)) (f : Ξ → ℝ) :
    ∫ ξ, f ξ ∂(P : Measure Ξ) =
      ∫ ξ, ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ).toReal * f ξ ∂(P₀ : Measure Ξ) := by
  have heq : (P : Measure Ξ) = (P₀ : Measure Ξ).withDensity
      ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ)) :=
    (Measure.withDensity_rnDeriv_eq (P : Measure Ξ) (P₀ : Measure Ξ) hAC).symm
  calc
    ∫ ξ, f ξ ∂(P : Measure Ξ)
      = ∫ ξ, f ξ ∂((P₀ : Measure Ξ).withDensity ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ))) :=
        congrArg (fun μ : Measure Ξ ↦ ∫ ξ, f ξ ∂μ) heq
    _ = ∫ ξ, ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ).toReal • f ξ ∂(P₀ : Measure Ξ) :=
        integral_withDensity_eq_integral_toReal_smul
          (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) f
    _ = ∫ ξ, ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ).toReal * f ξ ∂(P₀ : Measure Ξ) := by
        simp only [smul_eq_mul]

/-- **Dual upper bound**: for every `P ∈ avarAmbiguitySet P₀ α` (`α ∈ Set.Ico 0 1`) and
`Z : BoundedRV Ξ`, the expectation `∫ ξ, Z ξ ∂P` is at most `avarRisk P₀ α Z`. -/
theorem integral_le_avarRisk_of_mem_avarAmbiguitySet (P₀ : ProbabilityMeasure Ξ)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) {P : ProbabilityMeasure Ξ} (hP : P ∈ avarAmbiguitySet P₀ α)
    (Z : BoundedRV Ξ) :
    ∫ ξ, Z ξ ∂(P : Measure Ξ) ≤ avarRisk P₀ α Z := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · obtain ⟨hAC, hrn⟩ := hP
    have hrn1 : (P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ≤ᵐ[(P₀ : Measure Ξ)] 1 := by
      filter_upwards [hrn] with ξ hξ; simpa using hξ
    have hle_meas : (P : Measure Ξ) ≤ (P₀ : Measure Ξ) :=
      (Measure.rnDeriv_le_one_iff_le hAC).mp hrn1
    have hP_eq : (P : Measure Ξ) = (P₀ : Measure Ξ) := by
      ext s hs
      refine le_antisymm (hle_meas s) ?_
      by_contra hlt; push Not at hlt
      have h_univ := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt (hle_meas sᶜ)
      rw [measure_add_measure_compl hs, measure_add_measure_compl hs,
        measure_univ, measure_univ] at h_univ
      exact lt_irrefl _ h_univ
    rw [hP_eq, avarRisk_zero]
  · have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα_pos, hα.2⟩
    have h1α : 0 < (1 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hα.2)
    obtain ⟨hAC, hrn⟩ := hP
    set q := ProbabilityTheory.rvValueAtRisk (P₀ : Measure Ξ) α Z
    have hsplit : (Z : Ξ → ℝ) = fun ξ ↦ q + (Z ξ - q) := by ext ξ; ring
    have hIntSubP : Integrable (fun ξ ↦ Z ξ - q) (P : Measure Ξ) :=
      (Z.integrable (P : Measure Ξ)).sub (integrable_const q)
    have hIntMaxP : Integrable (fun ξ ↦ max (Z ξ - q) 0) (P : Measure Ξ) :=
      hIntSubP.sup (integrable_zero _ _ _)
    have hIntMaxP₀ : Integrable (fun ξ ↦ max (Z ξ - q) 0) (P₀ : Measure Ξ) :=
      ((Z.integrable (P₀ : Measure Ξ)).sub (integrable_const q)).sup (integrable_zero _ _ _)
    have hstep1 : ∫ ξ, Z ξ ∂(P : Measure Ξ) ≤ q + ∫ ξ, max (Z ξ - q) 0 ∂(P : Measure Ξ) := by
      conv_lhs => rw [hsplit]
      rw [integral_add (integrable_const q) hIntSubP, integral_const]
      simp only [probReal_univ, one_smul]
      exact add_le_add_right (integral_mono hIntSubP hIntMaxP fun ξ ↦ le_max_left _ _) q
    have hrn_real : ∀ᵐ ξ ∂(P₀ : Measure Ξ),
        ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ).toReal ≤ (1 - α)⁻¹ := by
      filter_upwards [hrn] with ξ hle using ENNReal.toReal_le_of_le_ofReal h1α.le hle
    have hIntProd1 : Integrable
        (fun ξ ↦ ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ) ξ).toReal * max (Z ξ - q) 0)
        (P₀ : Measure Ξ) := by
      have heq : (P : Measure Ξ) = (P₀ : Measure Ξ).withDensity
          ((P : Measure Ξ).rnDeriv (P₀ : Measure Ξ)) :=
        (Measure.withDensity_rnDeriv_eq (P : Measure Ξ) (P₀ : Measure Ξ) hAC).symm
      have hsmul := (integrable_withDensity_iff_integrable_smul'
        (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)).mp (heq ▸ hIntMaxP)
      simpa only [smul_eq_mul] using hsmul
    have hstep2 : ∫ ξ, max (Z ξ - q) 0 ∂(P : Measure Ξ) ≤
        (1 - α)⁻¹ * ∫ ξ, max (Z ξ - q) 0 ∂(P₀ : Measure Ξ) := by
      rw [integral_eq_integral_mul_toReal_rnDeriv hAC (fun ξ ↦ max (Z ξ - q) 0),
        ← integral_const_mul]
      refine integral_mono_ae hIntProd1 (hIntMaxP₀.const_mul (1 - α)⁻¹) ?_
      filter_upwards [hrn_real] with ξ hξ using mul_le_mul_of_nonneg_right hξ (le_max_right _ _)
    have _ : IsProbabilityMeasure ((P₀ : Measure Ξ).map Z) :=
      (Measure.isProbabilityMeasure_map_iff Z.measurable.aemeasurable).mpr inferInstance
    have hIdMap : Integrable id ((P₀ : Measure Ξ).map Z) :=
      (integrable_map_measure aestronglyMeasurable_id Z.measurable.aemeasurable).mpr
        (Z.integrable (P₀ : Measure Ξ))
    have hRU : q + (1 - α)⁻¹ * ∫ ξ, max (Z ξ - q) 0 ∂(P₀ : Measure Ξ) = avarRisk P₀ α Z := by
      rw [avarRisk_eq_rvExpectedShortfall P₀ α Z, ProbabilityTheory.rvExpectedShortfall_apply,
        ← ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hIdMap hα_Ioo,
        ProbabilityTheory.rockafellarUryasevObj_apply,
        integral_map Z.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      dsimp only [q]; rw [ProbabilityTheory.rvValueAtRisk_apply]
    linarith

/-- **Worst-case attainment for Average Value-at-Risk**: for every `α ∈ Set.Ico 0 1` and
`Z : BoundedRV Ξ`, there exists `PStar ∈ avarAmbiguitySet P₀ α` attaining
`∫ ξ, Z ξ ∂PStar = avarRisk P₀ α Z`. -/
theorem exists_mem_avarAmbiguitySet_integral_eq_avarRisk (P₀ : ProbabilityMeasure Ξ)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) (Z : BoundedRV Ξ) :
    ∃ PStar ∈ avarAmbiguitySet P₀ α, ∫ ξ, Z ξ ∂(PStar : Measure Ξ) = avarRisk P₀ α Z := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · exact ⟨P₀, mem_avarAmbiguitySet_self P₀ hα, (avarRisk_zero P₀ Z).symm⟩
  · have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα_pos, hα.2⟩
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have hinv_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr h1α_pos
    let μZ : Measure ℝ := (P₀ : Measure Ξ).map Z
    have _ : IsProbabilityMeasure μZ :=
      (Measure.isProbabilityMeasure_map_iff Z.measurable.aemeasurable).mpr inferInstance
    let q : ℝ := μZ.quantile α
    let sGt : Set Ξ := {ξ | q < Z ξ}; let sEq : Set Ξ := {ξ | Z ξ = q}
    have hsGt : MeasurableSet sGt := measurableSet_lt measurable_const Z.measurable
    have hsEq : MeasurableSet sEq := measurableSet_eq_fun Z.measurable measurable_const
    have hDisj : Disjoint sGt sEq := Set.disjoint_left.mpr fun _ (h1 : q < Z _) (h2 : Z _ = q) ↦
      h1.ne' h2
    let pGt : ℝ := (P₀ : Measure Ξ).real sGt; let pEq : ℝ := (P₀ : Measure Ξ).real sEq
    have hpGt_le : pGt ≤ 1 - α := by
      have hpGt_eq : pGt = 1 - ProbabilityTheory.cdf μZ q := by
        rw [← Measure.measureReal_Ioi_eq_one_sub_cdf μZ q,
          map_measureReal_apply Z.measurable measurableSet_Ioi]; rfl
      linarith [hpGt_eq, Measure.le_cdf_quantile μZ hα.2]
    have hpGtEq_ge : 1 - α ≤ pGt + pEq := by
      have hunion : sGt ∪ sEq = (Z ⁻¹' Iio q)ᶜ := by
        ext ξ
        simp only [sGt, sEq, mem_union, Set.mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_Iio,
          not_lt]
        exact ⟨fun h ↦ h.elim le_of_lt ge_of_eq, fun h ↦ h.lt_or_eq.imp id Eq.symm⟩
      have hpGtEq_eq : pGt + pEq = 1 - μZ.real (Iio q) := by
        rw [← measureReal_union hDisj hsEq, hunion,
          measureReal_compl (Z.measurable measurableSet_Iio), probReal_univ,
          map_measureReal_apply Z.measurable measurableSet_Iio]
      linarith [hpGtEq_eq, Measure.measureReal_Iio_quantile_le μZ hα_pos]
    let cEq : ℝ := if pEq = 0 then 0 else (1 - α - pGt) / ((1 - α) * pEq)
    have hcEq_nonneg : 0 ≤ cEq := by
      dsimp only [cEq]; split_ifs with hp0
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hpGt_le)
          (mul_nonneg h1α_pos.le (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)).le)
    have hcEq_le : cEq ≤ (1 - α)⁻¹ := by
      dsimp only [cEq]; split_ifs with hp0
      · exact hinv_pos.le
      · have hpEq_pos : 0 < pEq := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
        rw [div_le_iff₀ (mul_pos h1α_pos hpEq_pos), inv_mul_cancel_left₀ h1α_pos.ne']; linarith
    let w : Ξ → ℝ := sGt.indicator (fun _ ↦ (1 - α)⁻¹) + sEq.indicator (fun _ ↦ cEq)
    have hw_meas : Measurable w :=
      (measurable_const.indicator hsGt).add (measurable_const.indicator hsEq)
    have hw_nonneg : ∀ ξ, 0 ≤ w ξ := fun ξ ↦
      add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hinv_pos.le) ξ)
        (Set.indicator_nonneg (fun _ _ ↦ hcEq_nonneg) ξ)
    have hw_le : ∀ ξ, w ξ ≤ (1 - α)⁻¹ := fun ξ ↦ by
      by_cases h1 : ξ ∈ sGt
      · simp [w, h1, Disjoint.notMem_of_mem_left hDisj h1]
      · by_cases h2 : ξ ∈ sEq <;> simp [w, h1, h2, hcEq_le, hinv_pos.le]
    have hw_int : Integrable w (P₀ : Measure Ξ) :=
      ((integrable_const (1 - α)⁻¹).indicator hsGt).add ((integrable_const cEq).indicator hsEq)
    have hw_integral_one : ∫ ξ, w ξ ∂(P₀ : Measure Ξ) = 1 := by
      have hw_pt : (fun ξ ↦ w ξ) =
          fun ξ ↦ sGt.indicator (fun _ ↦ (1 - α)⁻¹) ξ + sEq.indicator (fun _ ↦ cEq) ξ := rfl
      rw [hw_pt,
        integral_add ((integrable_const _).indicator hsGt) ((integrable_const _).indicator hsEq),
        integral_indicator hsGt, integral_indicator hsEq, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul]
      change pGt * (1 - α)⁻¹ + pEq * cEq = 1
      dsimp only [cEq]; split_ifs with hp0
      · rw [hp0, zero_mul, add_zero, (by linarith : pGt = 1 - α), mul_inv_cancel₀ h1α_pos.ne']
      · field_simp [h1α_pos.ne', hp0]; ring
    let μStar : Measure Ξ := (P₀ : Measure Ξ).withDensity (fun ξ ↦ ENNReal.ofReal (w ξ))
    have hμStar_univ : μStar Set.univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nonneg),
        hw_integral_one, ENNReal.ofReal_one]
    let PStar : ProbabilityMeasure Ξ := ⟨μStar, ⟨hμStar_univ⟩⟩
    have hPStar_mem : PStar ∈ avarAmbiguitySet P₀ α := by
      refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
      filter_upwards [Measure.rnDeriv_withDensity (P₀ : Measure Ξ) hw_meas.ennreal_ofReal]
        with ξ hξ
      change μStar.rnDeriv (P₀ : Measure Ξ) ξ ≤ ENNReal.ofReal (1 - α)⁻¹
      exact hξ.trans_le (ENNReal.ofReal_le_ofReal (hw_le ξ))
    have hpoint : ∀ ξ : Ξ, w ξ * (Z ξ - q) = (1 - α)⁻¹ * max (Z ξ - q) 0 := fun ξ ↦ by
      by_cases h1 : ξ ∈ sGt
      · simp [w, h1, Disjoint.notMem_of_mem_left hDisj h1, max_eq_left (sub_pos.mpr h1).le]
      · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h1)), mul_zero]
        by_cases h2 : ξ ∈ sEq
        · have heq : Z ξ = q := h2; simp [heq]
        · simp [w, h1, h2]
    have hIntSubStar : Integrable (fun ξ ↦ Z ξ - q) (PStar : Measure Ξ) :=
      (Z.integrable (PStar : Measure Ξ)).sub (integrable_const q)
    have hsplit : (Z : Ξ → ℝ) = fun ξ ↦ q + (Z ξ - q) := by ext ξ; ring
    have hIdMap : Integrable id μZ :=
      (integrable_map_measure aestronglyMeasurable_id Z.measurable.aemeasurable).mpr
        (Z.integrable (P₀ : Measure Ξ))
    refine ⟨PStar, hPStar_mem, ?_⟩
    calc
      ∫ ξ, Z ξ ∂(PStar : Measure Ξ)
        = q + ∫ ξ, (Z ξ - q) ∂(PStar : Measure Ξ) := by
            conv_lhs => rw [hsplit]
            rw [integral_add (integrable_const q) hIntSubStar, integral_const]; simp [probReal_univ]
      _ = q + ∫ ξ, (ENNReal.ofReal (w ξ)).toReal • (Z ξ - q) ∂(P₀ : Measure Ξ) := by
            congr 1
            exact integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun ξ ↦ Z ξ - q)
      _ = q + ∫ ξ, w ξ * (Z ξ - q) ∂(P₀ : Measure Ξ) := by
            congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
            simp [ENNReal.toReal_ofReal (hw_nonneg ξ)]
      _ = q + (1 - α)⁻¹ * ∫ ξ, max (Z ξ - q) 0 ∂(P₀ : Measure Ξ) := by
            simp_rw [hpoint, integral_const_mul]
      _ = ProbabilityTheory.rockafellarUryasevObj μZ α (ProbabilityTheory.valueAtRisk μZ α) := by
            rw [ProbabilityTheory.rockafellarUryasevObj_apply, ProbabilityTheory.valueAtRisk_apply,
              integral_map Z.measurable.aemeasurable
                (Continuous.aestronglyMeasurable (by fun_prop))]
      _ = avarRisk P₀ α Z := by
            rw [ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hIdMap hα_Ioo,
              avarRisk_eq_rvExpectedShortfall P₀ α Z, ProbabilityTheory.rvExpectedShortfall_apply]

/-- **Exact dual representation of Average Value-at-Risk**:
for every `α ∈ Set.Ico 0 1` and `Z : BoundedRV Ξ`,
`avarRisk P₀ α Z = drRiskFunctional (avarAmbiguitySet P₀ α) Z`. -/
theorem avarRisk_eq_drRiskFunctional_avarAmbiguitySet (P₀ : ProbabilityMeasure Ξ)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) (Z : BoundedRV Ξ) :
    avarRisk P₀ α Z = drRiskFunctional (avarAmbiguitySet P₀ α) Z := by
  refine le_antisymm ?_ ((drRiskFunctional_le_iff (nonempty_avarAmbiguitySet P₀ hα) _ _).mpr
    fun P hP ↦ integral_le_avarRisk_of_mem_avarAmbiguitySet P₀ hα hP Z)
  obtain ⟨PStar, hPStar, hEq⟩ := exists_mem_avarAmbiguitySet_integral_eq_avarRisk P₀ hα Z
  exact hEq ▸ integral_le_drRiskFunctional hPStar Z

end AVaRDuality

/-! ### Wasserstein ambiguity sets -/

section WassersteinAmbiguity

/-- Wasserstein ambiguity ball around a reference probability measure `P₀` of radius `r : ℝ≥0`
and exponent `p`:
$\mathcal{P}_r^{\mathrm{W}}(P_0) = \{P \in \mathcal{M}(\Xi) : W_p(P, P_0) \le r\}$. -/
def wassersteinAmbiguitySet {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    (p : ℝ≥0∞) (P₀ : ProbabilityMeasure Ξ) (r : ℝ≥0) : Set (ProbabilityMeasure Ξ) :=
  {P : ProbabilityMeasure Ξ | TauCeti.wassersteinEDist p (P : Measure Ξ) (P₀ : Measure Ξ) ≤
    (r : ℝ≥0∞)}

/-- Definitional equality for `wassersteinAmbiguitySet`. -/
lemma wassersteinAmbiguitySet_def {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    (p : ℝ≥0∞) (P₀ : ProbabilityMeasure Ξ) (r : ℝ≥0) :
    wassersteinAmbiguitySet p P₀ r =
      {P : ProbabilityMeasure Ξ | TauCeti.wassersteinEDist p (P : Measure Ξ) (P₀ : Measure Ξ) ≤
        (r : ℝ≥0∞)} := rfl

/-- Membership characterization for `wassersteinAmbiguitySet`. -/
@[simp, grind =]
lemma mem_wassersteinAmbiguitySet_iff {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    {p : ℝ≥0∞} {P₀ P : ProbabilityMeasure Ξ} {r : ℝ≥0} :
    P ∈ wassersteinAmbiguitySet p P₀ r ↔
      TauCeti.wassersteinEDist p (P : Measure Ξ) (P₀ : Measure Ξ) ≤ (r : ℝ≥0∞) := Iff.rfl

/-- On a second-countable Borel space (where ground distance is jointly measurable), the center
`P₀` belongs to `wassersteinAmbiguitySet p P₀ r` for every radius `r : ℝ≥0`. -/
theorem mem_wassersteinAmbiguitySet_self {Ξ : Type*} [PseudoEMetricSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (p : ℝ≥0∞) (P₀ : ProbabilityMeasure Ξ) (r : ℝ≥0) :
    P₀ ∈ wassersteinAmbiguitySet p P₀ r := by
  rw [mem_wassersteinAmbiguitySet_iff,
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
  exact zero_le

/-- `wassersteinAmbiguitySet p P₀ r` is nonempty on a second-countable Borel space for every
`r : ℝ≥0`. -/
theorem nonempty_wassersteinAmbiguitySet {Ξ : Type*} [PseudoEMetricSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (p : ℝ≥0∞) (P₀ : ProbabilityMeasure Ξ) (r : ℝ≥0) :
    (wassersteinAmbiguitySet p P₀ r).Nonempty :=
  ⟨P₀, mem_wassersteinAmbiguitySet_self p P₀ r⟩

/-- **Weak closedness of Wasserstein ambiguity balls**: on a Polish Borel space, for any
exponent `p : ℝ≥0∞` and radius `r : ℝ≥0`, `wassersteinAmbiguitySet p P₀ r` is closed in the weak
topology on `ProbabilityMeasure Ξ`. -/
theorem isClosed_wassersteinAmbiguitySet {Ξ : Type*} [PseudoEMetricSpace Ξ] [PolishSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (p : ℝ≥0∞) (P₀ : ProbabilityMeasure Ξ) (r : ℝ≥0) :
    IsClosed (wassersteinAmbiguitySet p P₀ r) := by
  have hlsc : LowerSemicontinuous (fun P : ProbabilityMeasure Ξ ↦
      TauCeti.wassersteinEDist p (P : Measure Ξ) (P₀ : Measure Ξ)) :=
    (TauCeti.lowerSemicontinuous_wassersteinEDist (X := Ξ) p).comp
      (continuous_id.prodMk continuous_const)
  exact hlsc.isClosed_preimage (r : ℝ≥0∞)

/-- **Convexity of Wasserstein ambiguity balls**: on a Polish Borel space, for `1 ≤ p` and
`p ≠ ∞`, the measure image of `wassersteinAmbiguitySet p P₀ r` is convex over `ℝ≥0`. -/
theorem convex_wassersteinAmbiguitySet {Ξ : Type*} [PseudoEMetricSpace Ξ] [PolishSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (P₀ : ProbabilityMeasure Ξ) (r : ℝ≥0) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Ξ → Measure Ξ) '' wassersteinAmbiguitySet p P₀ r) := by
  rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b _ _ hab
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  let Q : ProbabilityMeasure Ξ := ProbabilityMeasure.convexComb hab_enn P₁ P₂
  have hQ_coe : (Q : Measure Ξ) = a • (P₁ : Measure Ξ) + b • (P₂ : Measure Ξ) := by
    rw [ProbabilityMeasure.toMeasure_convexComb, ENNReal.smul_def, ENNReal.smul_def]
  refine ⟨Q, ?_, hQ_coe⟩
  rw [mem_wassersteinAmbiguitySet_iff, hQ_coe, TauCeti.wassersteinEDist_comm measurable_edist]
  have h₁ : TauCeti.wassersteinEDist p (P₀ : Measure Ξ) (P₁ : Measure Ξ) ^ p.toReal ≤
      (r : ℝ≥0∞) ^ p.toReal := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact ENNReal.rpow_le_rpow hP₁ hp_pos.le
  have h₂ : TauCeti.wassersteinEDist p (P₀ : Measure Ξ) (P₂ : Measure Ξ) ^ p.toReal ≤
      (r : ℝ≥0∞) ^ p.toReal := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact ENNReal.rpow_le_rpow hP₂ hp_pos.le
  have hmix : TauCeti.wassersteinEDist p (P₀ : Measure Ξ)
      ((a : ℝ≥0∞) • (P₁ : Measure Ξ) + (b : ℝ≥0∞) • (P₂ : Measure Ξ)) ^ p.toReal ≤
      (r : ℝ≥0∞) ^ p.toReal :=
    (TauCeti.wassersteinEDist_smul_add_smul_rpow_le measurable_edist hab_enn _ _ _).trans
      ((add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)).trans_eq
        (by rw [← add_mul, hab_enn, one_mul]))
  simpa only [ENNReal.rpow_rpow_inv hp_pos.ne', ENNReal.smul_def] using
    ENNReal.rpow_le_rpow hmix (inv_nonneg.mpr hp_pos.le)

end WassersteinAmbiguity

end Papers.arxiv_2406_05648

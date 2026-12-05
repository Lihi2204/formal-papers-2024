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

public import Papers.arxiv_2410_09462.Defs

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Twisted Convolution, Proposition 2.6, and Weyl Multiplier Commutation

Formalizes the twisted convolution $f \times g$ on $L^1(G \times \widehat{G}; A)$ and its
$L^1$-$L^q$ and $L^q$-$L^1$ actions, proves **Proposition 2.6** (`lr1`), proves Young's
inequality, a.e. pointwise identification, associativity, elementary-tensor factorization,
and the fundamental multiplier commutation $T(f \times g) = (T f) \times g$.

## Main declarations

* `Papers.arxiv_2410_09462.twistedConv`: pointwise twisted convolution
  $(f \times g)(x, \chi) = \int (T^t_{(x', \chi')} f)(x, \chi)\, g(x', \chi')\,dx'\,d\chi'$.
* `Papers.arxiv_2410_09462.twistedConv_eq_left`: equality of the two Section 2 formulas
  for $f \times g$.
* `Papers.arxiv_2410_09462.twistedConvLpLeft`,
  `Papers.arxiv_2410_09462.twistedConvLpRight`,
  `Papers.arxiv_2410_09462.twistedConvLp`: Bochner-integral twisted convolution on
  $L^1 \times L^q \to L^q$, $L^q \times L^1 \to L^q$, and $L^1 \times L^1 \to L^1$.
* `Papers.arxiv_2410_09462.prop_2_6_twistedRightTranslate_twistedConv`: **Proposition 2.6**
  (`lr1`), $T^t_{(x, \chi)}(f \times g) = f \times (T^t_{(x, \chi)} g)$.
* `Papers.arxiv_2410_09462.isWeylMultiplier_map_twistedConv`: every Weyl multiplier satisfies
  $T(f \times g) = (T f) \times g$ for $f, g \in L^1(G \times \widehat{G}; A)$.
* `Papers.arxiv_2410_09462.twistedConvLpLeft_assoc`: associativity
  $(f \times g) \times h = f \times (g \times h)$.
* `Papers.arxiv_2410_09462.twistedConvLpLeft_elemTensorLp`: elementary-tensor factorization
  $(\varphi \otimes a) \times (\psi \otimes b) = (\varphi \times \psi) \otimes (a b)$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Pointwise Twisted Convolution -/

section PointwiseTwistedConv

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- Pointwise twisted convolution of $A$-valued functions on $G \times \widehat{G}$:
$(f \times g)(p) = \int_{G \times \widehat{G}} (T^t_q f)(p)\, g(q)\,dq$ (Section 2). -/
def twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    (f g : G × PontryaginDual G → A) : G × PontryaginDual G → A :=
  fun p ↦ ∫ q, twistedRightTranslate q f p * g q ∂phaseMeasure μG

/-- Definitional unfolding of `twistedConv`. -/
lemma twistedConv_def (μG : Measure G) [μG.IsHaarMeasure]
    (f g : G × PontryaginDual G → A) :
    twistedConv μG f g = fun p ↦ ∫ q, twistedRightTranslate q f p * g q ∂phaseMeasure μG := by rfl

/-- Evaluation formula for `twistedConv`. -/
@[simp]
theorem twistedConv_apply (μG : Measure G) [μG.IsHaarMeasure]
    (f g : G × PontryaginDual G → A) (p : G × PontryaginDual G) :
    twistedConv μG f g p = ∫ q, twistedRightTranslate q f p * g q ∂phaseMeasure μG := by rfl

/-- Equivalence of the two Section 2 formulas for twisted convolution:
$\int (T^t_q f)(p)\, g(q)\,dq = \int f(q)\, (L^t_q g)(p)\,dq$. -/
theorem twistedConv_eq_left [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (μG : Measure G) [μG.IsHaarMeasure]
    (f g : G × PontryaginDual G → A) (p : G × PontryaginDual G) :
    twistedConv μG f g p = ∫ q, f q * twistedLeftTranslate q g p ∂phaseMeasure μG := by
  rw [twistedConv_apply]
  have hmp_inv : MeasurePreserving (Inv.inv : G × PontryaginDual G → G × PontryaginDual G)
      (phaseMeasure μG) (phaseMeasure μG) :=
    Measure.measurePreserving_inv (phaseMeasure μG)
  have hmp_mul : MeasurePreserving (fun q ↦ q * p) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_right (phaseMeasure μG) p
  let hequiv : G × PontryaginDual G ≃ᵐ G × PontryaginDual G :=
    (MeasurableEquiv.inv (G × PontryaginDual G)).trans (MeasurableEquiv.mulRight p)
  have hmp_e : MeasurePreserving hequiv (phaseMeasure μG) (phaseMeasure μG) :=
    hmp_mul.comp hmp_inv
  rw [← hmp_e.integral_comp' (g := fun q ↦ twistedRightTranslate q f p * g q)]
  congr 1
  ext r
  have heq_r : hequiv r = r⁻¹ * p := rfl
  rw [heq_r, twistedRightTranslate_apply, twistedLeftTranslate_apply]
  have h1 : p * (r⁻¹ * p)⁻¹ = r := by group
  have h2 : r⁻¹ * p = p * r⁻¹ := mul_comm _ _
  have h3 : (r⁻¹ * p).2 = p.2 * r.2⁻¹ := by rw [Prod.snd_mul, Prod.snd_inv, mul_comm]
  have h4 : p.1 * (r⁻¹ * p).1⁻¹ = r.1 := by
    have := congr_arg Prod.fst h1
    simpa only [Prod.fst_mul, Prod.fst_inv] using this
  rw [h1, h3, h4, h2, smul_mul_assoc, mul_smul_comm]

end PointwiseTwistedConv

/-! ### Section 2: Bochner-Integral Twisted Convolution on `Lp` Spaces -/

section LpTwistedConv

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Continuous bilinear map $(a, h) \mapsto \Lambda_a h$ from $A \times L^q$ to $L^q$. -/
def leftMulLpBilin (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    A →L[ℂ] Lp A q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ leftMulLp μG q a
      map_add' := fun a b ↦ by
        ext1 f
        apply Lp.ext
        filter_upwards [coeFn_leftMulLp μG q (a + b) f,
          Lp.coeFn_add (leftMulLp μG q a f) (leftMulLp μG q b f),
          coeFn_leftMulLp μG q a f, coeFn_leftMulLp μG q b f] with z h1 h2 h3 h4
        change (leftMulLp μG q (a + b) f) z = (leftMulLp μG q a f + leftMulLp μG q b f) z
        rw [h1, h2, Pi.add_apply, h3, h4, add_mul]
      map_smul' := fun c a ↦ by
        ext1 f
        apply Lp.ext
        filter_upwards [coeFn_leftMulLp μG q (c • a) f,
          Lp.coeFn_smul c (leftMulLp μG q a f), coeFn_leftMulLp μG q a f] with z h1 h2 h3
        change (leftMulLp μG q (c • a) f) z = (c • leftMulLp μG q a f) z
        rw [h1, h2, Pi.smul_apply, h3, smul_mul_assoc] }
    1 (fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_leftMulLp_le μG q a))

/-- Evaluation of `leftMulLpBilin`. -/
@[simp]
theorem leftMulLpBilin_apply (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) :
    leftMulLpBilin μG q a = leftMulLp μG q a := by rfl

/-- Continuous bilinear map $(a, h) \mapsto M_a h$ from $A \times L^q(G \times \widehat{G}; A)$
to $L^q(G \times \widehat{G}; A)$. -/
def rightMulLpBilin (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    A →L[ℂ] Lp A q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ rightMulLp μG q a
      map_add' := fun a b ↦ by
        ext1 f
        apply Lp.ext
        filter_upwards [coeFn_rightMulLp μG q (a + b) f,
          Lp.coeFn_add (rightMulLp μG q a f) (rightMulLp μG q b f),
          coeFn_rightMulLp μG q a f, coeFn_rightMulLp μG q b f] with z h1 h2 h3 h4
        change (rightMulLp μG q (a + b) f) z = (rightMulLp μG q a f + rightMulLp μG q b f) z
        rw [h1, h2, Pi.add_apply, h3, h4, mul_add]
      map_smul' := fun c a ↦ by
        ext1 f
        apply Lp.ext
        filter_upwards [coeFn_rightMulLp μG q (c • a) f,
          Lp.coeFn_smul c (rightMulLp μG q a f), coeFn_rightMulLp μG q a f] with z h1 h2 h3
        change (rightMulLp μG q (c • a) f) z = (c • rightMulLp μG q a f) z
        rw [h1, h2, Pi.smul_apply, h3, mul_smul_comm] }
    1 (fun a ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun f ↦ ?_
      rw [mul_comm]; exact norm_rightMulLp_le μG q a f)

/-- Evaluation of `rightMulLpBilin`. -/
@[simp]
theorem rightMulLpBilin_apply (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) :
    rightMulLpBilin μG q a = rightMulLp μG q a := by rfl

/-- Bochner integrability of $p \mapsto \Lambda_{f(p)}(L^t_p g)$ for $f \in L^1$, $g \in L^q$. -/
theorem integrable_leftMul_twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    Integrable (fun p ↦ leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g))
      (phaseMeasure μG) := by
  have hmeas : AEStronglyMeasurable
      (fun p ↦ leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g)) (phaseMeasure μG) := by
    have hcont : Continuous (fun pair : A × Lp A q (phaseMeasure μG) ↦
        leftMulLpBilin μG q pair.1 pair.2) :=
      ((leftMulLpBilin μG q).continuous.comp continuous_fst).clm_apply continuous_snd
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk
        (continuous_twistedLeftTranslateLp μG hq g).aestronglyMeasurable)
  refine Integrable.mono' ((L1.integrable_coeFn f).norm.mul_const ‖g‖) hmeas (.of_forall fun p ↦ ?_)
  calc ‖leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g)‖
      ≤ ‖f p‖ * ‖twistedLeftTranslateLp μG q p g‖ := norm_leftMulLp_le μG q (f p) _
    _ = ‖f p‖ * ‖g‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Bochner integrability of $p \mapsto M_{g(p)}(T^t_p f)$ for $f \in L^q$, $g \in L^1$. -/
theorem integrable_rightMul_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    Integrable (fun p ↦ rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f))
      (phaseMeasure μG) := by
  have hmeas : AEStronglyMeasurable
      (fun p ↦ rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f)) (phaseMeasure μG) := by
    have hcont : Continuous (fun pair : A × Lp A q (phaseMeasure μG) ↦
        rightMulLpBilin μG q pair.1 pair.2) :=
      ((rightMulLpBilin μG q).continuous.comp continuous_fst).clm_apply continuous_snd
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).prodMk
        (continuous_twistedRightTranslateLp μG hq f).aestronglyMeasurable)
  refine Integrable.mono' ((L1.integrable_coeFn g).norm.mul_const ‖f‖) hmeas (.of_forall fun p ↦ ?_)
  calc ‖rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f)‖
      ≤ ‖twistedRightTranslateLp μG q p f‖ * ‖g p‖ := norm_rightMulLp_le μG q (g p) _
    _ = ‖g p‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map, mul_comm]

/-- Left $L^1$-$L^q$ twisted convolution
$f \times g := \int \Lambda_{f(p)}(L^t_p g)\,dp \in L^q(G \times \widehat{G}; A)$
for $f \in L^1(G \times \widehat{G}; A)$ and $g \in L^q(G \times \widehat{G}; A)$. -/
def twistedConvLpLeft (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    Lp A q (phaseMeasure μG) :=
  ∫ p, leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g) ∂phaseMeasure μG

/-- Definitional unfolding of `twistedConvLpLeft`. -/
lemma twistedConvLpLeft_def (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q f g =
      ∫ p, leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g) ∂phaseMeasure μG := by rfl

/-- Right $L^q$-$L^1$ twisted convolution
$f \times g := \int M_{g(p)}(T^t_p f)\,dp \in L^q(G \times \widehat{G}; A)$
for $f \in L^q(G \times \widehat{G}; A)$ and $g \in L^1(G \times \widehat{G}; A)$. -/
def twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    Lp A q (phaseMeasure μG) :=
  ∫ p, rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f) ∂phaseMeasure μG

/-- Definitional unfolding of `twistedConvLpRight`. -/
lemma twistedConvLpRight_def (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLpRight μG q f g =
      ∫ p, rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f) ∂phaseMeasure μG := by rfl

/-- Young's inequality for `twistedConvLpLeft`: `‖f × g‖_q ≤ ‖f‖_1 * ‖g‖_q`. -/
theorem norm_twistedConvLpLeft_le (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    ‖twistedConvLpLeft μG q f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [twistedConvLpLeft_def]
  calc ‖∫ p, leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g) ∂phaseMeasure μG‖
      ≤ ∫ p, ‖leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g)‖ ∂phaseMeasure μG :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p, ‖f p‖ * ‖g‖ ∂phaseMeasure μG := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((L1.integrable_coeFn f).norm.mul_const ‖g‖) (.of_forall fun p ↦ ?_)
        calc ‖leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g)‖
            ≤ ‖f p‖ * ‖twistedLeftTranslateLp μG q p g‖ := norm_leftMulLp_le μG q (f p) _
          _ = ‖f p‖ * ‖g‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖f‖ * ‖g‖ := by rw [integral_mul_const, L1.norm_eq_integral_norm]

/-- Young's inequality for `twistedConvLpRight`: `‖f × g‖_q ≤ ‖f‖_q * ‖g‖_1`. -/
theorem norm_twistedConvLpRight_le (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    ‖twistedConvLpRight μG q f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [twistedConvLpRight_def]
  calc ‖∫ p, rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f) ∂phaseMeasure μG‖
      ≤ ∫ p, ‖rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f)‖ ∂phaseMeasure μG :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p, ‖g p‖ * ‖f‖ ∂phaseMeasure μG := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((L1.integrable_coeFn g).norm.mul_const ‖f‖) (.of_forall fun p ↦ ?_)
        calc ‖rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f)‖
            ≤ ‖twistedRightTranslateLp μG q p f‖ * ‖g p‖ := norm_rightMulLp_le μG q (g p) _
          _ = ‖g p‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map, mul_comm]
    _ = ‖f‖ * ‖g‖ := by rw [integral_mul_const, L1.norm_eq_integral_norm, mul_comm]

/-- Left additivity of `twistedConvLpLeft`. -/
theorem twistedConvLpLeft_add_left (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f₁ f₂ : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q (f₁ + f₂) g =
      twistedConvLpLeft μG q f₁ g + twistedConvLpLeft μG q f₂ g := by
  simp only [twistedConvLpLeft_def]
  rw [← integral_add (integrable_leftMul_twistedLeftTranslateLp μG hq f₁ g)
    (integrable_leftMul_twistedLeftTranslateLp μG hq f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁ f₂] with p hp
  rw [hp, Pi.add_apply]
  exact congr_fun (congr_arg DFunLike.coe (map_add (leftMulLpBilin μG q) (f₁ p) (f₂ p))) _

/-- Right additivity of `twistedConvLpLeft`. -/
theorem twistedConvLpLeft_add_right (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g₁ g₂ : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q f (g₁ + g₂) =
      twistedConvLpLeft μG q f g₁ + twistedConvLpLeft μG q f g₂ := by
  simp only [twistedConvLpLeft_def]
  rw [← integral_add (integrable_leftMul_twistedLeftTranslateLp μG hq f g₁)
    (integrable_leftMul_twistedLeftTranslateLp μG hq f g₂)]
  congr 1; ext p; simp [map_add]

/-- Left scalar linearity of `twistedConvLpLeft`. -/
theorem twistedConvLpLeft_smul_left (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q (c • f) g = c • twistedConvLpLeft μG q f g := by
  simp only [twistedConvLpLeft_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with p hp
  rw [hp, Pi.smul_apply]
  exact congr_fun (congr_arg DFunLike.coe (map_smul (leftMulLpBilin μG q) c (f p))) _

/-- Right scalar linearity of `twistedConvLpLeft`. -/
theorem twistedConvLpLeft_smul_right (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q f (c • g) = c • twistedConvLpLeft μG q f g := by
  simp only [twistedConvLpLeft_def, ← integral_smul]
  congr 1; ext p; simp [map_smul]

/-- Left additivity of `twistedConvLpRight`. -/
theorem twistedConvLpRight_add_left (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f₁ f₂ : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLpRight μG q (f₁ + f₂) g =
      twistedConvLpRight μG q f₁ g + twistedConvLpRight μG q f₂ g := by
  simp only [twistedConvLpRight_def]
  rw [← integral_add (integrable_rightMul_twistedRightTranslateLp μG hq f₁ g)
    (integrable_rightMul_twistedRightTranslateLp μG hq f₂ g)]
  congr 1; ext p; simp [map_add]

/-- Right additivity of `twistedConvLpRight`. -/
theorem twistedConvLpRight_add_right (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A q (phaseMeasure μG)) (g₁ g₂ : Lp A 1 (phaseMeasure μG)) :
    twistedConvLpRight μG q f (g₁ + g₂) =
      twistedConvLpRight μG q f g₁ + twistedConvLpRight μG q f g₂ := by
  simp only [twistedConvLpRight_def]
  rw [← integral_add (integrable_rightMul_twistedRightTranslateLp μG hq f g₁)
    (integrable_rightMul_twistedRightTranslateLp μG hq f g₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g₁ g₂] with p hp
  rw [hp, Pi.add_apply]
  exact congr_fun (congr_arg DFunLike.coe (map_add (rightMulLpBilin μG q) (g₁ p) (g₂ p))) _

/-- Left scalar linearity of `twistedConvLpRight`. -/
theorem twistedConvLpRight_smul_left (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ)
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLpRight μG q (c • f) g = c • twistedConvLpRight μG q f g := by
  simp only [twistedConvLpRight_def, ← integral_smul]
  congr 1; ext p; simp [map_smul]

/-- Right scalar linearity of `twistedConvLpRight`. -/
theorem twistedConvLpRight_smul_right (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ)
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLpRight μG q f (c • g) = c • twistedConvLpRight μG q f g := by
  simp only [twistedConvLpRight_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c g] with p hp
  rw [hp, Pi.smul_apply]
  exact congr_fun (congr_arg DFunLike.coe (map_smul (rightMulLpBilin μG q) c (g p))) _

/-! ### Section 3: Proposition 2.6, Multiplier Commutation, and Algebra Actions -/

variable [CompleteSpace A]

/-- **Proposition 2.6 (`lr1`)**: For $f \in L^1(G \times \widehat{G}; A)$,
$g \in L^q(G \times \widehat{G}; A)$ ($1 \le q < \infty$), and $(x, \chi) \in G \times \widehat{G}$,
$$T^t_{(x, \chi)}(f \times g) = f \times T^t_{(x, \chi)} g.$$ -/
theorem prop_2_6_twistedRightTranslate_twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG))
    (p : G × PontryaginDual G) :
    twistedRightTranslateLp μG q p (twistedConvLpLeft μG q f g) =
      twistedConvLpLeft μG q f (twistedRightTranslateLp μG q p g) := by
  rw [twistedConvLpLeft_def, twistedConvLpLeft_def]
  have hint := integrable_leftMul_twistedLeftTranslateLp μG hq f g
  have hcomm := (twistedRightTranslateLp μG q p).toLinearIsometry.toContinuousLinearMap
    |>.integral_comp_comm hint
  change ((twistedRightTranslateLp μG q p).toLinearIsometry.toContinuousLinearMap) _ = _
  rw [← hcomm]
  congr 1; ext1 r
  change twistedRightTranslateLp μG q p (leftMulLp μG q (f r) (twistedLeftTranslateLp μG q r g)) =
    leftMulLp μG q (f r) (twistedLeftTranslateLp μG q r (twistedRightTranslateLp μG q p g))
  rw [← leftMulLp_twistedRightTranslateLp, twistedRightTranslateLp_twistedLeftTranslateLp]

/-- Right multiplication on the right factor commutes with `twistedConvLpLeft`:
$(f \times g) a = f \times (g a)$. -/
theorem rightMulLp_twistedConvLpLeft (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (a : A) (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    rightMulLp μG q a (twistedConvLpLeft μG q f g) =
      twistedConvLpLeft μG q f (rightMulLp μG q a g) := by
  rw [twistedConvLpLeft_def, twistedConvLpLeft_def]
  rw [← (rightMulLp μG q a).integral_comp_comm
    (integrable_leftMul_twistedLeftTranslateLp μG hq f g)]
  congr 1; ext1 r
  rw [rightMulLp_leftMulLp, rightMulLp_twistedLeftTranslateLp]

/-- Left multiplication on the left factor commutes with `twistedConvLpLeft`:
$a (f \times g) = (a f) \times g$. -/
theorem leftMulLp_twistedConvLpLeft (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (a : A) (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    leftMulLp μG q a (twistedConvLpLeft μG q f g) =
      twistedConvLpLeft μG q (leftMulLp μG 1 a f) g := by
  rw [twistedConvLpLeft_def, twistedConvLpLeft_def]
  rw [← (leftMulLp μG q a).integral_comp_comm
    (integrable_leftMul_twistedLeftTranslateLp μG hq f g)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_leftMulLp μG 1 a f] with r hr
  rw [hr, leftMulLp_mul]

/-- Left multiplication on the left factor commutes with `twistedConvLpRight`:
$a (f \times g) = (a f) \times g$. -/
theorem leftMulLp_twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (a : A) (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    leftMulLp μG q a (twistedConvLpRight μG q f g) =
      twistedConvLpRight μG q (leftMulLp μG q a f) g := by
  rw [twistedConvLpRight_def, twistedConvLpRight_def]
  rw [← (leftMulLp μG q a).integral_comp_comm
    (integrable_rightMul_twistedRightTranslateLp μG hq f g)]
  congr 1; ext1 r
  rw [← rightMulLp_leftMulLp, leftMulLp_twistedRightTranslateLp]

/-- Right multiplication on the right factor commutes with `twistedConvLpRight`:
$(f \times g) a = f \times (g a)$. -/
theorem rightMulLp_twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (a : A) (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    rightMulLp μG q a (twistedConvLpRight μG q f g) =
      twistedConvLpRight μG q f (rightMulLp μG 1 a g) := by
  rw [twistedConvLpRight_def, twistedConvLpRight_def]
  rw [← (rightMulLp μG q a).integral_comp_comm
    (integrable_rightMul_twistedRightTranslateLp μG hq f g)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rightMulLp μG 1 a g] with r hr
  rw [hr]
  apply Lp.ext
  filter_upwards [coeFn_rightMulLp μG q a (rightMulLp μG q (g r) _),
    coeFn_rightMulLp μG q (g r * a) _, coeFn_rightMulLp μG q (g r) _] with z h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

/-- **Key Weyl multiplier commutation**: every Weyl multiplier
$T : L^1(G \times \widehat{G}; A) \to L^q(G \times \widehat{G}; A)$ ($1 \le q < \infty$) satisfies
$T(f \times g) = (T f) \times g$ for all $f, g \in L^1(G \times \widehat{G}; A)$. -/
theorem isWeylMultiplier_map_twistedConvRight (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG)}
    (hT : IsWeylMultiplier μG q T)
    (f g : Lp A 1 (phaseMeasure μG)) :
    T (twistedConvLpRight μG 1 f g) = twistedConvLpRight μG q (T f) g := by
  rw [isWeylMultiplier_iff] at hT
  rw [twistedConvLpRight_def, twistedConvLpRight_def]
  rw [← T.integral_comp_comm
    (integrable_rightMul_twistedRightTranslateLp μG (by simp) f g)]
  congr 1; ext1 p
  rw [hT.2 (g p), hT.1 p f]

/-! ### Section 4: A.e. Pointwise Representation, Associativity, and Elementary Tensors -/

private lemma measurePreserving_shear_right (μG : Measure G) [μG.IsHaarMeasure] :
    MeasurePreserving
      (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        (pair.1 * pair.2⁻¹, pair.2))
      ((phaseMeasure μG).prod (phaseMeasure μG))
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
  have hmeas : Measurable (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
      (pair.1 * pair.2⁻¹, pair.2)) :=
    (measurable_fst.mul measurable_snd.inv).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm hs,
    Measure.prod_apply_symm (hmeas hs)]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun pair ↦ (pair.1 * pair.2⁻¹, pair.2)) ⁻¹' s) =
      (· * y⁻¹) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply (measurable_mul_const y⁻¹) (hs.preimage measurable_prodMk_right),
    (measurePreserving_mul_right (phaseMeasure μG) y⁻¹).map_eq]

private lemma integrableOn_of_memLp_finite {E : Type*} [NormedAddCommGroup E]
    (μG : Measure G) [μG.IsHaarMeasure] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : G × PontryaginDual G → E} (hf : MemLp f q (phaseMeasure μG))
    {s : Set (G × PontryaginDual G)} (hμs : phaseMeasure μG s < ∞) :
    IntegrableOn f s (phaseMeasure μG) := by
  have : IsFiniteMeasure ((phaseMeasure μG).restrict s) := ⟨by simp [hμs]⟩
  exact (hf.restrict s).integrable (Fact.out : 1 ≤ q)

private lemma setIntegral_norm_le_of_memLp {E : Type*} [NormedAddCommGroup E]
    (μG : Measure G) [μG.IsHaarMeasure] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : G × PontryaginDual G → E} (hf : MemLp f q (phaseMeasure μG))
    {s : Set (G × PontryaginDual G)} (hμs : phaseMeasure μG s < ∞) :
    ∫ z in s, ‖f z‖ ∂phaseMeasure μG ≤
      (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * (eLpNorm f q (phaseMeasure μG)).toReal := by
  have h1 : eLpNorm f 1 ((phaseMeasure μG).restrict s) ≤
      eLpNorm f q ((phaseMeasure μG).restrict s) *
        ((phaseMeasure μG).restrict s Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (Fact.out : 1 ≤ q) zero_lt_one
  have h2 : eLpNorm f q ((phaseMeasure μG).restrict s) ≤ eLpNorm f q (phaseMeasure μG) :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  have h3 : (phaseMeasure μG).restrict s Set.univ = phaseMeasure μG s := by simp
  have h1_eq : (eLpNorm f 1 ((phaseMeasure μG).restrict s)).toReal =
      ∫ z in s, ‖f z‖ ∂phaseMeasure μG := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf := hf.aestronglyMeasurable.restrict),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        (hf.aestronglyMeasurable.restrict.norm)]
    congr 1; refine lintegral_congr fun z ↦ by simp
  rw [← h1_eq]
  have hbound : eLpNorm f 1 ((phaseMeasure μG).restrict s) ≤
      eLpNorm f q (phaseMeasure μG) * (phaseMeasure μG s) ^ (1 - q.toReal⁻¹) := by
    refine h1.trans ?_
    rw [h3, ENNReal.toReal_one, div_one, one_div]
    exact mul_le_mul_of_nonneg_right h2 bot_le
  have hne : eLpNorm f q (phaseMeasure μG) * (phaseMeasure μG s) ^ (1 - q.toReal⁻¹) ≠ ∞ := by
    refine ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      rcases eq_or_ne q ∞ with rfl | hqt
      · simp
      · have : 1 ≤ q.toReal := ENNReal.toReal_mono hqt hq1
        have : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
        linarith) hμs.ne
  calc (eLpNorm f 1 ((phaseMeasure μG).restrict s)).toReal
      ≤ (eLpNorm f q (phaseMeasure μG) * (phaseMeasure μG s) ^ (1 - q.toReal⁻¹)).toReal :=
        ENNReal.toReal_mono hne hbound
    _ = (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) *
          (eLpNorm f q (phaseMeasure μG)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm]

/-- Set-integral evaluation as a continuous linear map $L^q(G \times \widehat{G}; E) \to E$
for any measurable set $s$ of finite measure ($1 \le q \le \infty$). -/
private def setIntegralLpCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {s : Set (G × PontryaginDual G)} (hs : MeasurableSet s) (hμs : phaseMeasure μG s < ∞) :
    Lp E q (phaseMeasure μG) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z in s, f z ∂phaseMeasure μG
      map_add' := fun f g ↦ by
        rw [← integral_add (integrableOn_of_memLp_finite μG (Lp.memLp f) hμs)
          (integrableOn_of_memLp_finite μG (Lp.memLp g) hμs)]
        refine setIntegral_congr_ae hs ?_
        filter_upwards [Lp.coeFn_add f g] with z hz _
        rw [hz, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine setIntegral_congr_ae hs ?_
        filter_upwards [Lp.coeFn_smul c f] with z hz _
        rw [hz, Pi.smul_apply] }
    ((phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹))
    (fun f ↦ by
      calc ‖∫ z in s, f z ∂phaseMeasure μG‖
          ≤ ∫ z in s, ‖f z‖ ∂phaseMeasure μG := norm_integral_le_integral_norm _
        _ ≤ (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * ‖f‖ := by
            simpa only [Lp.norm_def] using setIntegral_norm_le_of_memLp μG (Lp.memLp f) hμs)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma memLp_leftMul_twistedLeftTranslate (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {f : G × PontryaginDual G → A} (hf : MemLp f q (phaseMeasure μG))
    (a : A) (p : G × PontryaginDual G) :
    MemLp (fun z ↦ a * twistedLeftTranslate p f z) q (phaseMeasure μG) := by
  have htr := memLp_twistedLeftTranslate μG hf p
  have hmeas : AEStronglyMeasurable (fun z ↦ a * twistedLeftTranslate p f z) (phaseMeasure μG) :=
    (continuous_const.mul continuous_id).comp_aestronglyMeasurable htr.aestronglyMeasurable
  rw [memLp_iff]
  calc eLpNorm (fun z ↦ a * twistedLeftTranslate p f z) q (phaseMeasure μG)
      ≤ eLpNorm ((‖a‖ : ℝ) • twistedLeftTranslate p f) q (phaseMeasure μG) := by
        refine eLpNorm_mono hmeas fun z ↦ ?_
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_mul_le _ _
    _ = ENNReal.ofReal ‖a‖ * eLpNorm (twistedLeftTranslate p f) q (phaseMeasure μG) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htr.eLpNorm_lt_top

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
private lemma memLp_twistedRightTranslate_rightMul (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {f : G × PontryaginDual G → A} (hf : MemLp f q (phaseMeasure μG))
    (a : A) (p : G × PontryaginDual G) :
    MemLp (fun z ↦ twistedRightTranslate p f z * a) q (phaseMeasure μG) := by
  have htr := memLp_twistedRightTranslate μG hf p
  have hmeas : AEStronglyMeasurable (fun z ↦ twistedRightTranslate p f z * a) (phaseMeasure μG) :=
    (continuous_id.mul continuous_const).comp_aestronglyMeasurable htr.aestronglyMeasurable
  rw [memLp_iff]
  calc eLpNorm (fun z ↦ twistedRightTranslate p f z * a) q (phaseMeasure μG)
      ≤ eLpNorm ((‖a‖ : ℝ) • twistedRightTranslate p f) q (phaseMeasure μG) := by
        refine eLpNorm_mono hmeas fun z ↦ ?_
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
        exact norm_mul_le _ _
    _ = ENNReal.ofReal ‖a‖ * eLpNorm (twistedRightTranslate p f) q (phaseMeasure μG) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htr.eLpNorm_lt_top

/-- Almost-everywhere pointwise representation of `twistedConvLpLeft`:
`(twistedConvLpLeft μG q f g) p =ᵐ twistedConv μG f g p`. -/
theorem coeFn_twistedConvLpLeft (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp A q (phaseMeasure μG)) :
    (twistedConvLpLeft μG q f g : G × PontryaginDual G → A) =ᵐ[phaseMeasure μG]
      twistedConv μG f g := by
  have hmeas_prod : AEStronglyMeasurable
      (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        f pair.2 * twistedLeftTranslate pair.2 (⇑g) pair.1)
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
    have hf_m : AEStronglyMeasurable
        (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ f pair.2)
        ((phaseMeasure μG).prod (phaseMeasure μG)) :=
      (Lp.aestronglyMeasurable f).comp_snd
    have hg_m : AEStronglyMeasurable
        (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ g (pair.1 * pair.2⁻¹))
        ((phaseMeasure μG).prod (phaseMeasure μG)) :=
      ((Lp.aestronglyMeasurable g).comp_fst).comp_measurePreserving
        (measurePreserving_shear_right μG)
    have hph : Continuous (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        ((pair.1.2 * pair.2.2⁻¹) pair.2.1 : ℂ)) :=
      continuous_char_eval.comp
        (((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd).inv).prodMk
          (continuous_fst.comp continuous_snd))
    have heq : (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
          f pair.2 * twistedLeftTranslate pair.2 (⇑g) pair.1) =
        fun pair ↦ f pair.2 * (((pair.1.2 * pair.2.2⁻¹) pair.2.1 : ℂ) • g (pair.1 * pair.2⁻¹)) := by
      ext pair; rw [twistedLeftTranslate_apply]
    rw [heq]
    exact hf_m.mul (hph.aestronglyMeasurable.smul hg_m)
  have hint_prod_on : ∀ {s : Set (G × PontryaginDual G)}, MeasurableSet s →
      phaseMeasure μG s < ∞ →
      Integrable (Function.uncurry fun z p ↦ f p * twistedLeftTranslate p (⇑g) z)
        (((phaseMeasure μG).restrict s).prod (phaseMeasure μG)) := by
    intro s hs hμs
    have hms : AEStronglyMeasurable
        (Function.uncurry fun z p ↦ f p * twistedLeftTranslate p (⇑g) z)
        (((phaseMeasure μG).restrict s).prod (phaseMeasure μG)) :=
      hmeas_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    rw [integrable_prod_iff' hms]
    refine ⟨.of_forall fun p ↦
      integrableOn_of_memLp_finite μG (memLp_leftMul_twistedLeftTranslate μG (Lp.memLp g) (f p) p)
        hμs, ?_⟩
    refine Integrable.mono'
      ((L1.integrable_coeFn f).norm.const_mul
        ((phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * ‖g‖))
      (hms.norm.comp_measurePreserving
        (Measure.measurePreserving_swap (μ := phaseMeasure μG)
          (ν := (phaseMeasure μG).restrict s))).integral_prod_right'
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg hs fun _ _ ↦ norm_nonneg _)]
    have h1 := setIntegral_norm_le_of_memLp μG
      (memLp_leftMul_twistedLeftTranslate μG (Lp.memLp g) (f p) p) hμs
    have h2 : eLpNorm (fun z ↦ f p * twistedLeftTranslate p (⇑g) z) q (phaseMeasure μG) ≤
        ENNReal.ofReal ‖f p‖ * eLpNorm (⇑g) q (phaseMeasure μG) := by
      have h3 : eLpNorm (fun z ↦ f p * twistedLeftTranslate p (⇑g) z) q (phaseMeasure μG) ≤
          eLpNorm ((‖f p‖ : ℝ) • twistedLeftTranslate p (⇑g)) q (phaseMeasure μG) := by
        refine eLpNorm_mono
          (memLp_leftMul_twistedLeftTranslate μG (Lp.memLp g) (f p) p).aestronglyMeasurable
          fun z ↦ ?_
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_mul_le _ _
      refine h3.trans ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
      have htr : eLpNorm (twistedLeftTranslate p (⇑g)) q (phaseMeasure μG) =
          eLpNorm (⇑g) q (phaseMeasure μG) := by
        rw [← eLpNorm_congr_ae (coeFn_twistedLeftTranslateLp μG q p g)]
        have := LinearIsometryEquiv.norm_map (twistedLeftTranslateLp μG q p) g
        rw [Lp.norm_def, Lp.norm_def] at this
        exact (ENNReal.toReal_eq_toReal_iff' (Lp.memLp _).eLpNorm_lt_top.ne
          (Lp.memLp g).eLpNorm_lt_top.ne).mp this
      rw [htr]
    have h2r : (eLpNorm (fun z ↦ f p * twistedLeftTranslate p (⇑g) z) q (phaseMeasure μG)).toReal ≤
        ‖f p‖ * ‖g‖ := by
      rw [Lp.norm_def]
      calc (eLpNorm (fun z ↦ f p * twistedLeftTranslate p (⇑g) z) q (phaseMeasure μG)).toReal
          ≤ (ENNReal.ofReal ‖f p‖ * eLpNorm (⇑g) q (phaseMeasure μG)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_lt_top.ne) h2
        _ = ‖f p‖ * (eLpNorm (⇑g) q (phaseMeasure μG)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    calc ∫ z in s, ‖f p * twistedLeftTranslate p (⇑g) z‖ ∂phaseMeasure μG
        ≤ (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * (‖f p‖ * ‖g‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2r (by positivity))
      _ = (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * ‖g‖ * ‖f p‖ := by ring
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (μ := phaseMeasure μG)
    (fun s _ hμs ↦ integrableOn_of_memLp_finite μG (Lp.memLp _) hμs)
    (fun s hs hμs ↦ by
      have heq : twistedConv μG (⇑f) (⇑g) =
          fun z ↦ ∫ p, f p * twistedLeftTranslate p (⇑g) z ∂phaseMeasure μG := by
        ext z; exact twistedConv_eq_left μG f g z
      rw [heq]
      exact (hint_prod_on hs hμs).integral_prod_left)
    ?_
  intro s hs hμs
  have h1 : ∫ z in s, (twistedConvLpLeft μG q f g) z ∂phaseMeasure μG =
      setIntegralLpCLM μG q hs hμs (twistedConvLpLeft μG q f g) := rfl
  rw [h1, twistedConvLpLeft_def,
    ← (setIntegralLpCLM μG q hs hμs).integral_comp_comm
      (integrable_leftMul_twistedLeftTranslateLp μG hq f g)]
  have hstep : (fun p ↦ setIntegralLpCLM μG q hs hμs
        (leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g))) =
      fun p ↦ ∫ z in s, f p * twistedLeftTranslate p (⇑g) z ∂phaseMeasure μG := by
    ext p
    refine setIntegral_congr_ae hs ?_
    filter_upwards [coeFn_leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p g),
      coeFn_twistedLeftTranslateLp μG q p g] with z hz1 hz2 _
    rw [hz1, hz2]
  rw [hstep, ← integral_integral_swap (hint_prod_on hs hμs)]
  congr 1; ext z
  exact (twistedConv_eq_left μG f g z).symm

/-- Almost-everywhere pointwise representation of `twistedConvLpRight`:
`(twistedConvLpRight μG q f g) p =ᵐ twistedConv μG f g p`. -/
theorem coeFn_twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A q (phaseMeasure μG)) (g : Lp A 1 (phaseMeasure μG)) :
    (twistedConvLpRight μG q f g : G × PontryaginDual G → A) =ᵐ[phaseMeasure μG]
      twistedConv μG f g := by
  have hmeas_prod : AEStronglyMeasurable
      (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        twistedRightTranslate pair.2 (⇑f) pair.1 * g pair.2)
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
    have hg_m : AEStronglyMeasurable
        (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ g pair.2)
        ((phaseMeasure μG).prod (phaseMeasure μG)) :=
      (Lp.aestronglyMeasurable g).comp_snd
    have hf_m : AEStronglyMeasurable
        (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ f (pair.1 * pair.2⁻¹))
        ((phaseMeasure μG).prod (phaseMeasure μG)) :=
      ((Lp.aestronglyMeasurable f).comp_fst).comp_measurePreserving
        (measurePreserving_shear_right μG)
    have hph : Continuous (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        (pair.2.2 (pair.1.1 * pair.2.1⁻¹) : ℂ)) :=
      continuous_char_eval.comp
        ((continuous_snd.comp continuous_snd).prodMk
          ((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd).inv))
    have heq : (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
          twistedRightTranslate pair.2 (⇑f) pair.1 * g pair.2) =
        fun pair ↦ ((pair.2.2 (pair.1.1 * pair.2.1⁻¹) : ℂ) • f (pair.1 * pair.2⁻¹)) * g pair.2 := by
      ext pair; rw [twistedRightTranslate_apply]
    rw [heq]
    exact (hph.aestronglyMeasurable.smul hf_m).mul hg_m
  have hint_prod_on : ∀ {s : Set (G × PontryaginDual G)}, MeasurableSet s →
      phaseMeasure μG s < ∞ →
      Integrable (Function.uncurry fun z p ↦ twistedRightTranslate p (⇑f) z * g p)
        (((phaseMeasure μG).restrict s).prod (phaseMeasure μG)) := by
    intro s hs hμs
    have hms : AEStronglyMeasurable
        (Function.uncurry fun z p ↦ twistedRightTranslate p (⇑f) z * g p)
        (((phaseMeasure μG).restrict s).prod (phaseMeasure μG)) :=
      hmeas_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    rw [integrable_prod_iff' hms]
    refine ⟨.of_forall fun p ↦
      integrableOn_of_memLp_finite μG
        (memLp_twistedRightTranslate_rightMul μG (Lp.memLp f) (g p) p) hμs, ?_⟩
    refine Integrable.mono'
      ((L1.integrable_coeFn g).norm.const_mul
        ((phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * ‖f‖))
      (hms.norm.comp_measurePreserving
        (Measure.measurePreserving_swap (μ := phaseMeasure μG)
          (ν := (phaseMeasure μG).restrict s))).integral_prod_right'
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg hs fun _ _ ↦ norm_nonneg _)]
    have h1 := setIntegral_norm_le_of_memLp μG
      (memLp_twistedRightTranslate_rightMul μG (Lp.memLp f) (g p) p) hμs
    have h2 : eLpNorm (fun z ↦ twistedRightTranslate p (⇑f) z * g p) q (phaseMeasure μG) ≤
        ENNReal.ofReal ‖g p‖ * eLpNorm (⇑f) q (phaseMeasure μG) := by
      have h3 : eLpNorm (fun z ↦ twistedRightTranslate p (⇑f) z * g p) q (phaseMeasure μG) ≤
          eLpNorm ((‖g p‖ : ℝ) • twistedRightTranslate p (⇑f)) q (phaseMeasure μG) := by
        refine eLpNorm_mono
          (memLp_twistedRightTranslate_rightMul μG (Lp.memLp f) (g p) p).aestronglyMeasurable
          fun z ↦ ?_
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
        exact norm_mul_le _ _
      refine h3.trans ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
      have htr : eLpNorm (twistedRightTranslate p (⇑f)) q (phaseMeasure μG) =
          eLpNorm (⇑f) q (phaseMeasure μG) := by
        rw [← eLpNorm_congr_ae (coeFn_twistedRightTranslateLp μG q p f)]
        have := LinearIsometryEquiv.norm_map (twistedRightTranslateLp μG q p) f
        rw [Lp.norm_def, Lp.norm_def] at this
        exact (ENNReal.toReal_eq_toReal_iff' (Lp.memLp _).eLpNorm_lt_top.ne
          (Lp.memLp f).eLpNorm_lt_top.ne).mp this
      rw [htr]
    have h2r : (eLpNorm (fun z ↦ twistedRightTranslate p (⇑f) z * g p) q (phaseMeasure μG)).toReal ≤
        ‖g p‖ * ‖f‖ := by
      rw [Lp.norm_def]
      calc (eLpNorm (fun z ↦ twistedRightTranslate p (⇑f) z * g p) q (phaseMeasure μG)).toReal
          ≤ (ENNReal.ofReal ‖g p‖ * eLpNorm (⇑f) q (phaseMeasure μG)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) h2
        _ = ‖g p‖ * (eLpNorm (⇑f) q (phaseMeasure μG)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    calc ∫ z in s, ‖twistedRightTranslate p (⇑f) z * g p‖ ∂phaseMeasure μG
        ≤ (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * (‖g p‖ * ‖f‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2r (by positivity))
      _ = (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * ‖f‖ * ‖g p‖ := by ring
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (μ := phaseMeasure μG)
    (fun s _ hμs ↦ integrableOn_of_memLp_finite μG (Lp.memLp _) hμs)
    (fun s hs hμs ↦ (hint_prod_on hs hμs).integral_prod_left)
    ?_
  intro s hs hμs
  have h1 : ∫ z in s, (twistedConvLpRight μG q f g) z ∂phaseMeasure μG =
      setIntegralLpCLM μG q hs hμs (twistedConvLpRight μG q f g) := rfl
  rw [h1, twistedConvLpRight_def,
    ← (setIntegralLpCLM μG q hs hμs).integral_comp_comm
      (integrable_rightMul_twistedRightTranslateLp μG hq f g)]
  have hstep : (fun p ↦ setIntegralLpCLM μG q hs hμs
        (rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f))) =
      fun p ↦ ∫ z in s, twistedRightTranslate p (⇑f) z * g p ∂phaseMeasure μG := by
    ext p
    refine setIntegral_congr_ae hs ?_
    filter_upwards [coeFn_rightMulLp μG q (g p) (twistedRightTranslateLp μG q p f),
      coeFn_twistedRightTranslateLp μG q p f] with z hz1 hz2 _
    rw [hz1, hz2]
  rw [hstep, ← integral_integral_swap (hint_prod_on hs hμs)]
  rfl

/-- On $L^1 \times L^1$, the left and right Bochner-integral twisted convolutions agree. -/
theorem twistedConvLpLeft_eq_twistedConvLpRight (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLpLeft μG 1 f g = twistedConvLpRight μG 1 f g := by
  apply Lp.ext
  exact (coeFn_twistedConvLpLeft μG (by simp) f g).trans
    (coeFn_twistedConvLpRight μG (by simp) f g).symm

/-- Canonical twisted convolution $f \times g$ on $L^1(G \times \widehat{G}; A)$. -/
def twistedConvLp (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) : Lp A 1 (phaseMeasure μG) :=
  twistedConvLpLeft μG 1 f g

omit [CompleteSpace A] in
/-- Definitional unfolding of `twistedConvLp`. -/
lemma twistedConvLp_def (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLp μG f g = twistedConvLpLeft μG 1 f g := by rfl

/-- `twistedConvLp` agrees with `twistedConvLpRight μG 1`. -/
theorem twistedConvLp_eq_right (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp A 1 (phaseMeasure μG)) :
    twistedConvLp μG f g = twistedConvLpRight μG 1 f g :=
  twistedConvLpLeft_eq_twistedConvLpRight μG f g

/-- Every Weyl multiplier satisfies $T(f \times g) = (T f) \times g$. -/
theorem isWeylMultiplier_map_twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG)}
    (hT : IsWeylMultiplier μG q T)
    (f g : Lp A 1 (phaseMeasure μG)) :
    T (twistedConvLp μG f g) = twistedConvLpRight μG q (T f) g := by
  rw [twistedConvLp_eq_right]
  exact isWeylMultiplier_map_twistedConvRight μG hT f g

/-- Associativity of twisted convolution on $L^1 \times L^1 \times L^q \to L^q$:
$(f \times g) \times h = f \times (g \times h)$. -/
theorem twistedConvLpLeft_assoc (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f g : Lp A 1 (phaseMeasure μG)) (h : Lp A q (phaseMeasure μG)) :
    twistedConvLpLeft μG q (twistedConvLp μG f g) h =
      twistedConvLpLeft μG q f (twistedConvLpLeft μG q g h) := by
  have h1 : twistedConvLpLeft μG q f (twistedConvLpLeft μG q g h) =
      ∫ p, ∫ r, leftMulLp μG q (f p * twistedLeftTranslate p (⇑g) r)
        (twistedLeftTranslateLp μG q r h) ∂phaseMeasure μG ∂phaseMeasure μG := by
    rw [twistedConvLpLeft_def]
    congr 1; ext1 p
    rw [twistedConvLpLeft_def]
    have hcomm := ((leftMulLp μG q (f p)).comp
      (twistedLeftTranslateLp μG q p).toLinearIsometry.toContinuousLinearMap).integral_comp_comm
      (integrable_leftMul_twistedLeftTranslateLp μG hq g h)
    change ((leftMulLp μG q (f p)).comp
      (twistedLeftTranslateLp μG q p).toLinearIsometry.toContinuousLinearMap) _ = _
    rw [← hcomm]
    let hequiv : G × PontryaginDual G ≃ᵐ G × PontryaginDual G := MeasurableEquiv.mulLeft p⁻¹
    have hmp_e : MeasurePreserving hequiv (phaseMeasure μG) (phaseMeasure μG) :=
      measurePreserving_mul_left (phaseMeasure μG) p⁻¹
    rw [← hmp_e.integral_comp']
    congr 1; ext1 r
    have hr_eq : hequiv r = p⁻¹ * r := rfl
    rw [hr_eq]
    change leftMulLp μG q (f p) (twistedLeftTranslateLp μG q p
        (leftMulLp μG q (g (p⁻¹ * r)) (twistedLeftTranslateLp μG q (p⁻¹ * r) h))) = _
    rw [← leftMulLp_twistedLeftTranslateLp, twistedLeftTranslateLp_comp, map_smul, map_smul]
    have hmul : p * (p⁻¹ * r) = r := mul_inv_cancel_left p r
    have hinv : p⁻¹ * r = r * p⁻¹ := mul_comm _ _
    have hph : ((p⁻¹ * r).2 p.1 : ℂ) = ((r.2 * p.2⁻¹) p.1 : ℂ) := by
      rw [Prod.snd_mul, Prod.snd_inv, mul_comm]
    rw [hmul, hph, hinv, ← leftMulLp_mul, twistedLeftTranslate_apply]
    have hsc : (((r.2 * p.2⁻¹) p.1 : ℂ) • leftMulLp μG q (f p * g (r * p⁻¹)))
        (twistedLeftTranslateLp μG q r h) =
        leftMulLp μG q (f p * (((r.2 * p.2⁻¹) p.1 : ℂ) • g (r * p⁻¹)))
          (twistedLeftTranslateLp μG q r h) := by
      rw [mul_smul_comm]
      exact (congr_fun (congr_arg DFunLike.coe
        (map_smul (leftMulLpBilin μG q) ((r.2 * p.2⁻¹) p.1 : ℂ) (f p * g (r * p⁻¹)))) _).symm
    exact hsc
  rw [h1]
  have hmeas_a : AEStronglyMeasurable
      (Function.uncurry fun p r ↦ f p * twistedLeftTranslate p (⇑g) r)
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
    have hf_m := (Lp.aestronglyMeasurable f).comp_fst (ν := phaseMeasure μG)
    have hmp : MeasurePreserving
        (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
          (pair.1, pair.2 * pair.1⁻¹))
        ((phaseMeasure μG).prod (phaseMeasure μG))
        ((phaseMeasure μG).prod (phaseMeasure μG)) :=
      (Measure.measurePreserving_swap (μ := phaseMeasure μG) (ν := phaseMeasure μG)).comp
        ((measurePreserving_shear_right μG).comp
          (Measure.measurePreserving_swap (μ := phaseMeasure μG) (ν := phaseMeasure μG)))
    have hg_m := ((Lp.aestronglyMeasurable g).comp_snd (μ := phaseMeasure μG))
      |>.comp_measurePreserving hmp
    have hph : Continuous (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        ((pair.2.2 * pair.1.2⁻¹) pair.1.1 : ℂ)) :=
      continuous_char_eval.comp
        (((continuous_snd.comp continuous_snd).mul (continuous_snd.comp continuous_fst).inv).prodMk
          (continuous_fst.comp continuous_fst))
    have heq : (Function.uncurry fun p r ↦ f p * twistedLeftTranslate p (⇑g) r) =
        fun pair ↦ f pair.1 * (((pair.2.2 * pair.1.2⁻¹) pair.1.1 : ℂ) • g (pair.2 * pair.1⁻¹)) := by
      ext pair; rw [Function.uncurry, twistedLeftTranslate_apply]
    rw [heq]
    exact hf_m.mul (hph.aestronglyMeasurable.smul hg_m)
  have hint_slice : ∀ p, Integrable (fun r ↦ twistedLeftTranslate p (⇑g) r) (phaseMeasure μG) :=
    fun p ↦ memLp_one_iff_integrable.mp (memLp_twistedLeftTranslate μG (Lp.memLp g) p)
  have hnorm_slice : ∀ p, ∫ r, ‖twistedLeftTranslate p (⇑g) r‖ ∂phaseMeasure μG = ‖g‖ := fun p ↦ by
    rw [← LinearIsometryEquiv.norm_map (twistedLeftTranslateLp μG 1 p) g, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p g] with r hr
    rw [hr]
  have hint_prod_A : Integrable
      (Function.uncurry fun p r ↦ f p * twistedLeftTranslate p (⇑g) r)
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
    rw [integrable_prod_iff hmeas_a]
    refine ⟨.of_forall fun p ↦ ?_, ?_⟩
    · exact memLp_one_iff_integrable.mp
        (memLp_leftMul_twistedLeftTranslate μG (Lp.memLp g) (f p) p)
    · refine Integrable.mono' ((L1.integrable_coeFn f).norm.mul_const ‖g‖)
        hmeas_a.norm.integral_prod_right' (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ r, ‖f p * twistedLeftTranslate p (⇑g) r‖ ∂phaseMeasure μG
          ≤ ∫ r, ‖f p‖ * ‖twistedLeftTranslate p (⇑g) r‖ ∂phaseMeasure μG :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((hint_slice p).norm.const_mul _) (.of_forall fun r ↦ norm_mul_le _ _)
        _ = ‖f p‖ * ‖g‖ := by rw [integral_const_mul, hnorm_slice p]
  have hint_prod : Integrable
      (Function.uncurry fun p r ↦
        leftMulLp μG q (f p * twistedLeftTranslate p (⇑g) r)
          (twistedLeftTranslateLp μG q r h))
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun p r ↦
          leftMulLp μG q (f p * twistedLeftTranslate p (⇑g) r)
            (twistedLeftTranslateLp μG q r h))
        ((phaseMeasure μG).prod (phaseMeasure μG)) :=
      (((leftMulLpBilin μG q).continuous.comp continuous_fst).clm_apply continuous_snd)
        |>.comp_aestronglyMeasurable
          (hmeas_a.prodMk ((continuous_twistedLeftTranslateLp μG hq h).comp
            continuous_snd).aestronglyMeasurable)
    refine Integrable.mono' (hint_prod_A.norm.mul_const ‖h‖) hmeas (.of_forall fun pair ↦ ?_)
    calc ‖leftMulLp μG q (f pair.1 * twistedLeftTranslate pair.1 (⇑g) pair.2)
            (twistedLeftTranslateLp μG q pair.2 h)‖
        ≤ ‖f pair.1 * twistedLeftTranslate pair.1 (⇑g) pair.2‖ *
            ‖twistedLeftTranslateLp μG q pair.2 h‖ := norm_leftMulLp_le μG q _ _
      _ = ‖f pair.1 * twistedLeftTranslate pair.1 (⇑g) pair.2‖ * ‖h‖ := by
          rw [LinearIsometryEquiv.norm_map]
  rw [integral_integral_swap hint_prod, twistedConvLpLeft_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_twistedConvLpLeft μG (by simp) f g,
    (integrable_prod_iff' hmeas_a).mp hint_prod_A |>.1] with r hr hint_r
  rw [twistedConvLp_def, hr, twistedConv_eq_left μG f g r]
  exact (((ContinuousLinearMap.apply ℂ (Lp A q (phaseMeasure μG))
    (twistedLeftTranslateLp μG q r h)).comp (leftMulLpBilin μG q)).integral_comp_comm hint_r).symm

/-- Elementary-tensor factorization for twisted convolution:
$(\varphi \otimes a) \times (\psi \otimes b) = (\varphi \times \psi) \otimes (a b)$. -/
theorem twistedConvLpLeft_elemTensorLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (φ : Lp ℂ 1 (phaseMeasure μG)) (ψ : Lp ℂ q (phaseMeasure μG)) (a b : A) :
    twistedConvLpLeft μG q (elemTensorLp μG 1 φ a) (elemTensorLp μG q ψ b) =
      elemTensorLp μG q (twistedConvLpLeft μG q φ ψ) (a * b) := by
  let L : Lp ℂ q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
    LinearMap.mkContinuous
      { toFun := fun η ↦ elemTensorLp μG q η (a * b)
        map_add' := fun η₁ η₂ ↦ by
          apply Lp.ext
          filter_upwards [coeFn_elemTensorLp μG q (η₁ + η₂) (a * b),
            Lp.coeFn_add (elemTensorLp μG q η₁ (a * b)) (elemTensorLp μG q η₂ (a * b)),
            coeFn_elemTensorLp μG q η₁ (a * b), coeFn_elemTensorLp μG q η₂ (a * b),
            Lp.coeFn_add η₁ η₂] with z h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_smul]
        map_smul' := fun c η ↦ by
          apply Lp.ext
          filter_upwards [coeFn_elemTensorLp μG q (c • η) (a * b),
            Lp.coeFn_smul c (elemTensorLp μG q η (a * b)),
            coeFn_elemTensorLp μG q η (a * b), Lp.coeFn_smul c η] with z h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
            mul_smul] }
      ‖a * b‖ (fun η ↦ by
        change ‖elemTensorLp μG q η (a * b)‖ ≤ ‖a * b‖ * ‖η‖
        rw [norm_elemTensorLp, mul_comm])
  rw [twistedConvLpLeft_def, twistedConvLpLeft_def]
  change _ = L _
  rw [← L.integral_comp_comm (integrable_leftMul_twistedLeftTranslateLp μG hq φ ψ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_elemTensorLp μG 1 φ a] with p hp
  rw [hp]
  change leftMulLp μG q (φ p • a) (twistedLeftTranslateLp μG q p (elemTensorLp μG q ψ b)) =
    elemTensorLp μG q (leftMulLp μG q (φ p) (twistedLeftTranslateLp μG q p ψ)) (a * b)
  apply Lp.ext
  filter_upwards [coeFn_leftMulLp μG q (φ p • a)
      (twistedLeftTranslateLp μG q p (elemTensorLp μG q ψ b)),
    coeFn_twistedLeftTranslateLp μG q p (elemTensorLp μG q ψ b),
    (measurePreserving_mul_right (phaseMeasure μG) p⁻¹).quasiMeasurePreserving.ae
      (coeFn_elemTensorLp μG q ψ b),
    coeFn_elemTensorLp μG q (leftMulLp μG q (φ p) (twistedLeftTranslateLp μG q p ψ)) (a * b),
    coeFn_leftMulLp μG q (φ p) (twistedLeftTranslateLp μG q p ψ),
    coeFn_twistedLeftTranslateLp μG q p ψ] with z h1 h2 h3 h4 h5 h6
  rw [h1, h2, twistedLeftTranslate_apply, h3, h4, h5, h6, twistedLeftTranslate_apply,
    smul_eq_mul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

end LpTwistedConv

end Papers.arxiv_2410_09462

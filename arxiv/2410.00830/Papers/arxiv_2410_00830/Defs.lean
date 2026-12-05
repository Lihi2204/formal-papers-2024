module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV",
   arXiv:2410.00830, https://arxiv.org/abs/2410.00830v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import PaperLib.MeasureTheory.Function.BrezisLieb
public import PaperLib.MeasureTheory.Function.LorentzSpace

/-!
# Function Spaces and Riemann-Liouville Operators on Bochner-Lebesgue Spaces

Formalizes the definitions and function space carriers from Sections 1–3 of
Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

- Hölder conjugate $p' = p / (p - 1)$ (`holderConjugate`) and interval measure equivalences
  (`restrict_Ioo_eq_restrict_Icc`, `restrict_Ioc_eq_restrict_Icc`).
- **Definition 1**: Bochner-Lebesgue spaces $L^p(t_0, t_1; X)$ and norm $\|\cdot\|_{L^p(t_0,t_1;X)}$
  (`BochnerLpSpace`, `MemBochnerLp`, `bochnerLpNorm`).
- **Definition 2**: Bochner-Sobolev spaces $W^{n,p}(t_0, t_1; X)$ and norm
  $\|f\|_{W^{n,p}(t_0,t_1;X)} = \sum_{j=0}^n \|f^{(j)}\|_{L^p(t_0,t_1;X)}$
  (`HasWeakDerivOnInterval`, `HasWeakIteratedDeriv`, `weakIteratedDeriv`, `MemBochnerSobolev`,
  `bochnerSobolevNorm`).
- **Definition 3**: Riemann-Liouville fractional integral $J_{t_0,t}^\alpha f$
  (`rlFractionalIntegral`).
- **Definition 4**: Least integer $[\alpha]$ greater than $\alpha$
  (`leastIntGt`) and Riemann-Liouville fractional derivative $D_{t_0,t}^\alpha f$
  (`rlFractionalDeriv`, `HasRLFractionalDeriv`).
- **Definition 5**: Hölder spaces $H^{n,\gamma}([t_0, t_1]; X)$,
  seminorm $[\cdot]_{H^{0,\gamma}}$, $C^n$ norm, and $H^{n,\gamma}$ norm
  (`cZeroNorm`, `cnNorm`, `holderSeminorm`, `holderNorm`, `MemHolderSpace`).
- **Definition 6**: Interval average, mean oscillation, and
  $BMO(t_0, t_1; X)$ (`intervalAvg`, `intervalMeanOsc`, `bmoIntervalSeminorm`,
  `MemL1LocInterval`, `MemBMOInterval`).
- **Definition 7** and **Remark 3**: Karapetyants-Rubin space
  $K_\gamma(t_0, t_1; X)$ and intersection space $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$
  (`krNorm`, `MemKarapetyantsRubin`, `bmoKrNorm`, `MemBMOKR`).
- **Definition 8**: Critical space $BK_\gamma^{n,p}(t_0, t_1; X)$
  (`MemBochnerBK`, `bochnerBKNorm`).
- **Definition 9**: Distribution function $\lambda_f$ and weak Bochner-Lebesgue
  space $L_w^p(t_0, t_1; X)$ (`distFunc`, `weakLpQuasiNorm`, `MemWeakBochnerLp`).
- **Definition 10**: Riemann-Liouville fractional Bochner-Sobolev
  space $W_{RL}^{\alpha,1}(t_0, t_1; X)$ (`MemRLFractionalSobolev`, `rlFractionalSobolevNorm`).
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Hölder Conjugate Exponent $p' = p / (p - 1)$ -/

/-- The Hölder conjugate exponent $p' = p / (p - 1)$ for $p > 1$ (Section 1, line 78). -/
noncomputable def holderConjugate (p : ℝ) : ℝ := p / (p - 1)

theorem holderConjugate_def (p : ℝ) : holderConjugate p = p / (p - 1) := rfl

theorem holderConjugate_pos {p : ℝ} (hp : 1 < p) : 0 < holderConjugate p := by
  unfold holderConjugate
  positivity

theorem one_lt_holderConjugate {p : ℝ} (hp : 1 < p) : 1 < holderConjugate p := by
  unfold holderConjugate
  rw [one_lt_div (by linarith)]
  linarith

theorem holderConjugate_ne_zero {p : ℝ} (hp : 1 < p) : holderConjugate p ≠ 0 :=
  (holderConjugate_pos hp).ne'

theorem inv_add_inv_holderConjugate {p : ℝ} (hp : 1 < p) :
    p⁻¹ + (holderConjugate p)⁻¹ = 1 := by
  unfold holderConjugate
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [inv_div]
  field_simp
  ring

theorem holderConjugate_holderConjugate {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (holderConjugate p) := by
  rw [Real.holderConjugate_iff]
  exact ⟨hp, inv_add_inv_holderConjugate hp⟩

theorem holderConjugate_mul_sub_one {p α : ℝ} (hp : 1 < p) :
    holderConjugate p * (α - 1) + 1 = holderConjugate p * (α - 1 / p) := by
  unfold holderConjugate
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem holderConjugate_mul_sub_two {p α : ℝ} (hp : 1 < p) :
    holderConjugate p * (α - 2) + 1 = holderConjugate p * (α - 1 - 1 / p) := by
  unfold holderConjugate
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ## Measure Equivalence on $(t_0, t_1)$ and $[t_0, t_1]$ -/

/-- On $\mathbb{R}$ with Lebesgue measure, restricting to $(t_0, t_1)$ is identical to
restricting to $[t_0, t_1]$. -/
theorem restrict_Ioo_eq_restrict_Icc (t₀ t₁ : ℝ) :
    (volume.restrict (Ioo t₀ t₁) : Measure ℝ) = volume.restrict (Icc t₀ t₁) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

theorem restrict_Ioc_eq_restrict_Icc (t₀ t₁ : ℝ) :
    (volume.restrict (Ioc t₀ t₁) : Measure ℝ) = volume.restrict (Icc t₀ t₁) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc

/-! ## Definition 1: Bochner-Lebesgue Spaces $L^p(t_0, t_1; X)$ -/

variable (X) in
/-- The Bochner-Lebesgue space $L^p(t_0, t_1; X)$ realized as Mathlib's `Lp` space on
$[t_0, t_1]$ with Lebesgue measure (Definition 1, lines 80–85). -/
abbrev BochnerLpSpace (p : ℝ≥0∞) (t₀ t₁ : ℝ) : Type _ :=
  Lp X p (volume.restrict (Icc t₀ t₁))

/-- Membership predicate $f \in L^p(t_0, t_1; X)$ (Definition 1, lines 80–85). -/
def MemBochnerLp (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  MemLp f p (volume.restrict (Icc t₀ t₁))

@[simp]
theorem memBochnerLp_iff {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemBochnerLp p t₀ t₁ f ↔ MemLp f p (volume.restrict (Icc t₀ t₁)) :=
  Iff.rfl

theorem memBochnerLp_iff_Ioo {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemBochnerLp p t₀ t₁ f ↔ MemLp f p (volume.restrict (Ioo t₀ t₁)) := by
  rw [MemBochnerLp, restrict_Ioo_eq_restrict_Icc]

theorem MemBochnerLp.aestronglyMeasurable {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) :
    AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁)) :=
  MemLp.aestronglyMeasurable hf

theorem MemBochnerLp.integrableOn {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hp : 1 ≤ p) :
    IntegrableOn f (Icc t₀ t₁) volume :=
  MemLp.integrable hp hf

theorem MemBochnerLp.integrableOn_Ioo {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hp : 1 ≤ p) :
    IntegrableOn f (Ioo t₀ t₁) volume := by
  rw [IntegrableOn, restrict_Ioo_eq_restrict_Icc]
  exact MemLp.integrable hp hf

theorem MemBochnerLp.zero (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    MemBochnerLp p t₀ t₁ (0 : ℝ → X) :=
  MemLp.zero

theorem MemBochnerLp.add {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hg : MemBochnerLp p t₀ t₁ g) :
    MemBochnerLp p t₀ t₁ (f + g) :=
  MemLp.add hf hg

theorem MemBochnerLp.sub {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hg : MemBochnerLp p t₀ t₁ g) :
    MemBochnerLp p t₀ t₁ (f - g) :=
  MemLp.sub hf hg

theorem MemBochnerLp.neg {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) :
    MemBochnerLp p t₀ t₁ (-f) :=
  MemLp.neg hf

theorem MemBochnerLp.const_smul [NormedSpace ℝ X] {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (c : ℝ) :
    MemBochnerLp p t₀ t₁ (c • f) :=
  MemLp.const_smul hf c

theorem MemBochnerLp.congr_ae {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    MemBochnerLp p t₀ t₁ g :=
  hf.ae_eq hfg

/-- The real-valued Bochner-Lebesgue norm $\|f\|_{L^p(t_0, t_1; X)}$ (Definition 1, lines 82–83). -/
noncomputable def bochnerLpNorm (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  (eLpNorm f p (volume.restrict (Icc t₀ t₁))).toReal

theorem bochnerLpNorm_def (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    bochnerLpNorm p t₀ t₁ f = (eLpNorm f p (volume.restrict (Icc t₀ t₁))).toReal := rfl

theorem bochnerLpNorm_eq_Ioo (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    bochnerLpNorm p t₀ t₁ f = (eLpNorm f p (volume.restrict (Ioo t₀ t₁))).toReal := by
  rw [bochnerLpNorm, restrict_Ioo_eq_restrict_Icc]

theorem bochnerLpNorm_nonneg (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    0 ≤ bochnerLpNorm p t₀ t₁ f :=
  ENNReal.toReal_nonneg

@[simp]
theorem bochnerLpNorm_zero (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    bochnerLpNorm p t₀ t₁ (0 : ℝ → X) = 0 := by
  simp [bochnerLpNorm]

theorem bochnerLpNorm_neg (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    bochnerLpNorm p t₀ t₁ (-f) = bochnerLpNorm p t₀ t₁ f := by
  simp [bochnerLpNorm]

theorem bochnerLpNorm_congr_ae {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    bochnerLpNorm p t₀ t₁ f = bochnerLpNorm p t₀ t₁ g := by
  rw [bochnerLpNorm, bochnerLpNorm, eLpNorm_congr_ae hfg]

theorem bochnerLpNorm_const_smul [NormedSpace ℝ X] (p : ℝ≥0∞) (t₀ t₁ : ℝ) (c : ℝ) (f : ℝ → X) :
    bochnerLpNorm p t₀ t₁ (c • f) = |c| * bochnerLpNorm p t₀ t₁ f := by
  rw [bochnerLpNorm, bochnerLpNorm, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

theorem bochnerLpNorm_add_le {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hg : MemBochnerLp p t₀ t₁ g) (hp : 1 ≤ p) :
    bochnerLpNorm p t₀ t₁ (f + g) ≤ bochnerLpNorm p t₀ t₁ f + bochnerLpNorm p t₀ t₁ g := by
  rw [bochnerLpNorm, bochnerLpNorm, bochnerLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

/-- For $p \in (0, \infty)$ and $f \in L^p(t_0, t_1; X)$,
$\|f\|_{L^p(t_0, t_1; X)} = \left(\int_{t_0}^{t_1} \|f(s)\|_X^p \, ds\right)^{1/p}$
(Definition 1, line 82). -/
theorem bochnerLpNorm_ofReal_eq_integral_rpow {p : ℝ} (hp : 0 < p) {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f =
      (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hlp := lpNorm_eq_integral_norm_rpow_toReal hp0 hptop (MemLp.aestronglyMeasurable hf)
  rw [← toReal_eLpNorm] at hlp
  simpa [bochnerLpNorm, ENNReal.toReal_ofReal hp.le, one_div] using hlp

/-- For $p \in (0, \infty)$ and $f \in L^p(t_0, t_1; X)$,
$\|f\|_{L^p(t_0, t_1; X)}^p = \int_{t_0}^{t_1} \|f(s)\|_X^p \, ds$. -/
theorem bochnerLpNorm_ofReal_rpow_eq_integral {p : ℝ} (hp : 0 < p) {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f ^ p = ∫ s in Icc t₀ t₁, ‖f s‖ ^ p := by
  rw [bochnerLpNorm_ofReal_eq_integral_rpow hp hf,
    ← Real.rpow_mul (integral_nonneg fun x ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For $p = \infty$ and Bochner measurable $f$,
$\|f\|_{L^\infty(t_0, t_1; X)} = \mathrm{ess\,sup}_{s \in [t_0, t_1]} \|f(s)\|_X$
(Definition 1, line 83). -/
theorem bochnerLpNorm_top_eq {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    bochnerLpNorm ∞ t₀ t₁ f = (eLpNormEssSup f (volume.restrict (Icc t₀ t₁))).toReal := by
  rw [bochnerLpNorm, eLpNorm_exponent_top hf]

/-! ## Definition 2: Bochner-Sobolev Spaces $W^{n,p}(t_0, t_1; X)$ -/

section WeakDeriv

variable [NormedSpace ℝ X]

/-- Weak first derivative on $(t_0, t_1)$ in direction $1$, defined via
`TauCeti.HasWeakLineDerivOn` (Definition 2, lines 89–94). -/
def HasWeakDerivOnInterval (t₀ t₁ : ℝ) (u u' : ℝ → X) : Prop :=
  TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ u u' 1

@[simp]
theorem hasWeakDerivOnInterval_iff {t₀ t₁ : ℝ} {u u' : ℝ → X} :
    HasWeakDerivOnInterval t₀ t₁ u u' ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ u u' 1 :=
  Iff.rfl

theorem HasWeakDerivOnInterval.ae_eq_Ioo {t₀ t₁ : ℝ} {u u₁' u₂' : ℝ → X}
    (h₁ : HasWeakDerivOnInterval t₀ t₁ u u₁') (h₂ : HasWeakDerivOnInterval t₀ t₁ u u₂') :
    u₁' =ᵐ[volume.restrict (Ioo t₀ t₁)] u₂' :=
  TauCeti.HasWeakLineDerivOn.ae_eq h₁ h₂

theorem HasWeakDerivOnInterval.ae_eq {t₀ t₁ : ℝ} {u u₁' u₂' : ℝ → X}
    (h₁ : HasWeakDerivOnInterval t₀ t₁ u u₁') (h₂ : HasWeakDerivOnInterval t₀ t₁ u u₂') :
    u₁' =ᵐ[volume.restrict (Icc t₀ t₁)] u₂' := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact h₁.ae_eq_Ioo h₂

theorem HasWeakDerivOnInterval.congr_ae {t₀ t₁ : ℝ} {u₁ u₂ u₁' u₂' : ℝ → X}
    (h : HasWeakDerivOnInterval t₀ t₁ u₁ u₁')
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂)
    (hu' : u₁' =ᵐ[volume.restrict (Icc t₀ t₁)] u₂') :
    HasWeakDerivOnInterval t₀ t₁ u₂ u₂' := by
  have hu_ioo : u₁ =ᵐ[volume.restrict (Ioo t₀ t₁)] u₂ := by
    rwa [restrict_Ioo_eq_restrict_Icc]
  have hu'_ioo : u₁' =ᵐ[volume.restrict (Ioo t₀ t₁)] u₂' := by
    rwa [restrict_Ioo_eq_restrict_Icc]
  exact (TauCeti.HasWeakLineDerivOn.congr_ae h hu_ioo).congr_ae_deriv hu'_ioo

/-- Canonical choice of weak derivative on $(t_0, t_1)$, returning `0` when no weak derivative
exists. -/
noncomputable def weakDerivOnInterval (t₀ t₁ : ℝ) (u : ℝ → X) : ℝ → X := by
  classical
  exact if h : ∃ u' : ℝ → X, HasWeakDerivOnInterval t₀ t₁ u u' then Classical.choose h else 0

theorem HasWeakDerivOnInterval.hasWeakDerivOnInterval_weakDerivOnInterval
    {t₀ t₁ : ℝ} {u u' : ℝ → X} (h : HasWeakDerivOnInterval t₀ t₁ u u') :
    HasWeakDerivOnInterval t₀ t₁ u (weakDerivOnInterval t₀ t₁ u) := by
  classical
  unfold weakDerivOnInterval
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact (hex ⟨u', h⟩).elim

theorem HasWeakDerivOnInterval.weakDerivOnInterval_ae_eq
    {t₀ t₁ : ℝ} {u u' : ℝ → X} (h : HasWeakDerivOnInterval t₀ t₁ u u') :
    weakDerivOnInterval t₀ t₁ u =ᵐ[volume.restrict (Icc t₀ t₁)] u' :=
  (h.hasWeakDerivOnInterval_weakDerivOnInterval).ae_eq h

/-- Iterated weak derivative operator $f^{(j)}$ on $(t_0, t_1)$ (Definition 2, lines 89–94). -/
noncomputable def weakIteratedDeriv (t₀ t₁ : ℝ) : ℕ → (ℝ → X) → (ℝ → X)
  | 0, f => f
  | j + 1, f => weakDerivOnInterval t₀ t₁ (weakIteratedDeriv t₀ t₁ j f)

@[simp]
theorem weakIteratedDeriv_zero (t₀ t₁ : ℝ) (f : ℝ → X) :
    weakIteratedDeriv t₀ t₁ 0 f = f := rfl

theorem weakIteratedDeriv_succ (t₀ t₁ : ℝ) (j : ℕ) (f : ℝ → X) :
    weakIteratedDeriv t₀ t₁ (j + 1) f =
      weakDerivOnInterval t₀ t₁ (weakIteratedDeriv t₀ t₁ j f) := rfl

/-- Witness chain $D_0, D_1, \dots, D_n$ of weak derivatives of $f$ up to order $n$ on $(t_0, t_1)$
(Definition 2, lines 89–94). -/
def HasWeakIteratedDeriv (t₀ t₁ : ℝ) (n : ℕ) (f : ℝ → X) (D : ℕ → ℝ → X) : Prop :=
  D 0 = f ∧ ∀ j < n, HasWeakDerivOnInterval t₀ t₁ (D j) (D (j + 1))

theorem hasWeakIteratedDeriv_zero (t₀ t₁ : ℝ) (f : ℝ → X) :
    HasWeakIteratedDeriv t₀ t₁ 0 f (fun _ ↦ f) :=
  ⟨rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

theorem HasWeakIteratedDeriv.mono {t₀ t₁ : ℝ} {m n : ℕ} {f : ℝ → X} {D : ℕ → ℝ → X}
    (h : HasWeakIteratedDeriv t₀ t₁ n f D) (hmn : m ≤ n) :
    HasWeakIteratedDeriv t₀ t₁ m f D :=
  ⟨h.1, fun j hj ↦ h.2 j (lt_of_lt_of_le hj hmn)⟩

theorem HasWeakIteratedDeriv.weakIteratedDeriv_ae_eq {t₀ t₁ : ℝ} {n : ℕ} {f : ℝ → X}
    {D : ℕ → ℝ → X} (h : HasWeakIteratedDeriv t₀ t₁ n f D) :
    ∀ j ≤ n, weakIteratedDeriv t₀ t₁ j f =ᵐ[volume.restrict (Icc t₀ t₁)] D j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [weakIteratedDeriv_zero, h.1]
  | succ j ih =>
    intro hj
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    have h_ae_j : weakIteratedDeriv t₀ t₁ j f =ᵐ[volume.restrict (Icc t₀ t₁)] D j :=
      ih (Nat.le_of_lt hj_lt)
    have h_step : HasWeakDerivOnInterval t₀ t₁ (weakIteratedDeriv t₀ t₁ j f) (D (j + 1)) :=
      (h.2 j hj_lt).congr_ae h_ae_j.symm EventuallyEq.rfl
    exact h_step.weakDerivOnInterval_ae_eq

theorem HasWeakIteratedDeriv.ae_eq {t₀ t₁ : ℝ} {n : ℕ} {f : ℝ → X}
    {D₁ D₂ : ℕ → ℝ → X}
    (h₁ : HasWeakIteratedDeriv t₀ t₁ n f D₁) (h₂ : HasWeakIteratedDeriv t₀ t₁ n f D₂) :
    ∀ j ≤ n, D₁ j =ᵐ[volume.restrict (Icc t₀ t₁)] D₂ j :=
  fun j hj ↦ (h₁.weakIteratedDeriv_ae_eq j hj).symm.trans (h₂.weakIteratedDeriv_ae_eq j hj)

/-- Predicate that $g$ is an $n$-th weak derivative of $f$ on $(t_0, t_1)$. -/
def HasNthWeakDeriv (t₀ t₁ : ℝ) (n : ℕ) (f g : ℝ → X) : Prop :=
  ∃ D : ℕ → ℝ → X, HasWeakIteratedDeriv t₀ t₁ n f D ∧ D n = g

theorem HasNthWeakDeriv.weakIteratedDeriv_ae_eq {t₀ t₁ : ℝ} {n : ℕ} {f g : ℝ → X}
    (h : HasNthWeakDeriv t₀ t₁ n f g) :
    weakIteratedDeriv t₀ t₁ n f =ᵐ[volume.restrict (Icc t₀ t₁)] g := by
  rcases h with ⟨D, hD, rfl⟩
  exact hD.weakIteratedDeriv_ae_eq n le_rfl

/-- Membership in the Bochner-Sobolev space $W^{n,p}(t_0, t_1; X)$ (Definition 2, lines 89–94). -/
def MemBochnerSobolev (n : ℕ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  ∃ D : ℕ → ℝ → X, HasWeakIteratedDeriv t₀ t₁ n f D ∧ ∀ j ≤ n, MemBochnerLp p t₀ t₁ (D j)

/-- For $n = 0$, $W^{0,p}(t_0, t_1; X) = L^p(t_0, t_1; X)$ (Definition 2, line 93). -/
@[simp]
theorem memBochnerSobolev_zero_iff {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemBochnerSobolev 0 p t₀ t₁ f ↔ MemBochnerLp p t₀ t₁ f := by
  constructor
  · rintro ⟨D, hD, hLp⟩
    have h0 := hLp 0 le_rfl
    rwa [hD.1] at h0
  · intro hf
    exact ⟨fun _ ↦ f, hasWeakIteratedDeriv_zero t₀ t₁ f, fun _ _ ↦ hf⟩

/-- The Bochner-Sobolev norm
$\|f\|_{W^{n,p}(t_0, t_1; X)} = \sum_{j=0}^n \|f^{(j)}\|_{L^p(t_0, t_1; X)}$
(Definition 2, line 91). -/
noncomputable def bochnerSobolevNorm (n : ℕ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), bochnerLpNorm p t₀ t₁ (weakIteratedDeriv t₀ t₁ j f)

theorem bochnerSobolevNorm_def (n : ℕ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    bochnerSobolevNorm n p t₀ t₁ f =
      ∑ j ∈ Finset.range (n + 1), bochnerLpNorm p t₀ t₁ (weakIteratedDeriv t₀ t₁ j f) := rfl

@[simp]
theorem bochnerSobolevNorm_zero_order (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    bochnerSobolevNorm 0 p t₀ t₁ f = bochnerLpNorm p t₀ t₁ f := by
  simp [bochnerSobolevNorm]

theorem bochnerSobolevNorm_nonneg (n : ℕ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    0 ≤ bochnerSobolevNorm n p t₀ t₁ f :=
  Finset.sum_nonneg fun _ _ ↦ bochnerLpNorm_nonneg p t₀ t₁ _

theorem HasWeakIteratedDeriv.bochnerSobolevNorm_eq {t₀ t₁ : ℝ} {n : ℕ} {p : ℝ≥0∞}
    {f : ℝ → X} {D : ℕ → ℝ → X} (h : HasWeakIteratedDeriv t₀ t₁ n f D) :
    bochnerSobolevNorm n p t₀ t₁ f =
      ∑ j ∈ Finset.range (n + 1), bochnerLpNorm p t₀ t₁ (D j) := by
  unfold bochnerSobolevNorm
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  exact bochnerLpNorm_congr_ae (h.weakIteratedDeriv_ae_eq j hj)

/-! ## Definition 3: Riemann-Liouville Fractional Integral $J_{t_0, t}^\alpha f$ -/

/-- The Riemann-Liouville fractional integral of order $\alpha > 0$ at $t_0$:
$$J_{t_0, t}^\alpha f(t) := \frac{1}{\Gamma(\alpha)} \int_{t_0}^t (t - s)^{\alpha - 1} f(s) \, ds$$
(Definition 3, lines 98–103). -/
noncomputable def rlFractionalIntegral (α t₀ : ℝ) (f : ℝ → X) (t : ℝ) : X :=
  (Real.Gamma α)⁻¹ • ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • f s

theorem rlFractionalIntegral_def (α t₀ : ℝ) (f : ℝ → X) :
    rlFractionalIntegral α t₀ f =
      fun t ↦ (Real.Gamma α)⁻¹ • ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • f s := rfl

theorem rlFractionalIntegral_apply (α t₀ : ℝ) (f : ℝ → X) (t : ℝ) :
    rlFractionalIntegral α t₀ f t =
      (Real.Gamma α)⁻¹ • ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • f s := rfl

theorem rlFractionalIntegral_of_le (α : ℝ) {t₀ t : ℝ} (f : ℝ → X) (ht : t ≤ t₀) :
    rlFractionalIntegral α t₀ f t = 0 := by
  rw [rlFractionalIntegral_apply, Ioo_eq_empty (not_lt.mpr ht), Measure.restrict_empty,
    integral_zero_measure, smul_zero]

@[simp]
theorem rlFractionalIntegral_self (α t₀ : ℝ) (f : ℝ → X) :
    rlFractionalIntegral α t₀ f t₀ = 0 :=
  rlFractionalIntegral_of_le α f le_rfl

theorem rlFractionalIntegral_eq_intervalIntegral (α : ℝ) {t₀ t : ℝ} (f : ℝ → X) (ht : t₀ ≤ t) :
    rlFractionalIntegral α t₀ f t =
      (Real.Gamma α)⁻¹ • ∫ s in t₀..t, (t - s) ^ (α - 1) • f s := by
  rw [rlFractionalIntegral_apply, intervalIntegral.integral_of_le ht,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

@[simp]
theorem rlFractionalIntegral_zero (α t₀ : ℝ) :
    rlFractionalIntegral α t₀ (0 : ℝ → X) = 0 := by
  ext t
  simp [rlFractionalIntegral_apply]

theorem rlFractionalIntegral_const_smul (α t₀ : ℝ) (c : ℝ) (f : ℝ → X) :
    rlFractionalIntegral α t₀ (c • f) = c • rlFractionalIntegral α t₀ f := by
  ext t
  simp only [rlFractionalIntegral_apply, Pi.smul_apply, smul_comm ((t - _) ^ (α - 1)) c (f _),
    integral_smul, smul_comm (Real.Gamma α)⁻¹ c]

theorem rlFractionalIntegral_neg (α t₀ : ℝ) (f : ℝ → X) :
    rlFractionalIntegral α t₀ (-f) = -rlFractionalIntegral α t₀ f := by
  ext t
  simp [rlFractionalIntegral_apply, integral_neg]

theorem rlFractionalIntegral_congr_ae {α t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Icc t₀ t₁)] g) {t : ℝ} (ht : t ≤ t₁) :
    rlFractionalIntegral α t₀ f t = rlFractionalIntegral α t₀ g t := by
  rcases le_or_gt t t₀ with hle | hgt
  · rw [rlFractionalIntegral_of_le α f hle, rlFractionalIntegral_of_le α g hle]
  · simp only [rlFractionalIntegral_apply]
    congr 1
    have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)
    have hfg' : f =ᵐ[volume.restrict (Ioo t₀ t)] g :=
      ae_restrict_of_ae_restrict_of_subset hsub hfg
    refine integral_congr_ae (hfg'.mono fun s hs ↦ ?_)
    dsimp
    rw [hs]

end WeakDeriv

/-! ## Definition 4: Least Integer $[\alpha] > \alpha$ and Fractional Derivative -/

/-- The least integer strictly greater than $\alpha$, denoted $[\alpha]$ in Definition 4
(line 109): $[\alpha] = \lfloor \alpha \rfloor + 1$ for $\alpha \ge 0$. -/
noncomputable def leastIntGt (α : ℝ) : ℕ :=
  Nat.floor α + 1

theorem leastIntGt_def (α : ℝ) : leastIntGt α = Nat.floor α + 1 := rfl

theorem leastIntGt_pos (α : ℝ) : 0 < leastIntGt α :=
  Nat.succ_pos _

theorem one_le_leastIntGt (α : ℝ) : 1 ≤ leastIntGt α :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem lt_leastIntGt (α : ℝ) : α < (leastIntGt α : ℝ) := by
  rw [leastIntGt, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one α

theorem leastIntGt_sub_one_eq_floor (α : ℝ) : leastIntGt α - 1 = Nat.floor α :=
  Nat.add_sub_cancel _ 1

theorem leastIntGt_sub_one_le {α : ℝ} (hα : 0 ≤ α) :
    ((leastIntGt α - 1 : ℕ) : ℝ) ≤ α := by
  rw [leastIntGt_sub_one_eq_floor]
  exact Nat.floor_le hα

theorem leastIntGt_sub_pos (α : ℝ) : 0 < (leastIntGt α : ℝ) - α :=
  sub_pos.mpr (lt_leastIntGt α)

theorem leastIntGt_sub_le_one {α : ℝ} (hα : 0 ≤ α) :
    (leastIntGt α : ℝ) - α ≤ 1 := by
  rw [leastIntGt, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hα]

theorem leastIntGt_of_lt_one {α : ℝ} (h₁ : α < 1) :
    leastIntGt α = 1 := by
  rw [leastIntGt, Nat.floor_eq_zero.mpr h₁]

theorem leastIntGt_natCast (n : ℕ) : leastIntGt (n : ℝ) = n + 1 := by
  rw [leastIntGt, Nat.floor_natCast]

section RLFractionalDeriv

variable [NormedSpace ℝ X]

/-- The Riemann-Liouville fractional derivative of order $\alpha > 0$ at $t_0$:
$$D_{t_0, t}^\alpha f(t) :=
  \frac{d^{[\alpha]}}{dt^{[\alpha]}} \left[ J_{t_0, t}^{[\alpha] - \alpha} f(t) \right]$$
considered in the weak sense on $(t_0, t_1)$ (Definition 4, lines 105–110). -/
noncomputable def rlFractionalDeriv (α t₀ t₁ : ℝ) (f : ℝ → X) : ℝ → X :=
  weakIteratedDeriv t₀ t₁ (leastIntGt α)
    (rlFractionalIntegral ((leastIntGt α : ℝ) - α) t₀ f)

theorem rlFractionalDeriv_def (α t₀ t₁ : ℝ) (f : ℝ → X) :
    rlFractionalDeriv α t₀ t₁ f =
      weakIteratedDeriv t₀ t₁ (leastIntGt α)
        (rlFractionalIntegral ((leastIntGt α : ℝ) - α) t₀ f) :=
  rfl

/-- Relational predicate stating that $g$ is the Riemann-Liouville weak fractional derivative
$D_{t_0, t}^\alpha f$ on $(t_0, t_1)$ (Definition 4, lines 105–110). -/
def HasRLFractionalDeriv (α t₀ t₁ : ℝ) (f g : ℝ → X) : Prop :=
  HasNthWeakDeriv t₀ t₁ (leastIntGt α)
    (rlFractionalIntegral ((leastIntGt α : ℝ) - α) t₀ f) g

theorem HasRLFractionalDeriv.rlFractionalDeriv_ae_eq {α t₀ t₁ : ℝ} {f g : ℝ → X}
    (h : HasRLFractionalDeriv α t₀ t₁ f g) :
    rlFractionalDeriv α t₀ t₁ f =ᵐ[volume.restrict (Icc t₀ t₁)] g :=
  HasNthWeakDeriv.weakIteratedDeriv_ae_eq h

end RLFractionalDeriv

/-! ## Definition 5: Hölder Spaces $H^{n, \gamma}([t_0, t_1]; X)$ -/

/-- Supremum norm $\|g\|_{C([t_0, t_1]; X)} = \sup_{t \in [t_0, t_1]} \|g(t)\|_X$
on $[t_0, t_1]$. -/
noncomputable def cZeroNorm (t₀ t₁ : ℝ) (g : ℝ → X) : ℝ :=
  sSup ((fun t ↦ ‖g t‖) '' Icc t₀ t₁)

theorem cZeroNorm_def (t₀ t₁ : ℝ) (g : ℝ → X) :
    cZeroNorm t₀ t₁ g = sSup ((fun t ↦ ‖g t‖) '' Icc t₀ t₁) := rfl

theorem cZeroNorm_nonneg {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (g : ℝ → X) :
    0 ≤ cZeroNorm t₀ t₁ g := by
  by_cases hbdd : BddAbove ((fun t ↦ ‖g t‖) '' Icc t₀ t₁)
  · exact le_trans (norm_nonneg (g t₀))
      (le_csSup hbdd ⟨t₀, left_mem_Icc.mpr ht, rfl⟩)
  · rw [cZeroNorm, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

theorem cZeroNorm_le_of_forall_le {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {g : ℝ → X} {M : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ‖g t‖ ≤ M) :
    cZeroNorm t₀ t₁ g ≤ M := by
  rw [cZeroNorm]
  refine csSup_le ⟨‖g t₀‖, t₀, left_mem_Icc.mpr ht, rfl⟩ ?_
  rintro _ ⟨t, ht_mem, rfl⟩
  exact h t ht_mem

theorem norm_le_cZeroNorm {t₀ t₁ : ℝ} {g : ℝ → X}
    (hg : ContinuousOn g (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖g t‖ ≤ cZeroNorm t₀ t₁ g :=
  le_csSup (isCompact_Icc.bddAbove_image hg.norm) ⟨t, ht, rfl⟩

/-- The Hölder seminorm
$$[g]_{H^{0, \gamma}([t_0, t_1]; X)} :=
  \sup_{t, s \in [t_0, t_1],\, t \ne s} \frac{\|g(t) - g(s)\|_X}{|t - s|^\gamma}$$
(Definition 5, line 331). -/
noncomputable def holderSeminorm (γ t₀ t₁ : ℝ) (g : ℝ → X) : ℝ :=
  sSup { r : ℝ | ∃ t ∈ Icc t₀ t₁, ∃ s ∈ Icc t₀ t₁, t ≠ s ∧ r = ‖g t - g s‖ / |t - s| ^ γ }

theorem holderSeminorm_def (γ t₀ t₁ : ℝ) (g : ℝ → X) :
    holderSeminorm γ t₀ t₁ g =
      sSup { r : ℝ | ∃ t ∈ Icc t₀ t₁, ∃ s ∈ Icc t₀ t₁,
        t ≠ s ∧ r = ‖g t - g s‖ / |t - s| ^ γ } :=
  rfl

theorem holderSeminorm_nonneg {γ t₀ t₁ : ℝ} (ht : t₀ < t₁) (g : ℝ → X) :
    0 ≤ holderSeminorm γ t₀ t₁ g := by
  let S := { r : ℝ | ∃ t ∈ Icc t₀ t₁, ∃ s ∈ Icc t₀ t₁,
    t ≠ s ∧ r = ‖g t - g s‖ / |t - s| ^ γ }
  have hmem : ‖g t₁ - g t₀‖ / |t₁ - t₀| ^ γ ∈ S :=
    ⟨t₁, right_mem_Icc.mpr ht.le, t₀, left_mem_Icc.mpr ht.le, ht.ne', rfl⟩
  have h0 : 0 ≤ ‖g t₁ - g t₀‖ / |t₁ - t₀| ^ γ := by positivity
  by_cases hbdd : BddAbove S
  · exact le_trans h0 (le_csSup hbdd hmem)
  · rw [holderSeminorm, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

theorem holderSeminorm_le_of_forall_le {γ t₀ t₁ : ℝ} (ht : t₀ < t₁) {g : ℝ → X} {M : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖g t - g s‖ ≤ M * |t - s| ^ γ) :
    holderSeminorm γ t₀ t₁ g ≤ M := by
  let S := { r : ℝ | ∃ t ∈ Icc t₀ t₁, ∃ s ∈ Icc t₀ t₁,
    t ≠ s ∧ r = ‖g t - g s‖ / |t - s| ^ γ }
  have hne : S.Nonempty :=
    ⟨‖g t₁ - g t₀‖ / |t₁ - t₀| ^ γ, t₁, right_mem_Icc.mpr ht.le, t₀, left_mem_Icc.mpr ht.le,
      ht.ne', rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ht_mem, s, hs_mem, hts, rfl⟩
  have hpos : 0 < |t - s| ^ γ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hts)) γ
  rw [div_le_iff₀ hpos]
  exact h t ht_mem s hs_mem

section HolderSpace

variable [NormedSpace ℝ X]

/-- The $C^n([t_0, t_1]; X)$ norm
$\|f\|_{C^n([t_0, t_1]; X)} = \sum_{j=0}^n \|f^{(j)}\|_{C([t_0, t_1]; X)}$
(Definition 5, line 327). -/
noncomputable def cnNorm (n : ℕ) (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), cZeroNorm t₀ t₁ (iteratedDerivWithin j f (Icc t₀ t₁))

theorem cnNorm_def (n : ℕ) (t₀ t₁ : ℝ) (f : ℝ → X) :
    cnNorm n t₀ t₁ f =
      ∑ j ∈ Finset.range (n + 1), cZeroNorm t₀ t₁ (iteratedDerivWithin j f (Icc t₀ t₁)) := rfl

@[simp]
theorem cnNorm_zero (t₀ t₁ : ℝ) (f : ℝ → X) :
    cnNorm 0 t₀ t₁ f = cZeroNorm t₀ t₁ f := by
  simp [cnNorm]

/-- The Hölder space norm
$$\|f\|_{H^{n, \gamma}([t_0, t_1]; X)} :=
  \|f\|_{C^n([t_0, t_1]; X)} + [f^{(n)}]_{H^{0, \gamma}([t_0, t_1]; X)}$$
(Definition 5, line 327). -/
noncomputable def holderNorm (n : ℕ) (γ t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  cnNorm n t₀ t₁ f + holderSeminorm γ t₀ t₁ (iteratedDerivWithin n f (Icc t₀ t₁))

theorem holderNorm_def (n : ℕ) (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    holderNorm n γ t₀ t₁ f =
      cnNorm n t₀ t₁ f + holderSeminorm γ t₀ t₁ (iteratedDerivWithin n f (Icc t₀ t₁)) := rfl

@[simp]
theorem holderNorm_zero (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    holderNorm 0 γ t₀ t₁ f = cZeroNorm t₀ t₁ f + holderSeminorm γ t₀ t₁ f := by
  simp [holderNorm]

/-- Membership in the Hölder space $H^{n, \gamma}([t_0, t_1]; X)$ of $n$-times continuously
differentiable functions whose $n$-th derivative is $\gamma$-Hölder continuous on $[t_0, t_1]$
(Definition 5, lines 321–336). -/
def MemHolderSpace (n : ℕ) (γ t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  ContDiffOn ℝ n f (Icc t₀ t₁) ∧
    ∃ M > 0, ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁,
      ‖iteratedDerivWithin n f (Icc t₀ t₁) t - iteratedDerivWithin n f (Icc t₀ t₁) s‖ ≤
        M * |t - s| ^ γ

theorem memHolderSpace_zero_iff {γ t₀ t₁ : ℝ} {f : ℝ → X} :
    MemHolderSpace 0 γ t₀ t₁ f ↔
      ContinuousOn f (Icc t₀ t₁) ∧
        ∃ M > 0, ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖f t - f s‖ ≤ M * |t - s| ^ γ := by
  simp [MemHolderSpace, contDiffOn_zero]

end HolderSpace

/-! ## Definition 6: Bounded Mean Oscillation Space $BMO(t_0, t_1; X)$ -/

section BMOAndKR

variable [NormedSpace ℝ X]

/-- The average of $f$ over a subinterval $[a, b] \subset (t_0, t_1)$:
$$\mathrm{avg}_{[a, b]}(f) := \frac{1}{b - a} \int_a^b f(s) \, ds$$
(Definition 6, line 412). -/
noncomputable def intervalAvg (a b : ℝ) (f : ℝ → X) : X :=
  (b - a)⁻¹ • ∫ s in Icc a b, f s

theorem intervalAvg_def (a b : ℝ) (f : ℝ → X) :
    intervalAvg a b f = (b - a)⁻¹ • ∫ s in Icc a b, f s := rfl

/-- The mean oscillation of $f$ on $[a, b]$:
$$\frac{1}{b - a} \int_a^b \|f(s) - \mathrm{avg}_{[a, b]}(f)\|_X \, ds$$
(Definition 6, line 409). -/
noncomputable def intervalMeanOsc (a b : ℝ) (f : ℝ → X) : ℝ :=
  (b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖

theorem intervalMeanOsc_def (a b : ℝ) (f : ℝ → X) :
    intervalMeanOsc a b f = (b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ := rfl

/-- The BMO seminorm on $(t_0, t_1)$:
$$[f]_{BMO(t_0, t_1; X)} :=
  \sup_{[a, b] \subset (t_0, t_1)}
    \frac{1}{b - a} \int_a^b \|f(s) - \mathrm{avg}_{[a, b]}(f)\|_X \, ds$$
(Definition 6, line 409). -/
noncomputable def bmoIntervalSeminorm (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  sSup { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b f }

theorem bmoIntervalSeminorm_def (t₀ t₁ : ℝ) (f : ℝ → X) :
    bmoIntervalSeminorm t₀ t₁ f =
      sSup { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b f } := rfl

/-- Local integrability $f \in L^1_{\mathrm{loc}}(t_0, t_1; X)$: $f \in L^1(K; X)$ for every
compact $K \subset (t_0, t_1)$ (Definition 6, line 415). -/
def MemL1LocInterval (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  ∀ K : Set ℝ, K ⊆ Ioo t₀ t₁ → IsCompact K → IntegrableOn f K volume

/-- Membership in $BMO(t_0, t_1; X)$ (Definition 6, lines 407–416). -/
def MemBMOInterval (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  MemL1LocInterval t₀ t₁ f ∧
    BddAbove { r : ℝ | ∃ a b : ℝ, t₀ < a ∧ a < b ∧ b < t₁ ∧ r = intervalMeanOsc a b f }

end BMOAndKR

theorem MemBochnerLp.memL1LocInterval {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (hp : 1 ≤ p) :
    MemL1LocInterval t₀ t₁ f :=
  fun _ hK _ ↦ (hf.integrableOn_Ioo hp).mono_set hK

/-! ## Definition 7 & Remark 3: Karapetyants-Rubin Space $K_\gamma(t_0, t_1; X)$ -/

/-- The Karapetyants-Rubin norm
$$\|f\|_{K_\gamma(t_0, t_1; X)} := \sup \{ r^{-\gamma} \|f\|_{L^r(t_0, t_1; X)} : r \ge 1 \}$$
(Definition 7, line 424). -/
noncomputable def krNorm (γ t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  sSup { y : ℝ | ∃ r : ℝ, 1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f }

theorem krNorm_def (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    krNorm γ t₀ t₁ f =
      sSup { y : ℝ | ∃ r : ℝ,
        1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f } :=
  rfl

/-- Membership in the Karapetyants-Rubin space $K_\gamma(t_0, t_1; X)$
(Definition 7, lines 418–427). -/
def MemKarapetyantsRubin (γ t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  (∀ r : ℝ, 1 ≤ r → MemBochnerLp (ENNReal.ofReal r) t₀ t₁ f) ∧
    BddAbove { y : ℝ | ∃ r : ℝ,
      1 ≤ r ∧ y = r ^ (-γ) * bochnerLpNorm (ENNReal.ofReal r) t₀ t₁ f }

section CriticalSpace

variable [NormedSpace ℝ X]

/-- The combined norm
$\|\phi\|_\gamma := [\phi]_{BMO(t_0, t_1; X)} + \|\phi\|_{K_\gamma(t_0, t_1; X)}$
on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ (Remark 3, line 431). -/
noncomputable def bmoKrNorm (γ t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  bmoIntervalSeminorm t₀ t₁ f + krNorm γ t₀ t₁ f

theorem bmoKrNorm_def (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    bmoKrNorm γ t₀ t₁ f = bmoIntervalSeminorm t₀ t₁ f + krNorm γ t₀ t₁ f := rfl

/-- Membership in $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ (Remark 3, lines 429–439). -/
def MemBMOKR (γ t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  MemBMOInterval t₀ t₁ f ∧ MemKarapetyantsRubin γ t₀ t₁ f

/-! ## Definition 8: Critical Space $BK_\gamma^{n, p}(t_0, t_1; X)$ -/

/-- Membership in the space $BK_\gamma^{n, p}(t_0, t_1; X)$ of functions
$f \in W^{n, p}(t_0, t_1; X)$ such that $f^{(n)} \in BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$
(Definition 8, lines 443–449). -/
def MemBochnerBK (n : ℕ) (p γ t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  ∃ D : ℕ → ℝ → X,
    HasWeakIteratedDeriv t₀ t₁ n f D ∧
      (∀ j ≤ n, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (D j)) ∧
      MemBMOKR γ t₀ t₁ (D n)

/-- The norm on $BK_\gamma^{n, p}(t_0, t_1; X)$:
$$\|f\|_{BK_\gamma^{n, p}(t_0, t_1; X)} := \|f\|_{W^{n, p}(t_0, t_1; X)} + \|f^{(n)}\|_\gamma$$
(Definition 8, line 446). -/
noncomputable def bochnerBKNorm (n : ℕ) (p γ t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  bochnerSobolevNorm n (ENNReal.ofReal p) t₀ t₁ f +
    bmoKrNorm γ t₀ t₁ (weakIteratedDeriv t₀ t₁ n f)

theorem bochnerBKNorm_def (n : ℕ) (p γ t₀ t₁ : ℝ) (f : ℝ → X) :
    bochnerBKNorm n p γ t₀ t₁ f =
      bochnerSobolevNorm n (ENNReal.ofReal p) t₀ t₁ f +
        bmoKrNorm γ t₀ t₁ (weakIteratedDeriv t₀ t₁ n f) := rfl

end CriticalSpace

/-! ## Definition 9: Distribution Function and Weak $L^p$ Space $L_w^p(t_0, t_1; X)$ -/

/-- The distribution function $\lambda_f(r) = \mu \{ t \in [t_0, t_1] : \|f(t)\|_X > r \}$
(Definition 9, lines 487–489). -/
noncomputable def distFunc (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) : ℝ≥0∞ :=
  volume { t ∈ Icc t₀ t₁ | r < ‖f t‖ }

theorem distFunc_def (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ f r = volume { t ∈ Icc t₀ t₁ | r < ‖f t‖ } := rfl

theorem distFunc_eq_restrict (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ f r = (volume.restrict (Icc t₀ t₁)) { t | r < ‖f t‖ } := by
  rw [distFunc, Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet]
  congr 1
  ext t
  exact and_comm

theorem distFunc_le_length {t₀ t₁ : ℝ} (f : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ f r ≤ ENNReal.ofReal (t₁ - t₀) := by
  rw [distFunc, ← Real.volume_Icc]
  exact measure_mono fun _ ht' ↦ ht'.1

theorem distFunc_lt_top (t₀ t₁ : ℝ) (f : ℝ → X) (r : ℝ) :
    distFunc t₀ t₁ f r < ∞ :=
  lt_of_le_of_lt (measure_mono fun _ h ↦ h.1) measure_Icc_lt_top

/-- The weak $L^p$ functional
$$[f]_{L_w^p(t_0, t_1; X)} := \sup_{r > 0} \left\{ \big[r^p \lambda_f(r)\big]^{1/p} \right\}$$
(Definition 9, line 491), defined via the canonical Lorentz quasi-norm
`MeasureTheory.eLorentzNorm` at exponent $(p, \infty)$. -/
noncomputable def weakLpQuasiNorm (p t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  (MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁))).toReal

theorem weakLpQuasiNorm_def (p t₀ t₁ : ℝ) (f : ℝ → X) :
    weakLpQuasiNorm p t₀ t₁ f =
      (MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁))).toReal :=
  rfl

theorem weakLpQuasiNorm_nonneg (p t₀ t₁ : ℝ) (f : ℝ → X) :
    0 ≤ weakLpQuasiNorm p t₀ t₁ f :=
  ENNReal.toReal_nonneg

/-- Pointwise conversion between the Lorentz distribution term and the real-valued weak-$L^p$
term $(r^p \lambda_f(r))^{1/p}$ for $p > 0$ and $r > 0$. -/
private theorem eLorentz_term_eq_ofReal {p t₀ t₁ r : ℝ} (hp : 0 < p) (hr : 0 < r) (f : ℝ → X) :
    ENNReal.ofReal r *
        (volume.restrict (Icc t₀ t₁)) { x | ENNReal.ofReal r < ‖f x‖ₑ } ^
          ((ENNReal.ofReal p)⁻¹).toReal =
      ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p)) := by
  have hset : { x | ENNReal.ofReal r < ‖f x‖ₑ } = { x | r < ‖f x‖ } := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le]
  have hmeas : (volume.restrict (Icc t₀ t₁)) { x | ENNReal.ofReal r < ‖f x‖ₑ } =
      distFunc t₀ t₁ f r := by
    rw [hset, distFunc_eq_restrict]
  have hexp : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  have hne : distFunc t₀ t₁ f r ≠ ∞ := (distFunc_lt_top t₀ t₁ f r).ne
  have h_nn : 0 ≤ (distFunc t₀ t₁ f r).toReal := ENNReal.toReal_nonneg
  rw [hmeas, hexp]
  conv_lhs => rw [← ENNReal.ofReal_toReal hne]
  rw [ENNReal.ofReal_rpow_of_nonneg h_nn (by positivity),
    ← ENNReal.ofReal_mul hr.le]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le p) h_nn, ← Real.rpow_mul hr.le,
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Bridge between the canonical Lorentz quasi-norm `eLorentzNorm f (ofReal p) ∞` and the
real-valued `sSup` formula from Definition 9 (`\label{weakdef}`, line 491). -/
theorem eLorentzNorm_top_right_eq_iSup_distFunc {p t₀ t₁ : ℝ} (hp : 0 < p) (f : ℝ → X) :
    MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁)) =
      ⨆ r ∈ Ioi (0 : ℝ), ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 ENNReal.ofReal_ne_top]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  exact eLorentz_term_eq_ofReal hp hr f

/-- For $p > 0$, `eLorentzNorm f (ofReal p) ∞ < ∞` holds if and only if the weak-$L^p$ set
$\{(r^p \lambda_f(r))^{1/p} : r > 0\}$ is bounded above. -/
theorem eLorentzNorm_top_right_lt_top_iff_bddAbove {p t₀ t₁ : ℝ} (hp : 0 < p) (f : ℝ → X) :
    MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁)) < ∞ ↔
      BddAbove { y : ℝ | ∃ r > 0, y = (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) } := by
  rw [eLorentzNorm_top_right_eq_iSup_distFunc hp f]
  constructor
  · intro hlt
    refine ⟨(⨆ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p))).toReal, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hle : ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p)) ≤
        ⨆ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p)) :=
      le_biSup (fun r ↦ ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p))) hr
    have hnn : 0 ≤ (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) := by positivity
    have h := ENNReal.toReal_mono hlt.ne hle
    rwa [ENNReal.toReal_ofReal hnn] at h
  · rintro ⟨M, hM⟩
    exact lt_of_le_of_lt
      (iSup₂_le fun r hr ↦ ENNReal.ofReal_le_ofReal (hM ⟨r, hr, rfl⟩))
      (ENNReal.ofReal_lt_top (r := M))

/-- For $p > 0$, `weakLpQuasiNorm p t₀ t₁ f` equals the explicit real supremum from Definition 9
(`\label{weakdef}`, line 491). -/
theorem weakLpQuasiNorm_eq_sSup {p t₀ t₁ : ℝ} (hp : 0 < p) (f : ℝ → X) :
    weakLpQuasiNorm p t₀ t₁ f =
      sSup { y : ℝ | ∃ r > 0, y = (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) } := by
  let S := { y : ℝ | ∃ r > 0, y = (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) }
  by_cases hbdd : BddAbove S
  · have hlt : MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞
        (volume.restrict (Icc t₀ t₁)) < ∞ :=
      (eLorentzNorm_top_right_lt_top_iff_bddAbove hp f).mpr hbdd
    have hne : S.Nonempty := ⟨(1 ^ p * (distFunc t₀ t₁ f 1).toReal) ^ (1 / p), 1, one_pos, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [weakLpQuasiNorm_def, eLorentzNorm_top_right_eq_iSup_distFunc hp f]
      have hsSup_nn : 0 ≤ sSup S :=
        le_trans (by positivity) (le_csSup hbdd ⟨1, one_pos, rfl⟩)
      have hle_enn : (⨆ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p))) ≤
            ENNReal.ofReal (sSup S) :=
        iSup₂_le fun r hr ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨r, hr, rfl⟩)
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rwa [ENNReal.toReal_ofReal hsSup_nn] at h
    · refine csSup_le hne ?_
      rintro _ ⟨r, hr, rfl⟩
      have hle : ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p)) ≤
          MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Icc t₀ t₁)) := by
        rw [eLorentzNorm_top_right_eq_iSup_distFunc hp f]
        exact le_biSup
          (fun r ↦ ENNReal.ofReal ((r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p))) hr
      have hnn : 0 ≤ (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) := by positivity
      have h := ENNReal.toReal_mono hlt.ne hle
      rwa [ENNReal.toReal_ofReal hnn, ← weakLpQuasiNorm_def] at h
  · have htop : MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞
        (volume.restrict (Icc t₀ t₁)) = ∞ := by
      by_contra hne
      exact hbdd ((eLorentzNorm_top_right_lt_top_iff_bddAbove hp f).mp (lt_top_iff_ne_top.mpr hne))
    rw [weakLpQuasiNorm_def, htop, ENNReal.toReal_top, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

/-- Membership in the weak Bochner-Lebesgue space $L_w^p(t_0, t_1; X)$ for $p \in [1, \infty]$
(Definition 9, lines 487–494, with $L_w^\infty = L^\infty$ as in Theorem 7),
defined via the canonical Lorentz space carrier `MeasureTheory.MemLorentz`. -/
def MemWeakBochnerLp (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  MeasureTheory.MemLorentz f p ∞ (volume.restrict (Icc t₀ t₁))

@[simp]
theorem memWeakBochnerLp_iff {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemWeakBochnerLp p t₀ t₁ f ↔
      MeasureTheory.MemLorentz f p ∞ (volume.restrict (Icc t₀ t₁)) :=
  Iff.rfl

theorem memWeakBochnerLp_top_iff {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemWeakBochnerLp ∞ t₀ t₁ f ↔ MemBochnerLp ∞ t₀ t₁ f := by
  rw [MemWeakBochnerLp, MemBochnerLp, MeasureTheory.memLorentz_same_iff_memLp]

theorem memWeakBochnerLp_ofReal_iff {p : ℝ} {t₀ t₁ : ℝ} {f : ℝ → X} (hp : 0 < p) :
    MemWeakBochnerLp (ENNReal.ofReal p) t₀ t₁ f ↔
      AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁)) ∧
        BddAbove { y : ℝ | ∃ r > 0, y = (r ^ p * (distFunc t₀ t₁ f r).toReal) ^ (1 / p) } := by
  rw [MemWeakBochnerLp, MeasureTheory.memLorentz_iff,
    eLorentzNorm_top_right_lt_top_iff_bddAbove hp f]

/-! ## Definition 10: RL Fractional Bochner-Sobolev Space $W_{RL}^{\alpha, 1}(t_0, t_1; X)$ -/

section RLFractionalSobolev

variable [NormedSpace ℝ X]

/-- Membership in the Riemann-Liouville fractional Bochner-Sobolev space
$W_{RL}^{\alpha, 1}(t_0, t_1; X)$ of functions $f \in W^{[\alpha] - 1, 1}(t_0, t_1; X)$ such that
$D_{t_0, t}^\alpha f \in L^1(t_0, t_1; X)$
(Definition 10, lines 530–536). -/
def MemRLFractionalSobolev (α t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  MemBochnerSobolev (leastIntGt α - 1) 1 t₀ t₁ f ∧
    ∃ g : ℝ → X, HasRLFractionalDeriv α t₀ t₁ f g ∧ MemBochnerLp 1 t₀ t₁ g

/-- The norm on $W_{RL}^{\alpha, 1}(t_0, t_1; X)$:
$$\|f\|_{W_{RL}^{\alpha, 1}(t_0, t_1; X)} :=
  \|f\|_{W^{[\alpha] - 1, 1}(t_0, t_1; X)} + \|D_{t_0, t}^\alpha f\|_{L^1(t_0, t_1; X)}$$
(Definition 10, line 533). -/
noncomputable def rlFractionalSobolevNorm (α t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  bochnerSobolevNorm (leastIntGt α - 1) 1 t₀ t₁ f +
    bochnerLpNorm 1 t₀ t₁ (rlFractionalDeriv α t₀ t₁ f)

theorem rlFractionalSobolevNorm_def (α t₀ t₁ : ℝ) (f : ℝ → X) :
    rlFractionalSobolevNorm α t₀ t₁ f =
      bochnerSobolevNorm (leastIntGt α - 1) 1 t₀ t₁ f +
        bochnerLpNorm 1 t₀ t₁ (rlFractionalDeriv α t₀ t₁ f) := rfl

end RLFractionalSobolev

end Papers.arxiv_2410_00830

end

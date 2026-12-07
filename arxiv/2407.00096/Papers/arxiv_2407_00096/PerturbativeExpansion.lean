module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FourierCosine
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Perturbative Cutoff Expansion, Exponential Integrals, and Polar Wick Form (`arXiv:2407.00096v1`)

Formalizes Appendix C (`app:expansion`, `src/appx3_pertubative_expan.tex`) under standard Lean
axioms: cutoff splitting, `perturbKernelG1` (`Eq:AB1`), `perturbFn` (`Eq:fnro`, `Eq:fHyper`,
`Eq:smallf`, `Eq:largef`), `perturbKernelG2` (`Eq:g2Expansion`), `expIntegralN`, polar Wick form
(`Eq:Main1`, `Eq:SP`), and source discrepancies (`appx3:7,13,29,58,108,162-165,184,215`).
-/

public section
noncomputable section
namespace Papers.arxiv_2407_00096
open Asymptotics Complex Filter MeasureTheory Metric Set
open scoped Nat NNReal Topology Real

/-! ### Part 1: Cutoff Decomposition and Regularized Pieces `G₁^ε`, `G₂^ε` -/

/-- Low-momentum cutoff piece $G_1^\varepsilon(m; x, t)$ on `(0, ∞)`. -/
def salpeterG1Reg (m eps x t : ℝ) : ℂ := (1 / (Real.pi : ℂ)) * ∫ p in Ioi (0 : ℝ),
  (cutoffWeight p m : ℂ) * exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ)) *
    (Real.cos (p * x) : ℂ)
theorem salpeterG1Reg_def : salpeterG1Reg = fun m eps x t : ℝ ↦ (1 / (Real.pi : ℂ)) *
    ∫ p in Ioi (0 : ℝ), (cutoffWeight p m : ℂ) * exp (-((eps : ℂ) + I * (t : ℂ)) *
      (salpeterHamiltonian m p : ℂ)) * (Real.cos (p * x) : ℂ) := by rfl
@[simp] theorem salpeterG1Reg_apply (m eps x t : ℝ) : salpeterG1Reg m eps x t =
    (1 / (Real.pi : ℂ)) * ∫ p in Ioi (0 : ℝ), (cutoffWeight p m : ℂ) * exp (-((eps : ℂ) +
      I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ)) * (Real.cos (p * x) : ℂ) := by rfl
/-- High-momentum cutoff piece $G_2^\varepsilon(m; x, t)$ on `(0, ∞)`. -/
def salpeterG2Reg (m eps x t : ℝ) : ℂ := (1 / (Real.pi : ℂ)) * ∫ p in Ioi (0 : ℝ),
  ((1 - cutoffWeight p m : ℝ) : ℂ) * exp (-((eps : ℂ) + I * (t : ℂ)) *
    (salpeterHamiltonian m p : ℂ)) * (Real.cos (p * x) : ℂ)
theorem salpeterG2Reg_def : salpeterG2Reg = fun m eps x t : ℝ ↦ (1 / (Real.pi : ℂ)) *
    ∫ p in Ioi (0 : ℝ), ((1 - cutoffWeight p m : ℝ) : ℂ) * exp (-((eps : ℂ) + I * (t : ℂ)) *
      (salpeterHamiltonian m p : ℂ)) * (Real.cos (p * x) : ℂ) := by rfl
@[simp] theorem salpeterG2Reg_apply (m eps x t : ℝ) : salpeterG2Reg m eps x t =
    (1 / (Real.pi : ℂ)) * ∫ p in Ioi (0 : ℝ), ((1 - cutoffWeight p m : ℝ) : ℂ) *
      exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ)) *
      (Real.cos (p * x) : ℂ) := by rfl
theorem cutoffWeight_add_one_sub (p p₀ : ℝ) :
    cutoffWeight p p₀ + (1 - cutoffWeight p p₀) = 1 := by ring
theorem cutoffWeight_eq_one_of_le {p p₀ : ℝ} (h : p ≤ p₀) : cutoffWeight p p₀ = 1 :=
  (cutoffWeight_apply p p₀).trans (ite_eq_left_iff.mpr fun hc ↦ absurd h hc)
theorem cutoffWeight_eq_zero_of_gt {p p₀ : ℝ} (h : p₀ < p) : cutoffWeight p p₀ = 0 :=
  (cutoffWeight_apply p p₀).trans (ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h))
/-- **Refuted source claim**: `Θ(p - p₀)` vanishes on `p < p₀`, opposite to `cutoffWeight p p₀`. -/
theorem erratum_appx3_cutoff_orientation {p p₀ : ℝ} (hp : p < p₀) :
    (if p₀ ≤ p then (1 : ℝ) else 0) ≠ cutoffWeight p p₀ := by simp [hp.le, not_le.mpr hp]
private lemma sqrtOneAddSq_ofReal {u : ℝ} : sqrtOneAddSq (u : ℂ) = (Real.sqrt (1 + u ^ 2) : ℂ) := by
  rw [sqrtOneAddSq_apply, show (1 : ℂ) + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow]
private lemma sqrt_sq_add_mul_sq {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    Real.sqrt (m ^ 2 + (m * u) ^ 2) = m * Real.sqrt (1 + u ^ 2) := by
  rw [show m ^ 2 + (m * u) ^ 2 = m ^ 2 * (1 + u ^ 2) by ring, Real.sqrt_mul (sq_nonneg m),
    Real.sqrt_sq hm]
private lemma two_mul_ofReal_cos (θ : ℝ) :
    2 * (Real.cos θ : ℂ) = exp (I * (θ : ℂ)) + exp (-(I * (θ : ℂ))) := by
  rw [Complex.ofReal_cos, Complex.cos]; ring
private def salpeterCosIntegrand (m eps x t p : ℝ) : ℂ :=
  exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ)) * (Real.cos (p * x) : ℂ)
private lemma salpeterG1_integrand_eq (m eps x t p : ℝ) :
    (cutoffWeight p m : ℂ) * exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ)) *
      (Real.cos (p * x) : ℂ) = (Iic m).indicator (salpeterCosIntegrand m eps x t) p := by
  by_cases hp : p ≤ m <;> simp [salpeterCosIntegrand, hp]
private lemma salpeterG2_integrand_eq (m eps x t p : ℝ) :
    ((1 - cutoffWeight p m : ℝ) : ℂ) * exp (-((eps : ℂ) + I * (t : ℂ)) *
      (salpeterHamiltonian m p : ℂ)) * (Real.cos (p * x) : ℂ) =
      (Ioi m).indicator (salpeterCosIntegrand m eps x t) p := by
  by_cases hp : p ≤ m <;> simp [salpeterCosIntegrand, hp, not_lt.mpr, not_le.mp]
private lemma integrableOn_salpeterCosIntegrand (m : ℝ) {eps : ℝ} (heps : 0 < eps) (x t : ℝ) :
    IntegrableOn (salpeterCosIntegrand m eps x t) (Ioi 0) :=
  IntegrableOn.congr_fun ((Complex.integrableOn_cexp_neg_mul_sqrt_sq_add_sq_mul_cos
    (by simpa using heps : 0 < ((eps : ℂ) + I * (t : ℂ)).re) m x).const_mul (exp (((eps : ℂ) +
    I * (t : ℂ)) * (m : ℂ)))) (fun p _ ↦ by
      dsimp only [salpeterCosIntegrand]
      rw [salpeterHamiltonian_apply, ← mul_assoc, ← exp_add, mul_comm x p]
      congr 2; push_cast; rw [add_comm (m ^ 2) (p ^ 2)]; ring) measurableSet_Ioi

private lemma salpeterPropagatorReg_eq_cosine_integral (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    (x t : ℝ) :
    salpeterPropagatorReg m eps x t = (1 / (Real.pi : ℂ)) * ∫ p in Ioi (0 : ℝ),
      exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ)) *
        (Real.cos (p * x) : ℂ) := by
  let z : ℂ := (eps : ℂ) + I * (t : ℂ)
  let F : ℝ → ℂ := fun p ↦ exp (-z * (salpeterHamiltonian m p : ℂ) + I * (p : ℂ) * (x : ℂ))
  have hFm : Measurable F := by dsimp [F, z]; simp_rw [salpeterHamiltonian_apply]; fun_prop
  have hbd (f : ℝ → ℂ) (hm : Measurable f)
      (hn : ∀ p, ‖f p‖ = ‖salpeterCosIntegrand m eps 0 t p‖) : IntegrableOn f (Ioi 0) :=
    (integrableOn_salpeterCosIntegrand m heps 0 t).integrable.mono hm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun p _ ↦ (hn p).le)
  have hI := hbd F hFm fun _ ↦ by
    simp [F, z, salpeterCosIntegrand, Complex.norm_exp, salpeterHamiltonian_apply]
  have hN := hbd (fun p ↦ F (-p)) (hFm.comp measurable_neg) fun _ ↦ by
    simp [F, z, salpeterCosIntegrand, Complex.norm_exp, salpeterHamiltonian_apply]
  have hIc : IntegrableOn F (Iic 0) := by
    have h := hN.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self volume, ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff] at h
    simpa [Function.comp_def, show (Homeomorph.neg ℝ) '' Ici 0 = Iic (0 : ℝ) by ext; simp] using h
  have hneg : ∫ p in Iic (0 : ℝ), F p = ∫ p in Ioi (0 : ℝ), F (-p) := by
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [setIntegral_map measurableSet_Iic hFm.aestronglyMeasurable measurable_neg.aemeasurable,
      show (Neg.neg ⁻¹' Iic (0 : ℝ) : Set ℝ) = Ici 0 by ext; simp]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  rw [salpeterPropagatorReg_apply, propagatorReg_apply]; simp only [Complex.ofReal_one, div_one]
  change (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ, F p = _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIc hI, hneg,
    ← integral_add hN hI, show (∫ p in Ioi (0 : ℝ), F (-p) + F p) = 2 * ∫ p in Ioi (0 : ℝ),
      salpeterCosIntegrand m eps x t p from by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
    dsimp [F, salpeterCosIntegrand]
    rw [show salpeterHamiltonian m (-p) = salpeterHamiltonian m p by
        simp [salpeterHamiltonian_apply],
      show -z * (salpeterHamiltonian m p : ℂ) + I * ((-p : ℝ) : ℂ) * (x : ℂ) = -z *
        (salpeterHamiltonian m p : ℂ) + -(I * ((p * x : ℝ) : ℂ)) by push_cast; ring,
      show I * (p : ℂ) * (x : ℂ) = I * ((p * x : ℝ) : ℂ) by push_cast; ring, exp_add, exp_add,
      ← mul_add, add_comm (exp _), ← two_mul_ofReal_cos]; ring, ← mul_assoc,
    show (1 / (2 * (Real.pi : ℂ))) * 2 = 1 / (Real.pi : ℂ) by field_simp]; rfl

/-- Exact cutoff decomposition $G^\varepsilon = G_1^\varepsilon + G_2^\varepsilon$. -/
theorem salpeterPropagatorReg_eq_salpeterG1Reg_add_salpeterG2Reg (m : ℝ) {eps : ℝ}
    (heps : 0 < eps) (x t : ℝ) :
    salpeterPropagatorReg m eps x t = salpeterG1Reg m eps x t + salpeterG2Reg m eps x t := by
  have hG := integrableOn_salpeterCosIntegrand m heps x t
  rw [salpeterPropagatorReg_eq_cosine_integral m heps x t, salpeterG1Reg_apply,
    salpeterG2Reg_apply, ← mul_add]; simp_rw [salpeterG1_integrand_eq, salpeterG2_integrand_eq]
  rw [← integral_add (hG.indicator measurableSet_Iic) (hG.indicator measurableSet_Ioi)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
  by_cases hp : p ≤ m <;> simp [salpeterCosIntegrand, hp, not_lt.mpr, not_le.mp]

/-- Exact $u = p / m$ change of variables for `salpeterG1Reg` (`0 < m`). -/
theorem salpeterG1Reg_eq_changeOfVar {m : ℝ} (hm : 0 < m) (eps x t : ℝ) :
    salpeterG1Reg m eps x t = ((m : ℂ) / (Real.pi : ℂ)) * ∫ u in (0 : ℝ)..1,
      exp (-((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) * (sqrtOneAddSq (u : ℂ) - 1)) *
        (Real.cos (u * (m * x)) : ℂ) := by
  have hc := intervalIntegral.integral_comp_mul_left (salpeterCosIntegrand m eps x t) hm.ne'
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, real_smul, Complex.ofReal_inv] at hc
  rw [salpeterG1Reg_apply]; simp_rw [salpeterG1_integrand_eq]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le
      hm.le, ((eq_inv_mul_iff_mul_eq₀ (ofReal_ne_zero.mpr hm.ne')).mp hc).symm, ← mul_assoc,
    show (1 / (Real.pi : ℂ)) * (m : ℂ) = (m : ℂ) / (Real.pi : ℂ) by ring]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [salpeterCosIntegrand]; rw [sqrtOneAddSq_ofReal, salpeterHamiltonian_apply,
    sqrt_sq_add_mul_sq hm.le, show m * u * x = u * (m * x) by ring]; congr 2; push_cast; ring

/-- Limiting `ε → 0⁺` integral for `salpeterG1Reg` (`0 < m`), with `1 / π` and no `e^{-i m t}`. -/
theorem tendsto_salpeterG1Reg_nhdsGT_zero {m : ℝ} (hm : 0 < m) (x t : ℝ) :
    Tendsto (fun eps : ℝ ↦ salpeterG1Reg m eps x t) (𝓝[>] 0)
      (𝓝 (((m : ℂ) / (Real.pi : ℂ)) * ∫ u in (0 : ℝ)..1,
        perturbKernelG1 ((m * t : ℝ) : ℂ) (u : ℂ) * (Real.cos (u * (m * x)) : ℂ))) := by
  simp_rw [salpeterG1Reg_eq_changeOfVar hm]; refine Tendsto.const_mul _ ?_
  let F : ℝ → ℝ → ℂ := fun eps u ↦ exp (-((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) *
    (sqrtOneAddSq (u : ℂ) - 1)) * (Real.cos (u * (m * x)) : ℂ)
  have hsq : Continuous fun u : ℝ ↦ sqrtOneAddSq (u : ℂ) := by
    simp_rw [sqrtOneAddSq_ofReal]; fun_prop
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ (by dsimp [F]; fun_prop :
      Continuous (F _)).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun eps (he : 0 < eps) ↦ Eventually.of_forall fun u _ ↦
      by
        dsimp [F]; rw [norm_mul, Complex.norm_exp, sqrtOneAddSq_ofReal, Complex.norm_real,
          Real.norm_eq_abs, show (-((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) *
          ((Real.sqrt (1 + u ^ 2) : ℂ) - 1)).re = -(eps * m) * (Real.sqrt (1 + u ^ 2) - 1) by simp]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (mul_nonneg he.le hm.le)) (sub_nonneg.mpr
            (Real.one_le_sqrt.mpr (by linarith [sq_nonneg u])))))
          (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    intervalIntegrable_const (Eventually.of_forall fun u _ ↦ by
      rw [show perturbKernelG1 ((m * t : ℝ) : ℂ) (u : ℂ) * (Real.cos (u * (m * x)) : ℂ) = F 0 u
        by dsimp [F]; rw [perturbKernelG1_apply]; congr 2; push_cast; ring]
      exact ((by dsimp [F]; fun_prop : Continuous fun e : ℝ ↦ F e u).tendsto 0).mono_left
        nhdsWithin_le_nhds)

/-- **Refuted source claim**: `m exp(-i m t) ∫_0^1 g₁ cos` disagrees with `salpeterG1Reg`'s `ε → 0⁺`
limit. -/
theorem erratum_appx3_g1_normalization :
    ((1 : ℂ) / (Real.pi : ℂ)) * ∫ u in (0 : ℝ)..1,
        perturbKernelG1 1 (u : ℂ) * (Real.cos (u * (1 * 0)) : ℂ) ≠
      (1 : ℂ) * exp (-I * 1 * 1) * ∫ u in (0 : ℝ)..1,
        perturbKernelG1 1 (u : ℂ) * (Real.cos (u * (1 * 0)) : ℂ) := by
  let s : ℝ → ℝ := fun u ↦ Real.sqrt (1 + u ^ 2)
  have hre : 0 < (∫ u in (0 : ℝ)..1,
      perturbKernelG1 1 (u : ℂ) * (Real.cos (u * (1 * 0)) : ℂ)).re := by
    rw [show (∫ u in (0 : ℝ)..1, perturbKernelG1 1 (u : ℂ) * (Real.cos (u * (1 * 0)) : ℂ)) =
        ∫ u in (0 : ℝ)..1, exp (-I * ((s u : ℂ) - 1)) from intervalIntegral.integral_congr
        fun u _ ↦ by rw [perturbKernelG1_apply, sqrtOneAddSq_ofReal]; simp [s],
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      show (∫ u in (0 : ℝ)..1, Complex.reCLM (exp (-I * ((s u : ℂ) - 1)))) =
        ∫ u in (0 : ℝ)..1, Real.cos (s u - 1) from intervalIntegral.integral_congr fun u _ ↦ by
        rw [Complex.reCLM_apply, show -I * ((s u : ℂ) - 1) = ((-(s u - 1) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable
      (by fun_prop) 0 1) (fun u hu ↦ Real.cos_pos_of_mem_Ioo ?_) zero_lt_one
    have := Real.one_le_sqrt.mpr (by linarith [sq_nonneg u] : 1 ≤ 1 + u ^ 2)
    have := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hu.1.le, hu.2.le] : 1 + u ^ 2 < 2 ^ 2)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  intro h
  have hnz : ∫ u in (0 : ℝ)..1,
      perturbKernelG1 1 (u : ℂ) * (Real.cos (u * (1 * 0)) : ℂ) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl _ hre
  have hn := congrArg norm (mul_right_cancel₀ hnz h)
  rw [one_mul, show (-I * 1 * 1 : ℂ) = ((-1 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hn
  linarith [div_lt_one Real.pi_pos |>.mpr (by linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi)]

/-- Exact $u = p / m$ change of variables for `salpeterG2Reg` (`0 < m`, `0 < eps`). -/
theorem salpeterG2Reg_eq_changeOfVar {m : ℝ} (hm : 0 < m) {eps : ℝ} (_heps : 0 < eps)
    (x t : ℝ) :
    salpeterG2Reg m eps x t = ((m : ℂ) / (Real.pi : ℂ)) * exp (((eps : ℂ) + I * (t : ℂ)) *
      (m : ℂ)) * ∫ u in Ioi (1 : ℝ), exp (-((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) * (u : ℂ)) *
        perturbKernelG2 ((m : ℂ) * ((t : ℂ) - I * (eps : ℂ))) ((u : ℂ)⁻¹) *
        (Real.cos (u * (m * x)) : ℂ) := by
  have hc := MeasureTheory.integral_comp_mul_left_Ioi (salpeterCosIntegrand m eps x t) 1 hm
  rw [mul_one, real_smul, ofReal_inv] at hc
  rw [salpeterG2Reg_apply]; simp_rw [salpeterG2_integrand_eq]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hm.le),
    ((eq_inv_mul_iff_mul_eq₀ (ofReal_ne_zero.mpr hm.ne')).mp hc).symm, ← mul_assoc,
    show (1 / (Real.pi : ℂ)) * (m : ℂ) = (m : ℂ) / (Real.pi : ℂ) by ring, mul_assoc]
  congr 1; rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu; let a := Real.sqrt (1 + u⁻¹ ^ 2)
  have hdiff : u⁻¹ / (a + 1) = Real.sqrt (1 + u ^ 2) - u := by
    rw [show Real.sqrt (1 + u ^ 2) = u * a from by
      rw [show 1 + u ^ 2 = u ^ 2 * (1 + u⁻¹ ^ 2) by field_simp [hu0.ne']; ring,
        Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu0.le], show u * a - u = u * (a - 1) by ring,
      div_eq_iff (by positivity : a + 1 ≠ 0), mul_assoc, mul_comm (a - 1), ← sq_sub_sq,
      Real.sq_sqrt (by positivity)]; field_simp [hu0.ne']; ring
  dsimp [salpeterCosIntegrand]; rw [perturbKernelG2_apply,
    show sqrtOneAddSq ((u : ℂ)⁻¹) = (a : ℂ) by rw [← Complex.ofReal_inv, sqrtOneAddSq_ofReal],
    show -I * ((m : ℂ) * ((t : ℂ) - I * (eps : ℂ))) * (u : ℂ)⁻¹ / ((a : ℂ) + 1) =
      (-I * ((t : ℂ) - I * (eps : ℂ))) * (m : ℂ) * ((u⁻¹ / (a + 1) : ℝ) : ℂ) by push_cast; ring,
    hdiff, salpeterHamiltonian_apply, sqrt_sq_add_mul_sq hm.le, show m * u * x = u * (m * x) by
      ring, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]; congr 2
  simp only [Complex.ofReal_sub]; push_cast
  linear_combination -(eps : ℂ) * (m : ℂ) * ((Real.sqrt (1 + u ^ 2) : ℂ) - (u : ℂ)) * I_sq

/-! ### Part 2: `perturbKernelG1` Analyticity, Derivatives (`Eq:AB1`), and Taylor Series -/

private lemma one_add_sq_mem_slitPlane {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    1 + ε ^ 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
  rw [mem_ball_zero_iff] at hε; rw [Complex.add_re, Complex.one_re]
  have hn : ‖ε ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg ε]
  linarith [(abs_lt.mp ((Complex.abs_re_le_norm (ε ^ 2)).trans_lt hn)).1]
theorem analyticOnNhd_sqrtOneAddSq_ball : AnalyticOnNhd ℂ sqrtOneAddSq (Metric.ball (0 : ℂ) 1) := by
  rw [show sqrtOneAddSq = fun z : ℂ ↦ (1 + z ^ 2) ^ (1 / 2 : ℂ) from funext sqrtOneAddSq_apply]
  exact ((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).cpow analyticOnNhd_const)
    fun _ hz ↦ one_add_sq_mem_slitPlane hz
private lemma sqrtOneAddSq_sq {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    sqrtOneAddSq ε ^ 2 = 1 + ε ^ 2 := by
  rw [sqrtOneAddSq_apply, sq, ← Complex.cpow_add _ _
    (Complex.slitPlane_ne_zero (one_add_sq_mem_slitPlane hε))]; norm_num
theorem perturbKernelG1_neg (y eps : ℂ) : perturbKernelG1 y (-eps) = perturbKernelG1 y eps := by
  simp [perturbKernelG1_apply, sqrtOneAddSq_apply]
theorem analyticOnNhd_perturbKernelG1 (y : ℂ) :
    AnalyticOnNhd ℂ (perturbKernelG1 y) (Metric.ball (0 : ℂ) 1) := by
  rw [show perturbKernelG1 y = fun ε ↦ exp (-I * y * (sqrtOneAddSq ε - 1)) from
    funext (perturbKernelG1_apply y)]
  exact (analyticOnNhd_const.mul (analyticOnNhd_sqrtOneAddSq_ball.sub analyticOnNhd_const)).cexp
theorem iteratedDeriv_odd_perturbKernelG1_zero (y : ℂ) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (perturbKernelG1 y) 0 = 0 := by
  have hc := iteratedDeriv_comp_neg (2 * k + 1) (perturbKernelG1 y) 0
  rw [show (fun ε ↦ perturbKernelG1 y (-ε)) = perturbKernelG1 y from funext
    (perturbKernelG1_neg y), neg_zero, smul_eq_mul, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul] at hc
  exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hc)).resolve_left
    two_ne_zero
private lemma analyticAt_isBigO_one {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    F =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) := IsBigO.of_bound (‖F 0‖ + 1) <| by
  filter_upwards [hF.continuousAt.norm.tendsto (Iio_mem_nhds (lt_add_one ‖F 0‖))] with _ h
  simpa using h.le
private lemma natCast_le_analyticOrderAt_of_isBigO_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    {N : ℕ} (hO : g =O[𝓝 0] (fun ε : ℂ ↦ ε ^ N)) : (N : ℕ∞) ≤ analyticOrderAt g 0 := by
  cases hord : analyticOrderAt g 0 with
  | top => simp
  | coe m =>
    norm_cast; by_contra! hm
    obtain ⟨F, hFa, hF0, hFeq⟩ := hg.analyticOrderAt_eq_natCast.mp hord
    obtain ⟨C, _, hCb⟩ := hO.exists_pos
    have hc : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hF0 (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto (hFa.continuousAt.norm.tendsto.comp
      hc) (by simpa [zero_pow (Nat.sub_ne_zero_of_lt hm)] using
        ((continuous_pow (N - m)).tendsto 0 |>.const_mul C).mono_left nhdsWithin_le_nhds) ?_))
    filter_upwards [self_mem_nhdsWithin, hc.eventually hFeq, hc.eventually hCb.bound] with
      t ht hfg hbd
    exact le_of_mul_le_mul_left (by
      simpa [hfg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
        mul_left_comm, ← pow_add, Nat.add_sub_of_le hm.le] using hbd) (pow_pos ht m)
private lemma isBigO_pow_succ_of_deriv {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0)
    {N : ℕ} (hF' : deriv F =O[𝓝 0] (fun ε : ℂ ↦ ε ^ N)) :
    F =O[𝓝 0] (fun ε : ℂ ↦ ε ^ (N + 1)) := by
  obtain ⟨G, hGa, hGeq⟩ := (natCast_le_analyticOrderAt hF).mp <| by
    rw [Nat.cast_add_one]; exact (analyticOrderAt_deriv_ge_iff hF hF0).mp
      (natCast_le_analyticOrderAt_of_isBigO_pow hF.deriv hF')
  exact ((isBigO_refl (fun ε : ℂ ↦ ε ^ (N + 1)) (𝓝 0)).mul (analyticAt_isBigO_one hGa)).congr'
    (hGeq.mono fun _ hε ↦ by simpa using hε.symm) (Eventually.of_forall fun _ ↦ mul_one _)
private lemma iteratedDeriv_eq_of_sub_sum_isBigO {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {N : ℕ}
    (c : ℕ → ℂ)
    (hO : (fun ε : ℂ ↦ f ε - ∑ i ∈ Finset.range N, c i * ε ^ i) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ N))
    {k : ℕ} (hk : k < N) : iteratedDeriv k f 0 = (k ! : ℂ) * c k := by
  let P : ℂ → ℂ := fun ε ↦ ∑ i ∈ Finset.range N, c i * ε ^ i
  have hP : AnalyticAt ℂ P 0 := Finset.analyticAt_fun_sum _ fun _ _ ↦ by fun_prop
  have hall := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hP)).mp
    (natCast_le_analyticOrderAt_of_isBigO_pow (hf.sub hP) hO) k hk
  rw [show iteratedDeriv k (f - P) 0 = iteratedDeriv k (fun ε ↦ f ε - P ε) 0 from rfl,
    iteratedDeriv_fun_sub hf.contDiffAt hP.contDiffAt, sub_eq_zero] at hall
  rw [hall]; simp (disch := fun_prop) only [P, iteratedDeriv_fun_sum, iteratedDeriv_const_mul,
    iteratedDeriv_fun_pow_zero]; simp [hk, mul_comm]
private lemma sum_diag_eq_double_sum (A B : ℕ → ℂ) (ε : ℂ) (M : ℕ) :
    ∑ j ∈ Finset.range M, (∑ k ∈ Finset.range (j + 1), A k * B (j - k)) * ε ^ j =
      ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range (M - k), A k * B l * ε ^ (k + l) := by
  induction M with
  | zero => simp
  | succ M ih =>
    conv_rhs => rw [Finset.sum_range_succ, show M + 1 - M = 1 by omega, Finset.sum_range_one]
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_mul, Finset.sum_mul, add_zero,
      Nat.sub_self]; simp_rw [mul_assoc, ← add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkM := Finset.mem_range.mp hk
    rw [show M + 1 - k = (M - k) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_of_le hkM.le]
private lemma cexp_sub_poly_isBigO_pow {v : ℂ → ℂ} {N : ℕ} (hN : 1 ≤ N) (c q : ℕ → ℂ)
    (hq0 : q 0 = 0) (hc0 : c 0 = 1)
    (hvq : (fun ε : ℂ ↦ v ε - ∑ k ∈ Finset.range N, q k * ε ^ k) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ N))
    (hrec : ∀ j < N - 1, ((j + 1 : ℕ) : ℂ) * c (j + 1) =
      ∑ k ∈ Finset.range (j + 1), ((k + 1 : ℕ) : ℂ) * q (k + 1) * c (j - k)) :
    (fun ε : ℂ ↦ exp (v ε) - ∑ i ∈ Finset.range N, c i * ε ^ i) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ N) := by
  rcases N with _ | M; · omega
  let P : ℂ → ℂ := fun ε ↦ ∑ i ∈ Finset.range (M + 1), c i * ε ^ i
  let Q : ℂ → ℂ := fun ε ↦ ∑ k ∈ Finset.range (M + 1), q k * ε ^ k
  let A : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ) * q (k + 1)
  have hpd (a : ℕ → ℂ) (ε : ℂ) : deriv (fun z ↦ ∑ i ∈ Finset.range (M + 1), a i * z ^ i) ε =
      ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℂ) * a (j + 1) * ε ^ j := by
    rw [(HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i ε).const_mul (a i)).deriv,
      Finset.sum_range_succ']; simpa using Finset.sum_congr rfl fun _ _ ↦ by ring
  have hid (ε : ℂ) : deriv P ε - deriv Q ε * P ε = -(ε ^ M * ∑ k ∈ Finset.range M,
      ∑ l ∈ Finset.range (k + 1), A k * c (M - k + l) * ε ^ l) := by
    rw [hpd c ε, hpd q ε, Finset.sum_mul, (Finset.sum_congr rfl fun j hj ↦ by
        rw [hrec j (Finset.mem_range.mp hj)]).trans (sum_diag_eq_double_sum A c ε M),
      show ∑ i ∈ Finset.range M, A i * ε ^ i * P ε = (∑ k ∈ Finset.range M,
        ∑ l ∈ Finset.range (M - k), A k * c l * ε ^ (k + l)) + ε ^ M * ∑ k ∈ Finset.range M,
        ∑ l ∈ Finset.range (k + 1), A k * c (M - k + l) * ε ^ l from by
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkM := Finset.mem_range.mp hk
      dsimp [P]; rw [Finset.mul_sum, show M + 1 = (M - k) + (k + 1) by omega, Finset.sum_range_add]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_
      · rw [pow_add]; ring
      · rw [show A k * ε ^ k * (c (M - k + l) * ε ^ (M - k + l)) = A k * c (M - k + l) *
          (ε ^ k * ε ^ (M - k + l)) by ring, ← pow_add,
          show k + (M - k + l) = M + l by omega, pow_add]; ring]; ring
  have hP : AnalyticAt ℂ P 0 := Finset.analyticAt_fun_sum _ fun _ _ ↦ by fun_prop
  have hQ : AnalyticAt ℂ Q 0 := Finset.analyticAt_fun_sum _ fun _ _ ↦ by fun_prop
  have hode : (fun ε : ℂ ↦ deriv P ε - deriv Q ε * P ε) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ M) :=
    ((isBigO_refl (fun ε : ℂ ↦ ε ^ M) (𝓝 0)).mul (analyticAt_isBigO_one (by fun_prop :
      AnalyticAt ℂ (fun ε : ℂ ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range (k + 1),
        A k * c (M - k + l) * ε ^ l) 0))).neg_left.congr'
      (Eventually.of_forall fun ε ↦ by simp [hid]) (Eventually.of_forall fun _ ↦ mul_one _)
  have hF := isBigO_pow_succ_of_deriv (F := fun ε ↦ P ε * exp (-Q ε) - 1)
    ((hP.mul hQ.neg.cexp).sub analyticAt_const) (by simp [P, Q, Finset.sum_range_succ', hc0, hq0])
    ((hode.mul (analyticAt_isBigO_one hQ.neg.cexp)).congr' (Eventually.of_forall fun ε ↦
      ((((by fun_prop : Differentiable ℂ P).differentiableAt.hasDerivAt (x := ε)).mul
        ((by fun_prop : Differentiable ℂ Q).differentiableAt.hasDerivAt (x := ε)).neg.cexp
        |>.sub_const 1).deriv.trans (by dsimp; ring)).symm)
      (Eventually.of_forall fun _ ↦ mul_one _))
  have hexp : (fun ε : ℂ ↦ exp (v ε - Q ε) - 1) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ (M + 1)) := by
    have h1 := (Complex.exp_sub_sum_range_isBigO_pow 1).comp_tendsto (hvq.trans_tendsto (by
      simpa [zero_pow (Nat.succ_ne_zero M)] using
        (continuous_pow (M + 1) : Continuous fun ε : ℂ ↦ ε ^ (M + 1)).tendsto 0))
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Function.comp_def] at h1; exact h1.trans hvq
  exact ((analyticAt_isBigO_one hQ.cexp).mul (hexp.sub hF)).congr' (Eventually.of_forall fun ε ↦ by
    dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    simp_rw [mul_sub]; rw [mul_one, ← exp_add, show Q ε + (v ε - Q ε) = v ε by ring,
      mul_left_comm (exp (Q ε)), ← exp_add, add_neg_cancel, exp_zero, mul_one]; ring)
    (Eventually.of_forall fun _ ↦ one_mul _)

private lemma sqrtOneAddSq_sub_poly_isBigO : (fun ε : ℂ ↦ sqrtOneAddSq ε -
    (1 + ε ^ 2 / 2 - ε ^ 4 / 8 + ε ^ 6 / 16 - 5 * ε ^ 8 / 128)) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ 10) := by
  let P : ℂ → ℂ := fun ε ↦ 1 + ε ^ 2 / 2 - ε ^ 4 / 8 + ε ^ 6 / 16 - 5 * ε ^ 8 / 128
  let R : ℂ → ℂ := fun ε ↦ -7 / 128 + 7 / 512 * ε ^ 2 - 5 / 1024 * ε ^ 4 + 25 / 16384 * ε ^ 6
  have hden : ∀ᶠ ε : ℂ in 𝓝 0, (1 / 2 : ℝ) ≤ ‖sqrtOneAddSq ε + P ε‖ :=
    ((show Tendsto (fun ε : ℂ ↦ ‖sqrtOneAddSq ε + P ε‖) (𝓝 0) (𝓝 2) from by
      rw [← show ‖sqrtOneAddSq 0 + P 0‖ = 2 by rw [sqrtOneAddSq_apply]; simp [P]; norm_num]
      exact ((analyticOnNhd_sqrtOneAddSq_ball 0 (mem_ball_self one_pos)).continuousAt.add
        (by fun_prop)).norm.tendsto).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 2)))
  have hinv : (fun ε : ℂ ↦ (sqrtOneAddSq ε + P ε)⁻¹) =O[𝓝 0] fun _ : ℂ ↦ (1 : ℂ) :=
    IsBigO.of_bound 2 (hden.mono fun ε hε ↦ by
      rw [norm_one, mul_one, norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  refine ((((isBigO_refl (fun ε : ℂ ↦ ε ^ 10) (𝓝 0)).mul (analyticAt_isBigO_one (by fun_prop :
    AnalyticAt ℂ R 0))).neg_left).mul hinv).congr' (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos, hden] with ε hε hden
      have hne : sqrtOneAddSq ε + P ε ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [show sqrtOneAddSq ε - P ε = (sqrtOneAddSq ε ^ 2 - P ε ^ 2) * (sqrtOneAddSq ε + P ε)⁻¹
        by field_simp [hne]; ring, sqrtOneAddSq_sq hε]; dsimp only [P, R]; ring)
      (Eventually.of_forall fun _ ↦ by simp)
private def g1Coeff (y : ℂ) : ℕ → ℂ
  | 0 => 1 | 2 => (-I * y) / 2 | 4 => 3 * y * (I - y) / 24
  | 6 => 15 * y * (-3 * I + 3 * y + I * y ^ 2) / 720
  | 8 => 105 * y * (15 * I - 15 * y - 6 * I * y ^ 2 + y ^ 3) / 40320 | _ => 0
private def g1ExpQ (y : ℂ) : ℕ → ℂ
  | 2 => (-I * y) / 2 | 4 => -(-I * y) / 8 | 6 => (-I * y) / 16 | 8 => -5 * (-I * y) / 128
  | _ => 0
private lemma g1_deriv_eq (y : ℂ) {n : ℕ} (hn : n < 10) :
    iteratedDeriv n (perturbKernelG1 y) 0 = (n ! : ℂ) * g1Coeff y n := by
  have hvq : (fun ε : ℂ ↦ -I * y * (sqrtOneAddSq ε - 1) -
      ∑ k ∈ Finset.range 10, g1ExpQ y k * ε ^ k) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ 10) :=
    (sqrtOneAddSq_sub_poly_isBigO.const_mul_left (-I * y)).congr' (Eventually.of_forall fun ε ↦ by
      simp [Finset.sum_range_succ, g1ExpQ]; ring) (Eventually.of_forall fun _ ↦ rfl)
  exact iteratedDeriv_eq_of_sub_sum_isBigO (analyticOnNhd_perturbKernelG1 y 0
    (mem_ball_self one_pos)) (g1Coeff y) ((cexp_sub_poly_isBigO_pow (by omega : 1 ≤ 10)
      (g1Coeff y) (g1ExpQ y) rfl rfl hvq fun j hj ↦ by
        interval_cases j <;> simp [Finset.sum_range_succ, g1Coeff, g1ExpQ] <;> ring_nf <;>
          simp [Complex.I_sq] <;> ring).congr'
      (Eventually.of_forall fun _ ↦ by rw [perturbKernelG1_def])
      (Eventually.of_forall fun _ ↦ rfl)) hn

/-- Exact Taylor derivatives of `perturbKernelG1` at `0` for `n = 0, 2, 4, 6, 8`. -/
theorem perturbKernelG1_iteratedDeriv_zero (y : ℂ) :
    iteratedDeriv 0 (perturbKernelG1 y) 0 = 1 := by simp
theorem perturbKernelG1_iteratedDeriv_two (y : ℂ) :
    iteratedDeriv 2 (perturbKernelG1 y) 0 = -I * y := by
  rw [g1_deriv_eq y (by omega)]; simp [g1Coeff, Nat.factorial]; ring
theorem perturbKernelG1_iteratedDeriv_four (y : ℂ) :
    iteratedDeriv 4 (perturbKernelG1 y) 0 = 3 * y * (I - y) := by
  rw [g1_deriv_eq y (by omega)]; norm_num [g1Coeff, Nat.factorial]; ring
theorem perturbKernelG1_iteratedDeriv_six (y : ℂ) :
    iteratedDeriv 6 (perturbKernelG1 y) 0 = 15 * y * (-3 * I + 3 * y + I * y ^ 2) := by
  rw [g1_deriv_eq y (by omega)]; norm_num [g1Coeff, Nat.factorial]; ring
theorem perturbKernelG1_iteratedDeriv_eight (y : ℂ) : iteratedDeriv 8 (perturbKernelG1 y) 0 =
    105 * y * (15 * I - 15 * y - 6 * I * y ^ 2 + y ^ 3) := by
  rw [g1_deriv_eq y (by omega)]; norm_num [g1Coeff, Nat.factorial]; ring

/-- **Refuted source claim**: printed `g₁^{(8)}(y)` disagrees with `iteratedDeriv 8` at `0`. -/
theorem erratum_appx3_g1_deriv8_of_real {y : ℝ} (hy : y ≠ 0) :
    iteratedDeriv 8 (perturbKernelG1 (y : ℂ)) 0 ≠
      15 * (y : ℂ) * (15 * I + 15 * (y : ℂ) - 6 * I * (y : ℂ) ^ 2 + (y : ℂ) ^ 3) := by
  rw [perturbKernelG1_iteratedDeriv_eight]; intro h
  have h0 : 15 * I - 20 * (y : ℂ) - 6 * I * (y : ℂ) ^ 2 + (y : ℂ) ^ 3 = 0 :=
    (mul_eq_zero.mp (by linear_combination h : (90 : ℂ) * (y : ℂ) * (15 * I - 20 * (y : ℂ) -
      6 * I * (y : ℂ) ^ 2 + (y : ℂ) ^ 3) = 0)).resolve_left (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr hy))
  have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
  simp [← Complex.ofReal_pow] at h1 h2; exact hy (by nlinarith)
theorem erratum_appx3_g1_deriv8_at_one : iteratedDeriv 8 (perturbKernelG1 1) 0 ≠
    15 * (1 : ℂ) * (15 * I + 15 * 1 - 6 * I * 1 ^ 2 + 1 ^ 3) := by
  simpa using erratum_appx3_g1_deriv8_of_real one_ne_zero
private lemma hasSum_of_analyticOnNhd_ball {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n ! : ℂ)) * ε ^ n) (f ε) := by
  rw [mem_ball_zero_iff] at hε; let R : ℝ≥0 := ⟨(‖ε‖ + 1) / 2, by positivity⟩
  have hεR : ‖ε‖ < (R : ℝ) := by change ‖ε‖ < (‖ε‖ + 1) / 2; linarith
  have hb := (hf.differentiableOn.mono (Metric.closedBall_subset_ball (by
    change (‖ε‖ + 1) / 2 < 1; linarith : (R : ℝ) < 1))).hasFPowerSeriesOnBall
    (by exact_mod_cast (norm_nonneg ε).trans_lt hεR)
  have hsum := hb.hasSum (mem_eball_zero_iff.mpr (by exact_mod_cast hεR))
  rw [zero_add, hb.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hf 0 (mem_ball_self one_pos)).hasFPowerSeriesAt] at hsum
  exact hsum.congr_fun fun n ↦ by simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, mul_comm (ε ^ n)]
private lemma hasSum_intervalIntegral_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (f : ℕ → ℝ → E) (hc : ∀ k, Continuous (f k)) {M : ℕ → ℝ}
    (hM : Summable M) (hbd : ∀ k, ∀ u ∈ Set.Icc 0 r, ‖f k u‖ ≤ M k) :
    HasSum (fun k ↦ ∫ u in (0 : ℝ)..r, f k u) (∫ u in (0 : ℝ)..r, ∑' k, f k u) :=
  intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := r)
    (f := fun k ↦ ⟨f k, hc k⟩) <| hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      ContinuousMap.norm_le _ ((norm_nonneg (f k 0)).trans (hbd k 0 ⟨le_rfl, hr⟩)) |>.mpr
        fun ⟨u, hu⟩ ↦ hbd k u (Set.uIcc_of_le hr ▸ hu)
theorem hasSum_perturbKernelG1 (y : ℂ) {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)) * ε ^ n)
      (perturbKernelG1 y ε) := hasSum_of_analyticOnNhd_ball (analyticOnNhd_perturbKernelG1 y) hε

/-! #### Closed-Disk `ℓ¹` Taylor Bounds for `(1 + ε²)^(1/2)` and `exp(w v(ε))` -/
private noncomputable def binomHalf (k : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) k
private lemma binomHalf_succ (k : ℕ) :
    binomHalf (k + 1) = binomHalf k * ((1 / 2 - (k : ℝ)) / ((k : ℝ) + 1)) := by
  have h := Ring.choose_smul_choose (1 / 2 : ℝ) (n := k + 1) (k := k) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul] at h
  have hnz : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast at h; rw [binomHalf, binomHalf]; field_simp [hnz]; linarith
private lemma neg_one_pow_mul_binomHalf_nonpos (k : ℕ) :
    (-1 : ℝ) ^ (k + 1) * binomHalf (k + 1) ≤ 0 := by
  induction k with
  | zero => norm_num [binomHalf, Ring.choose_one_right]
  | succ k ih =>
    rw [binomHalf_succ (k + 1), pow_succ']
    have hfac : (0 : ℝ) ≤ ((k + 1 : ℝ) - 1 / 2) / ((k + 1 : ℝ) + 1) :=
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    rw [show -1 * (-1 : ℝ) ^ (k + 1) * (binomHalf (k + 1) * ((1 / 2 - ((k + 1 : ℕ) : ℝ)) /
      (((k + 1 : ℕ) : ℝ) + 1))) = ((-1 : ℝ) ^ (k + 1) * binomHalf (k + 1)) *
      (((k + 1 : ℝ) - 1 / 2) / ((k + 1 : ℝ) + 1)) by push_cast; ring]
    exact mul_nonpos_of_nonpos_of_nonneg ih hfac
private lemma summable_abs_binomHalf_succ :
    Summable (fun k : ℕ ↦ |binomHalf (k + 1)|) ∧ (∑' k : ℕ, |binomHalf (k + 1)|) ≤ 1 := by
  have hpart (N : ℕ) : ∑ k ∈ Finset.range N, |binomHalf (k + 1)| ≤ 1 := by
    have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∑ k ∈ Finset.range N, |binomHalf (k + 1)| * t ^ (k + 1) ≤ 1 := fun t ⟨ht0, ht1⟩ ↦ by
      have hnt : (-t : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_neg, Real.eNorm_of_nonneg ht0.le]
        exact ENNReal.ofReal_lt_one.mpr ht1
      have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hnt
      simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
        Finset.card_fin] at hs
      have hs1 := (hasSum_nat_add_iff' 1 (f := fun n ↦ binomHalf n * (-t) ^ n)).mpr hs
      simp only [Finset.sum_range_one, pow_zero, mul_one] at hs1
      have hs' : HasSum (fun k : ℕ ↦ |binomHalf (k + 1)| * t ^ (k + 1))
          (1 - (1 - t) ^ (1 / 2 : ℝ)) := by
        rw [show (1 - (1 - t) ^ (1 / 2 : ℝ)) = -((1 + -t) ^ (1 / 2 : ℝ) - binomHalf 0) by
          simp [binomHalf]; ring]
        refine (hs1.neg).congr_fun fun k ↦ ?_
        have hsign : (-1 : ℝ) ^ (k + 1) * binomHalf (k + 1) = -|binomHalf (k + 1)| := by
          linarith [abs_of_nonpos (neg_one_pow_mul_binomHalf_nonpos k),
            show |(-1 : ℝ) ^ (k + 1) * binomHalf (k + 1)| = |binomHalf (k + 1)| by simp [abs_mul]]
        rw [show (-t : ℝ) = (-1 : ℝ) * t by ring, mul_pow]
        linear_combination t ^ (k + 1) * hsign
      have hsum_le := hs'.summable.sum_le_tsum (Finset.range N)
        (fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg ht0.le _))
      rw [hs'.tsum_eq] at hsum_le; linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 - t) (1 / 2 : ℝ)]
    exact le_of_tendsto (by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ ∑ k ∈ Finset.range N,
      |binomHalf (k + 1)| * t ^ (k + 1)).tendsto 1).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle)
  exact ⟨summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart⟩
private noncomputable def cPow (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ k ∈ Finset.range (n + 1), cPow c m k * c (n - k)
private lemma cPow_eq_zero_of_lt {c : ℕ → ℂ} (hc0 : c 0 = 0) :
    ∀ m n : ℕ, n < m → cPow c m n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n, h => Finset.sum_eq_zero fun k hk ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hlt | rfl
    · rw [cPow_eq_zero_of_lt hc0 m k (by omega), zero_mul]
    · rw [Nat.sub_self, hc0, mul_zero]
private lemma sum_norm_cPow_le (c : ℕ → ℂ) (m N : ℕ) :
    ∑ n ∈ Finset.range N, ‖cPow c m n‖ ≤ (∑ n ∈ Finset.range N, ‖c n‖) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]; rcases N with _ | N; · simp
    · rw [Finset.sum_eq_single 0] <;> simp [cPow]
  | succ m ih =>
    calc ∑ n ∈ Finset.range N, ‖cPow c (m + 1) n‖
        ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖cPow c m k‖ * ‖c (n - k)‖ :=
          Finset.sum_le_sum fun n _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
            (norm_mul _ _).le)
      _ = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (N - k), ‖cPow c m k‖ * ‖c l‖ := by
          have h := sum_diag_eq_double_sum (fun k ↦ (‖cPow c m k‖ : ℂ)) (fun l ↦ (‖c l‖ : ℂ)) 1 N
          simp only [one_pow, mul_one] at h; exact_mod_cast congrArg Complex.re h
      _ ≤ ∑ k ∈ Finset.range N, ‖cPow c m k‖ * (∑ l ∈ Finset.range N, ‖c l‖) :=
          Finset.sum_le_sum fun k _ ↦ (by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N k))
                fun _ _ _ ↦ norm_nonneg _) (norm_nonneg _))
      _ ≤ (∑ n ∈ Finset.range N, ‖c n‖) ^ (m + 1) := by
          rw [← Finset.sum_mul, pow_succ]
          exact mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
private lemma summable_norm_cPow {c : ℕ → ℂ} (hcsum : Summable (fun n ↦ ‖c n‖))
    (hcle : (∑' n : ℕ, ‖c n‖) ≤ 1) (m : ℕ) :
    Summable (fun n ↦ ‖cPow c m n‖) ∧ (∑' n : ℕ, ‖cPow c m n‖) ≤ 1 :=
  have hpart (N : ℕ) : ∑ n ∈ Finset.range N, ‖cPow c m n‖ ≤ 1 :=
    (sum_norm_cPow_le c m N).trans (pow_le_one₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      ((hcsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hcle))
  ⟨summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hpart⟩
private lemma hasSum_cPow_mul_pow {c : ℕ → ℂ} (hcsum : Summable (fun n ↦ ‖c n‖))
    (hcle : (∑' n : ℕ, ‖c n‖) ≤ 1) {ε : ℂ} (hε : ‖ε‖ ≤ 1) (m : ℕ) :
    HasSum (fun n : ℕ ↦ cPow c m n * ε ^ n) ((∑' n : ℕ, c n * ε ^ n) ^ m) := by
  have hbd {a : ℕ → ℂ} (ha : Summable (fun n ↦ ‖a n‖)) : Summable (fun n ↦ ‖a n * ε ^ n‖) :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ (by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε))
  induction m with
  | zero =>
    rw [pow_zero, show (fun n : ℕ ↦ cPow c 0 n * ε ^ n) = fun n ↦ if n = 0 then (1 : ℂ) else 0
      from funext fun n ↦ by rcases n with _ | n <;> simp [cPow]]; exact hasSum_ite_eq 0 (1 : ℂ)
  | succ m ih =>
    have hm_eps := hbd (summable_norm_cPow hcsum hcle m).1
    have hprod : Summable (fun p : ℕ × ℕ ↦ (cPow c m p.1 * ε ^ p.1) * (c p.2 * ε ^ p.2)) :=
      (hm_eps.mul_of_nonneg (hbd hcsum) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).of_norm_bounded (fun p ↦ by rw [norm_mul])
    have hcauchy := hm_eps.of_norm.tsum_mul_tsum_eq_tsum_sum_range (hbd hcsum).of_norm hprod
    have hcongr (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (cPow c m k * ε ^ k) *
        (c (n - k) * ε ^ (n - k)) = cPow c (m + 1) n * ε ^ n := by
      simp only [cPow, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show ε ^ n = ε ^ k * ε ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]; ring
    rw [ih.tsum_eq, ← pow_succ] at hcauchy; rw [hcauchy, tsum_congr hcongr]
    exact (hbd (summable_norm_cPow hcsum hcle (m + 1)).1).of_norm.hasSum
private noncomputable def l1ExpCoeff (c : ℕ → ℂ) (w : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), (w ^ m / (m ! : ℂ)) * cPow c m n
private lemma sum_norm_l1ExpCoeff_le {c : ℕ → ℂ} (hcsum : Summable (fun n ↦ ‖c n‖))
    (hcle : (∑' n : ℕ, ‖c n‖) ≤ 1) (w : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖l1ExpCoeff c w n‖ ≤ Real.exp ‖w‖ := by
  calc ∑ n ∈ Finset.range N, ‖l1ExpCoeff c w n‖
      ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), (‖w‖ ^ m / (m ! : ℝ)) * ‖cPow c m n‖ :=
        Finset.sum_le_sum fun n _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast])
    _ ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (‖w‖ ^ m / (m ! : ℝ)) * ‖cPow c m n‖ :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
          fun _ _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
    _ = ∑ m ∈ Finset.range N, (‖w‖ ^ m / (m ! : ℝ)) * ∑ n ∈ Finset.range N, ‖cPow c m n‖ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ m ∈ Finset.range N, ‖w‖ ^ m / (m ! : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        simpa using mul_le_mul_of_nonneg_left ((sum_norm_cPow_le c m N).trans (pow_le_one₀
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ((hcsum.sum_le_tsum (Finset.range N)
            fun _ _ ↦ norm_nonneg _).trans hcle))) (by positivity)
    _ ≤ Real.exp ‖w‖ := Real.sum_le_exp_of_nonneg (norm_nonneg w) N
private lemma hasSum_l1ExpCoeff {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hcsum : Summable (fun n ↦ ‖c n‖)) (hcle : (∑' n : ℕ, ‖c n‖) ≤ 1) (w : ℂ)
    (hasum : Summable (fun n ↦ ‖l1ExpCoeff c w n‖)) {ε : ℂ} (hε : ε ∈ Metric.closedBall (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ l1ExpCoeff c w n * ε ^ n) (exp (w * ∑' n : ℕ, c n * ε ^ n)) := by
  rw [mem_closedBall_zero_iff] at hε
  let F : ℕ → ℕ → ℂ := fun m n ↦ (w ^ m / (m ! : ℂ)) * cPow c m n * ε ^ n
  have hF_bd (m n : ℕ) : ‖F m n‖ ≤ (‖w‖ ^ m / (m ! : ℝ)) * ‖cPow c m n‖ := by
    dsimp only [F]; rw [norm_mul, norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hε)
  have hF_row (m : ℕ) : Summable (fun n ↦ ‖F m n‖) :=
    ((summable_norm_cPow hcsum hcle m).1.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (hF_bd m)
  have hF_col : Summable (fun m ↦ ∑' n : ℕ, ‖F m n‖) :=
    (Real.summable_pow_div_factorial ‖w‖).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ by
        have hm := summable_norm_cPow hcsum hcle m
        have h1 := (hF_row m).tsum_le_tsum (hF_bd m) (hm.1.mul_left (‖w‖ ^ m / (m ! : ℝ)))
        rw [tsum_mul_left] at h1; exact h1.trans (mul_le_of_le_one_right (by positivity) hm.2)
  have hF_zero (n m : ℕ) (hm : m ∉ Finset.range (n + 1)) : F m n = 0 := by
    simp [F, cPow_eq_zero_of_lt hc0 m n (by simpa [Finset.mem_range] using hm)]
  have hcol (n : ℕ) : ∑' m : ℕ, F m n = l1ExpCoeff c w n * ε ^ n := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun m hm ↦ hF_zero n m hm)]
    simp only [F, l1ExpCoeff, Finset.sum_mul]
  have hrow (m : ℕ) : ∑' n : ℕ, F m n = (w ^ m / (m ! : ℂ)) * (∑' n : ℕ, c n * ε ^ n) ^ m := by
    rw [show (fun n ↦ F m n) = fun n ↦ (w ^ m / (m ! : ℂ)) * (cPow c m n * ε ^ n) from
      funext fun n ↦ by dsimp only [F]; ring, tsum_mul_left,
      (hasSum_cPow_mul_pow hcsum hcle hε m).tsum_eq]
  have ha_eps : Summable (fun n ↦ l1ExpCoeff c w n * ε ^ n) := hasum.of_norm_bounded fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε)
  have hF_prod : Summable (Function.uncurry F) :=
    ((summable_prod_of_nonneg (fun p : ℕ × ℕ ↦ norm_nonneg (F p.1 p.2))).mpr
      ⟨hF_row, hF_col⟩).of_norm
  rw [ha_eps.hasSum_iff, tsum_congr fun n ↦ (hcol n).symm, hF_prod.tsum_comm'
    (fun m ↦ (hF_row m).of_norm) fun n ↦ summable_of_ne_finset_zero (hF_zero n),
    tsum_congr hrow, Complex.exp_eq_exp_ℂ]
  exact ((NormedSpace.expSeries_div_hasSum_exp (w * ∑' n : ℕ, c n * ε ^ n)).congr_fun
    fun m ↦ by rw [mul_pow, mul_div_right_comm]).tsum_eq
private lemma summable_norm_taylor_of_l1_exp {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hcsum : Summable (fun n ↦ ‖c n‖)) (hcle : (∑' n : ℕ, ‖c n‖) ≤ 1) (w : ℂ) {v f : ℂ → ℂ}
    (hv : ∀ ε ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * ε ^ n) (v ε))
    (hf : ∀ ε ∈ Metric.ball (0 : ℂ) 1, f ε = exp (w * v ε)) (hf_an : AnalyticAt ℂ f 0) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n ! : ℂ)‖) ∧
      ∀ ε ∈ Metric.closedBall (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n ! : ℂ)) * ε ^ n)
          (exp (w * ∑' n : ℕ, c n * ε ^ n)) := by
  have hasum_norm : Summable (fun n ↦ ‖l1ExpCoeff c w n‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (sum_norm_l1ExpCoeff_le hcsum hcle w)
  have ha_eq (n : ℕ) : iteratedDeriv n f 0 / (n ! : ℂ) = l1ExpCoeff c w n := by
    let p := FormalMultilinearSeries.ofScalars ℂ (l1ExpCoeff c w)
    have hps_ball : HasFPowerSeriesOnBall f p 0 1 :=
      { r_le := p.le_radius_of_bound (Real.exp ‖w‖) (r := (1 : ℝ≥0)) fun m ↦ by
          rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
          exact (hasum_norm.le_tsum m fun _ _ ↦ norm_nonneg _).trans
            (Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _)
              (sum_norm_l1ExpCoeff_le hcsum hcle w))
        r_pos := zero_lt_one, hasSum := fun {ε} hε ↦ by
          have hε' : ε ∈ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one] at hε; exact hε
          rw [zero_add, hf ε hε', ← (hv ε hε').tsum_eq]
          exact (hasSum_l1ExpCoeff hc0 hcsum hcle w hasum_norm
            (Metric.ball_subset_closedBall hε')).congr_fun fun m ↦ by
              simp [p, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
                FormalMultilinearSeries.coeff_ofScalars, mul_comm (ε ^ m)] }
    simpa [p, FormalMultilinearSeries.coeff_ofScalars] using (congrArg
      (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff n)
      (hps_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hf_an.hasFPowerSeriesAt)).symm
  exact ⟨hasum_norm.congr fun n ↦ by rw [ha_eq n],
    fun ε hε ↦ (hasSum_l1ExpCoeff hc0 hcsum hcle w hasum_norm hε).congr_fun (by simp [ha_eq])⟩
private lemma hasSum_binomHalf_sq {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (binomHalf (k + 1) : ℂ) * (ε ^ 2) ^ (k + 1)) (sqrtOneAddSq ε - 1) := by
  rw [mem_ball_zero_iff] at hε
  have hε2 : ε ^ 2 ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_lt_one, norm_pow]; nlinarith [norm_nonneg ε]
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum hε2
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin] at hs
  simp_rw [show ∀ k : ℕ, Ring.choose (1 / 2 : ℂ) k = (binomHalf k : ℂ) from fun k ↦ by
    rw [binomHalf, Complex.ofReal_choose]; norm_num] at hs
  have hs1 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (binomHalf k : ℂ) * (ε ^ 2) ^ k)).mpr hs
  simp only [Finset.sum_range_one, pow_zero, mul_one] at hs1
  convert hs1 using 1; rw [sqrtOneAddSq_apply]; simp [binomHalf]
private lemma summable_g1_taylor_aux (y : ℂ) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)‖) ∧
      ∀ ε ∈ Metric.closedBall (0 : ℂ) 1, 1 + ε ^ 2 ∈ Complex.slitPlane →
        HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)) * ε ^ n)
          (perturbKernelG1 y ε) := by
  let c₁ : ℕ → ℂ := fun n ↦ if Even n ∧ n ≠ 0 then (binomHalf (n / 2) : ℂ) else 0
  have hnorm_sum : HasSum (fun n ↦ ‖c₁ n‖) (∑' k : ℕ, |binomHalf (k + 1)|) := by
    have he : HasSum (fun k : ℕ ↦ ‖c₁ (2 * k)‖) (∑' k : ℕ, |binomHalf (k + 1)|) := by
      rw [show (fun k : ℕ ↦ ‖c₁ (2 * k)‖) = fun k ↦ if k = 0 then 0 else |binomHalf k| from
        funext fun k ↦ by rcases k with _ | k <;> simp [c₁, Complex.norm_real]]
      refine (hasSum_nat_add_iff' 1 (f := fun k ↦ if k = 0 then 0 else |binomHalf k|)).mp ?_
      simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
      exact summable_abs_binomHalf_succ.1.hasSum.congr_fun fun k ↦ by simp
    have ho : HasSum (fun k : ℕ ↦ ‖c₁ (2 * k + 1)‖) 0 :=
      (hasSum_zero).congr_fun fun k ↦ by simp [c₁]
    have h := HasSum.even_add_odd (f := fun n ↦ ‖c₁ n‖) he ho; rwa [add_zero] at h
  have hv_ball : ∀ ε ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c₁ n * ε ^ n) (sqrtOneAddSq ε - 1) := fun ε hε ↦ by
    have he : HasSum (fun k : ℕ ↦ c₁ (2 * k) * ε ^ (2 * k)) (sqrtOneAddSq ε - 1) := by
      refine (hasSum_nat_add_iff' 1 (f := fun k ↦ c₁ (2 * k) * ε ^ (2 * k))).mp ?_
      simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one]
      rw [show c₁ 0 = 0 by simp [c₁], sub_zero]
      exact (hasSum_binomHalf_sq hε).congr_fun fun k ↦ by
        rw [show c₁ (2 * (k + 1)) = (binomHalf (k + 1) : ℂ) from by
          simp [c₁, show 2 * (k + 1) / 2 = k + 1 by omega], ← pow_mul, mul_add, mul_one]
    have ho : HasSum (fun k : ℕ ↦ c₁ (2 * k + 1) * ε ^ (2 * k + 1)) 0 :=
      (hasSum_zero).congr_fun fun k ↦ by simp [c₁]
    have h := HasSum.even_add_odd (f := fun n ↦ c₁ n * ε ^ n) he ho; rwa [add_zero] at h
  have hcomp := summable_norm_taylor_of_l1_exp (by simp [c₁]) hnorm_sum.summable
    (hnorm_sum.tsum_eq ▸ summable_abs_binomHalf_succ.2) (-I * y) hv_ball
    (fun ε _ ↦ perturbKernelG1_apply y ε)
    (analyticOnNhd_perturbKernelG1 y 0 (mem_ball_self one_pos))
  refine ⟨hcomp.1, fun ε hε hsp ↦ ?_⟩; have hcb := hcomp.2 ε hε
  have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ) * ε) (𝓝[<] 1) (𝓝 ε) := by
    simpa using ((Complex.continuous_ofReal.mul_const ε).tendsto 1).mono_left nhdsWithin_le_nhds
  have hbd_lt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖(t : ℂ) * ε‖ < 1 := fun t ⟨ht0, ht1⟩ ↦ by
    rw [mem_closedBall_zero_iff] at hε; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left hε ht0.le).trans_lt (by linarith)
  have htend1 : Tendsto (fun t : ℝ ↦ ∑' n : ℕ, c₁ n * ((t : ℂ) * ε) ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, c₁ n * ε ^ n)) :=
    (continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun z : ℂ ↦ c₁ n * z ^ n).continuousOn)
      hnorm_sum.summable (fun n z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz; rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
      ε hε).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_of_mem
        (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ mem_closedBall_zero_iff.mpr (hbd_lt t ht).le⟩)
  have hcont_sq : ContinuousAt (fun z : ℂ ↦ (1 + z ^ 2) ^ (1 / 2 : ℂ) - 1) ε :=
    (((analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const hsp).continuousAt).sub
      continuousAt_const
  have htend2 : Tendsto (fun t : ℝ ↦ ∑' n : ℕ, c₁ n * ((t : ℂ) * ε) ^ n) (𝓝[<] 1)
      (𝓝 (sqrtOneAddSq ε - 1)) :=
    Tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
      (hv_ball ((t : ℂ) * ε) (mem_ball_zero_iff.mpr (hbd_lt t ht))).tsum_eq.symm)
      (by simpa only [sqrtOneAddSq_def, Function.comp_def] using hcont_sq.tendsto.comp hlim)
  rwa [tendsto_nhds_unique htend1 htend2, ← perturbKernelG1_apply y ε] at hcb
/-- Absolute summability of the Maclaurin coefficients of `perturbKernelG1 y`. -/
theorem summable_norm_taylorCoeff_perturbKernelG1 (y : ℂ) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)‖) :=
  (summable_g1_taylor_aux y).1
/-- Boundary Maclaurin expansion of `perturbKernelG1 y` on the closed unit disk off `±i`. -/
theorem hasSum_perturbKernelG1_of_norm_le_one (y : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1)
    (hsp : 1 + ε ^ 2 ∈ Complex.slitPlane) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)) * ε ^ n)
      (perturbKernelG1 y ε) := (summable_g1_taylor_aux y).2 ε (mem_closedBall_zero_iff.mpr hε) hsp
/-- Termwise perturbative expansion of `∫ u in 0..r, g₁(y; u) cos(ρ u)` up to and including the
radius-of-convergence boundary `r = 1` (`0 ≤ r ≤ 1`). -/
theorem hasSum_integral_perturbKernelG1_mul_cos_of_le (y : ℂ) (rho : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)) *
        ∫ u in (0 : ℝ)..r, (u : ℂ) ^ n * (Real.cos (rho * u) : ℂ))
      (∫ u in (0 : ℝ)..r, perturbKernelG1 y (u : ℂ) * (Real.cos (rho * u) : ℂ)) := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)
  have hs := hasSum_intervalIntegral_of_le hr0 (fun n (u : ℝ) ↦ a n * ((u : ℂ) ^ n *
    (Real.cos (rho * u) : ℂ))) (fun _ ↦ by fun_prop) (summable_norm_taylorCoeff_perturbKernelG1 y)
    fun n u hu ↦ by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_mul (pow_le_one₀ hu.1 (hu.2.trans hr1))
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [show (∫ u in (0 : ℝ)..r, ∑' n, a n * ((u : ℂ) ^ n * (Real.cos (rho * u) : ℂ))) =
      ∫ u in (0 : ℝ)..r, perturbKernelG1 y (u : ℂ) * (Real.cos (rho * u) : ℂ) from
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hr0] at hu
      have hnorm : ‖(u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hu.1]; exact hu.2.trans hr1
      have hsp : 1 + (u : ℂ) ^ 2 ∈ Complex.slitPlane := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
      rw [← ((hasSum_perturbKernelG1_of_norm_le_one y hnorm hsp).mul_right
        (Real.cos (rho * u) : ℂ)).tsum_eq]
      exact tsum_congr fun n ↦ by dsimp only [a]; ring] at hs
  exact hs.congr_fun fun n ↦ (intervalIntegral.integral_const_mul _ _).symm
/-- Termwise perturbative expansion of `∫ u in 0..r, g₁(y; u) cos(ρ u)` for `0 ≤ r < 1`. -/
theorem hasSum_integral_perturbKernelG1_mul_cos (y : ℂ) (rho : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)) *
        ∫ u in (0 : ℝ)..r, (u : ℂ) ^ n * (Real.cos (rho * u) : ℂ))
      (∫ u in (0 : ℝ)..r, perturbKernelG1 y (u : ℂ) * (Real.cos (rho * u) : ℂ)) :=
  hasSum_integral_perturbKernelG1_mul_cos_of_le y rho hr0 hr1.le
/-- Termwise expansion of `∫ u in 0..1, g₁(y; u) cos(ρ u)` in terms of `perturbFn n ρ`. -/
theorem hasSum_perturbKernelG1_mul_perturbFn (y : ℂ) (rho : ℝ) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG1 y) 0 / (n ! : ℂ)) * (perturbFn n rho : ℂ))
      (∫ u in (0 : ℝ)..1, perturbKernelG1 y (u : ℂ) * (Real.cos (rho * u) : ℂ)) := by
  refine (hasSum_integral_perturbKernelG1_mul_cos_of_le y rho zero_le_one le_rfl).congr_fun
    fun n ↦ by
      rw [perturbFn_apply]
      have hcm := Complex.ofRealCLM.intervalIntegral_comp_comm ((by fun_prop :
        Continuous fun u : ℝ ↦ u ^ n * Real.cos (rho * u)).intervalIntegrable (μ := volume) 0 1)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] at hcm; rw [← hcm]
/-- Full `ε → 0⁺` perturbative series for `G₁` (`Eq:fnro` with repaired `m / π` prefactor). -/
theorem hasSum_salpeterG1_limit (m x t : ℝ) :
    HasSum (fun n : ℕ ↦ ((m : ℂ) / (Real.pi : ℂ)) *
        ((iteratedDeriv n (perturbKernelG1 ((m * t : ℝ) : ℂ)) 0 / (n ! : ℂ)) *
          (perturbFn n (m * x) : ℂ)))
      (((m : ℂ) / (Real.pi : ℂ)) * ∫ u in (0 : ℝ)..1,
        perturbKernelG1 ((m * t : ℝ) : ℂ) (u : ℂ) * (Real.cos (u * (m * x)) : ℂ)) := by
  convert (hasSum_perturbKernelG1_mul_perturbFn ((m * t : ℝ) : ℂ) (m * x)).mul_left
    ((m : ℂ) / (Real.pi : ℂ)) using 2
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_comm (m * x) u]

/-! ### Part 3: Auxiliary Cosine Moment Integrals `perturbFn` -/

private lemma iteratedDeriv_integral_cexp (n k : ℕ) (rho : ℝ) :
    iteratedDeriv k (fun r : ℝ ↦ ∫ u in (0 : ℝ)..1,
      (I * (u : ℂ)) ^ n * exp (I * (r : ℂ) * (u : ℂ))) rho =
      ∫ u in (0 : ℝ)..1, (I * (u : ℂ)) ^ (n + k) * exp (I * (rho : ℂ) * (u : ℂ)) := by
  let G : ℕ → ℝ → ℝ → ℂ := fun m x u ↦ (I * (u : ℂ)) ^ m * exp (I * (x : ℂ) * (u : ℂ))
  have hGc (m : ℕ) (x : ℝ) : Continuous (G m x) := by dsimp only [G]; fun_prop
  change iteratedDeriv k (fun r : ℝ ↦ ∫ u in (0 : ℝ)..1, G n r u) rho =
    ∫ u in (0 : ℝ)..1, G (n + k) rho u
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hder (r : ℝ) : deriv (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1, G n x u) r =
        ∫ u in (0 : ℝ)..1, G (n + 1) r u :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
        (bound := fun _ ↦ (1 : ℝ)) univ_mem
        (Eventually.of_forall fun x ↦ (hGc n x).continuousOn.aestronglyMeasurable
          measurableSet_uIoc) ((hGc n r).intervalIntegrable 0 1)
        ((hGc (n + 1) r).continuousOn.aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun u hu x _ ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hu; dsimp only [G]
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hu.1.le, show I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact pow_le_one₀ hu.1.le hu.2) intervalIntegrable_const
        (Eventually.of_forall fun u _ x _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          I |>.mul_const (u : ℂ)).cexp.const_mul ((I * (u : ℂ)) ^ n)).congr_deriv
            (by dsimp [G]; rw [pow_succ]; simp; ring))).2.deriv
    rw [iteratedDeriv_succ', funext hder, ih (n + 1), show n + 1 + k = n + (k + 1) by omega]

/-- Derivative identities for `perturbFn` (`Eq:fnro`). -/
theorem perturbFn_eq_re_iteratedDeriv_exp (n : ℕ) (rho : ℝ) :
    perturbFn n rho = ((-I) ^ n * iteratedDeriv n (fun r : ℝ ↦ ∫ u in (0 : ℝ)..1,
      exp (I * (r : ℂ) * (u : ℂ))) rho).re := by
  have h0 := iteratedDeriv_integral_cexp 0 n rho; simp only [pow_zero, one_mul, zero_add] at h0
  rw [h0, ← Complex.reCLM_apply, ← intervalIntegral.integral_const_mul,
    ← Complex.reCLM.intervalIntegral_comp_comm ((Continuous.intervalIntegrable (by fun_prop)
      0 1).const_mul _), perturbFn_apply]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [Complex.reCLM_apply, ← mul_assoc, ← mul_pow, show (-I : ℂ) * (I * (u : ℂ)) = (u : ℂ) by
    linear_combination -(u : ℂ) * I_sq, show I * (rho : ℂ) * (u : ℂ) =
    ((rho * u : ℝ) : ℂ) * I by push_cast; ring, ← Complex.ofReal_pow,
    Complex.exp_ofReal_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring
theorem perturbFn_eq_re_iteratedDeriv_div (n : ℕ) {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn n rho = ((-I) ^ n * iteratedDeriv n (fun r : ℝ ↦
      (exp (I * (r : ℂ)) - 1) / (I * (r : ℂ))) rho).re := by
  rw [perturbFn_eq_re_iteratedDeriv_exp]; congr 2
  refine (Filter.EventuallyEq.iteratedDeriv_eq n (Filter.eventually_of_mem
    (isOpen_ne.mem_nhds hrho) fun r (hr : r ≠ 0) ↦ ?_)).symm
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ exp (I * (r : ℂ) * (u : ℂ)) / (I * (r : ℂ)))
    (f' := fun u : ℝ ↦ exp (I * (r : ℂ) * (u : ℂ)))
    (fun u _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (I * (r : ℂ))).cexp.div_const
      (I * (r : ℂ))).congr_deriv (by
        simp [Complex.ofRealCLM_apply]; field_simp [hr]))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simpa [sub_div] using hi.symm
private lemma iteratedDeriv_ofReal_add_I {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ⊤ u s) (hv : ContDiffOn ℝ ⊤ v s) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv n (fun r : ℝ ↦ (u r : ℂ) + I * (v r : ℂ)) x =
      ((iteratedDeriv n u x : ℝ) : ℂ) + I * ((iteratedDeriv n v x : ℝ) : ℂ) := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    have hd (f : ℝ → ℝ) (hf : ContDiffOn ℝ ⊤ f s) {r : ℝ} (hr : r ∈ s) :=
      ((hf.differentiableOn (by simp) r hr).differentiableAt (hs.mem_nhds hr)).hasDerivAt
    have heq : deriv (fun r : ℝ ↦ (u r : ℂ) + I * (v r : ℂ)) =ᶠ[𝓝 x]
        fun r : ℝ ↦ ((deriv u r : ℝ) : ℂ) + I * ((deriv v r : ℝ) : ℂ) :=
      Filter.eventually_of_mem (hs.mem_nhds hx) fun r hr ↦
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hd u hu hr)).add
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hd v hv hr)).const_mul I)).deriv
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n, iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih (hu.deriv_of_isOpen hs (by simp)) (hv.deriv_of_isOpen hs (by simp))
private lemma iteratedDeriv_exp_sub_one_div (n : ℕ) {rho : ℝ} (hrho : rho ≠ 0) :
    iteratedDeriv n (fun r : ℝ ↦ (exp (I * (r : ℂ)) - 1) / (I * (r : ℂ))) rho =
      ((iteratedDeriv n (fun r : ℝ ↦ Real.sin r / r) rho : ℝ) : ℂ) -
        I * ((iteratedDeriv n (fun r : ℝ ↦ (Real.cos r - 1) / r) rho : ℝ) : ℂ) := by
  have heq : (fun r : ℝ ↦ (exp (I * (r : ℂ)) - 1) / (I * (r : ℂ))) =ᶠ[𝓝 rho]
      fun r : ℝ ↦ ((Real.sin r / r : ℝ) : ℂ) + I * ((-((Real.cos r - 1) / r) : ℝ) : ℂ) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hrho) fun r (hr : r ≠ 0) ↦ by
      dsimp only; rw [show exp (I * (r : ℂ)) = Complex.cos (r : ℂ) + I * Complex.sin (r : ℂ) by
        rw [mul_comm, Complex.exp_mul_I]; ring]; push_cast
      field_simp [ofReal_ne_zero.mpr hr, I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
  have h1 : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ Real.sin r / r) {r : ℝ | r ≠ 0} :=
    Real.contDiff_sin.contDiffOn.div contDiffOn_id fun _ h ↦ h
  have h2 : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ -((Real.cos r - 1) / r)) {r : ℝ | r ≠ 0} :=
    ((Real.contDiff_cos.sub contDiff_const).contDiffOn.div contDiffOn_id fun _ h ↦ h).neg
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_ofReal_add_I isOpen_ne h1 h2 n hrho]
  simp [iteratedDeriv_fun_neg]; ring
theorem perturbFn_even_eq_iteratedDeriv_sin_div (k : ℕ) {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn (2 * k) rho =
      (-1 : ℝ) ^ k * iteratedDeriv (2 * k) (fun r : ℝ ↦ Real.sin r / r) rho := by
  rw [perturbFn_eq_re_iteratedDeriv_div (2 * k) hrho, iteratedDeriv_exp_sub_one_div (2 * k) hrho,
    show (-I : ℂ) ^ (2 * k) = ((((-1 : ℝ) ^ k : ℝ) : ℂ)) by
      rw [pow_mul, neg_sq, Complex.I_sq]; push_cast; rfl]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring
theorem perturbFn_odd_eq_iteratedDeriv_cos_sub_one_div (k : ℕ) {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn (2 * k + 1) rho =
      (-1 : ℝ) ^ (k + 1) * iteratedDeriv (2 * k + 1) (fun r : ℝ ↦ (Real.cos r - 1) / r) rho := by
  rw [perturbFn_eq_re_iteratedDeriv_div (2 * k + 1) hrho,
    iteratedDeriv_exp_sub_one_div (2 * k + 1) hrho,
    show (-I : ℂ) ^ (2 * k + 1) = ((((-1 : ℝ) ^ k : ℝ) : ℂ)) * (-I) by
      rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]; push_cast; rfl]
  simp only [mul_assoc, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, pow_succ]; ring
private lemma hasSum_perturbFn (n : ℕ) (rho : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * rho ^ (2 * k) /
      (((2 * k)! : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ))) (perturbFn n rho) := by
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 1, isCompact_uIcc⟩
  let F : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun u : ℝ ↦ (-1 : ℝ) ^ k * rho ^ (2 * k) / ((2 * k)! : ℝ) * u ^ (n + 2 * k), by fun_prop⟩
  have hsum_norm : Summable fun k : ℕ ↦ ‖(F k).restrict K‖ :=
    (Real.hasSum_cos (|rho|)).summable.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      ContinuousMap.norm_le _ (norm_nonneg _) |>.mpr fun ⟨u, hu⟩ ↦ by
        change u ∈ Set.uIcc 0 1 at hu; rw [Set.uIcc_of_le zero_le_one] at hu
        have hfac : (0 : ℝ) < ((2 * k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        dsimp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, F]
        simpa [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hfac, abs_of_nonneg hu.1] using
          mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg _) _) hfac.le)
            (pow_le_one₀ hu.1 hu.2)
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum_norm
  rw [show (∫ u in (0 : ℝ)..1, ∑' k : ℕ, (F k) u) = perturbFn n rho from by
    rw [perturbFn_apply]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← ((Real.hasSum_cos (rho * u)).mul_left (u ^ n)).tsum_eq]
    exact tsum_congr fun k ↦ by dsimp [F]; rw [mul_pow, pow_add]; ring] at hint
  refine hint.congr_fun fun k ↦ ?_; dsimp only [F, ContinuousMap.coe_mk]
  rw [intervalIntegral.integral_const_mul, integral_pow,
    show ((n + 2 * k + 1 : ℕ) : ℝ) = (n : ℝ) + 2 * k + 1 by push_cast; ring, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]; field_simp; push_cast; ring

/-- Hypergeometric `₁F₂` formula for `perturbFn` (`Eq:fHyper`). -/
theorem perturbFn_eq_hypergeometric1F2 (n : ℕ) (rho : ℝ) :
    perturbFn n rho = Real.hypergeometric1F2 (((n : ℝ) + 1) / 2) (1 / 2) (((n : ℝ) + 3) / 2)
      (-(rho ^ 2 / 4)) / ((n : ℝ) + 1) := by
  refine (hasSum_perturbFn n rho).unique ((Real.hasSum_hypergeometric1F2 (((n : ℝ) + 1) / 2)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (-(rho ^ 2 / 4))).div_const ((n : ℝ) + 1)
    |>.congr_fun fun k ↦ ?_)
  have h12 : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k = ((2 * k)! : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.factorial_succ, pow_succ,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; linear_combination ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * ih
  have hrat : ((n : ℝ) + 2 * k + 1) * (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / 2) =
      ((n : ℝ) + 1) * (ascPochhammer ℝ k).eval (((n : ℝ) + 3) / 2) := by
    clear h12; induction k with
    | zero => simp
    | succ k ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]; push_cast
      linear_combination (((n : ℝ) + 3) / 2 + k) * ih
  have := ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)
  have := ascPochhammer_pos k (((n : ℝ) + 3) / 2) (by positivity)
  rw [← h12, show -(rho ^ 2 / 4) = (-1 : ℝ) * rho ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul,
    show ((n + 2 * k + 1 : ℕ) : ℝ) = (n : ℝ) + 2 * k + 1 by push_cast; ring,
    div_mul_div_comm, div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (rho ^ (2 * k) * (-1) ^ k * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
    (k ! : ℝ) * (4 : ℝ) ^ k) * hrat.symm

/-- Explicit closed forms of `perturbFn n ρ` for `n = 0..4`. -/
theorem perturbFn_zero_of_ne_zero {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn 0 rho = Real.sin rho / rho := by
  rw [perturbFn_apply]; simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
    (((hasDerivAt_id' u).const_mul rho).sin.div_const rho).congr_deriv (by field_simp [hrho]))
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos (rho * u)).intervalIntegrable 0 1)
theorem perturbFn_one_of_ne_zero {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn 1 rho = (Real.cos rho - 1 + rho * Real.sin rho) / rho ^ 2 := by
  rw [perturbFn_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
    ((((hasDerivAt_id' u).const_mul rho).cos.add (((hasDerivAt_id' u).const_mul rho).mul
      (((hasDerivAt_id' u).const_mul rho).sin))).div_const (rho ^ 2)).congr_deriv
      (by simp only [mul_one, pow_one]; field_simp [hrho]; ring))
    ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 1 * Real.cos (rho * u)).intervalIntegrable 0 1)]
  simp; ring
private lemma perturbFn_add_two (n : ℕ) {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn (n + 2) rho = (((n : ℝ) + 2) * Real.cos rho + rho * Real.sin rho) / rho ^ 2 -
      (((n : ℝ) + 2) * ((n : ℝ) + 1) / rho ^ 2) * perturbFn n rho := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) := hf.intervalIntegrable (μ := volume) 0 1
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun x : ℝ ↦ x ^ (n + 2))
    (u' := fun x ↦ ((n : ℝ) + 2) * x ^ (n + 1)) (v := fun x ↦ Real.sin (rho * x) / rho)
    (v' := fun x ↦ Real.cos (rho * x)) (fun x _ ↦ by
      simpa [Nat.cast_add] using hasDerivAt_pow (n + 2) x)
    (fun x _ ↦ (((hasDerivAt_id' x).const_mul rho).sin.div_const rho).congr_deriv
      (by field_simp [hrho])) (hi _ (by fun_prop)) (hi _ (by fun_prop))
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun x : ℝ ↦ x ^ (n + 1))
    (u' := fun x ↦ ((n : ℝ) + 1) * x ^ n) (v := fun x ↦ -Real.cos (rho * x) / rho)
    (v' := fun x ↦ Real.sin (rho * x)) (fun x _ ↦ by
      simpa [Nat.cast_add] using hasDerivAt_pow (n + 1) x)
    (fun x _ ↦ (((hasDerivAt_id' x).const_mul rho).cos.neg.div_const rho).congr_deriv
      (by field_simp [hrho])) (hi _ (by fun_prop)) (hi _ (by fun_prop))
  simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero] at h1 h2
  rw [show (fun x : ℝ ↦ ((n : ℝ) + 2) * x ^ (n + 1) * (Real.sin (rho * x) / rho)) = fun x ↦
      (((n : ℝ) + 2) / rho) * (x ^ (n + 1) * Real.sin (rho * x)) by ext; ring,
    intervalIntegral.integral_const_mul] at h1
  rw [show (fun x : ℝ ↦ ((n : ℝ) + 1) * x ^ n * (-Real.cos (rho * x) / rho)) = fun x ↦
      -(((n : ℝ) + 1) / rho) * (x ^ n * Real.cos (rho * x)) by ext; ring,
    intervalIntegral.integral_const_mul] at h2
  rw [perturbFn_apply, h1, h2, ← perturbFn_apply]; field_simp [hrho]; ring
theorem perturbFn_two_of_ne_zero {rho : ℝ} (hrho : rho ≠ 0) :
    perturbFn 2 rho = (2 * rho * Real.cos rho + (rho ^ 2 - 2) * Real.sin rho) / rho ^ 3 := by
  rw [perturbFn_add_two 0 hrho, perturbFn_zero_of_ne_zero hrho]; field_simp [hrho]; ring
theorem perturbFn_three_of_ne_zero {rho : ℝ} (hrho : rho ≠ 0) : perturbFn 3 rho =
    (6 + 3 * (rho ^ 2 - 2) * Real.cos rho + rho * (rho ^ 2 - 6) * Real.sin rho) / rho ^ 4 := by
  rw [perturbFn_add_two 1 hrho, perturbFn_one_of_ne_zero hrho]; field_simp [hrho]; ring
theorem perturbFn_four_of_ne_zero {rho : ℝ} (hrho : rho ≠ 0) : perturbFn 4 rho =
    (4 * rho * (rho ^ 2 - 6) * Real.cos rho + (24 - 12 * rho ^ 2 + rho ^ 4) * Real.sin rho) /
      rho ^ 5 := by
  rw [perturbFn_add_two 2 hrho, perturbFn_two_of_ne_zero hrho]; field_simp [hrho]; ring
private lemma norm_tsum_le_two_mul_of_le_half_pow {a : ℕ → ℝ} {C : ℝ}
    (hbd : ∀ m : ℕ, ‖a m‖ ≤ C * (1 / 2 : ℝ) ^ m) : ‖∑' m : ℕ, a m‖ ≤ 2 * C := by
  have hg : Summable fun m : ℕ ↦ C * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hn := hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hbd hg).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring))

/-- Small-argument expansion (`Eq:smallf`): `f_n(ρ) = 1/(n+1) - ρ^2/(2(n+3)) + O(ρ^4)`. -/
theorem perturbFn_sub_approx_isBigO_pow_four (n : ℕ) :
    (fun rho : ℝ ↦ perturbFn n rho - 1 / ((n : ℝ) + 1) + rho ^ 2 / (2 * ((n : ℝ) + 3))) =O[𝓝 0]
      (fun rho : ℝ ↦ rho ^ 4) := by
  refine IsBigO.of_bound 2 (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) one_half_pos)
    fun rho hrho ↦ ?_)
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hrho
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * rho ^ (2 * k) /
    (((2 * k)! : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ))
  have ht := (hasSum_nat_add_iff' 2).mpr (hasSum_perturbFn n rho)
  rw [show ∑ k ∈ Finset.range 2, a k = 1 / ((n : ℝ) + 1) - rho ^ 2 / (2 * ((n : ℝ) + 3)) by
    simp [Finset.sum_range_succ, a, Nat.factorial]; ring] at ht
  rw [show perturbFn n rho - 1 / ((n : ℝ) + 1) + rho ^ 2 / (2 * ((n : ℝ) + 3)) = ∑' m, a (m + 2)
    by rw [ht.tsum_eq]; ring, Real.norm_eq_abs (rho ^ 4), abs_pow]
  refine norm_tsum_le_two_mul_of_le_half_pow fun m ↦ ?_
  dsimp only [a]; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((2 * (m + 2))! : ℝ) * _)]
  refine (div_le_self (pow_nonneg (abs_nonneg _) _) (by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)))).trans
    ?_
  rw [show 2 * (m + 2) = 4 + 2 * m by omega, pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [abs_nonneg rho]) m)
    (pow_nonneg (abs_nonneg _) 4)
theorem perturbFn_sub_approx_isBigO_pow_three (n : ℕ) :
    (fun rho : ℝ ↦ perturbFn n rho - 1 / ((n : ℝ) + 1) + rho ^ 2 / (2 * ((n : ℝ) + 3))) =O[𝓝 0]
      (fun rho : ℝ ↦ rho ^ 3) :=
  (perturbFn_sub_approx_isBigO_pow_four n).trans (IsBigO.of_bound 1 (Filter.eventually_of_mem
    (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun rho hrho ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hrho
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg rho) hrho.le
        (by omega)))

/-- Large-argument asymptotic (`Eq:largef`): `ρ f_n(ρ) - sin ρ = O(ρ⁻¹)`. -/
theorem mul_perturbFn_sub_sin_isBigO_inv (n : ℕ) :
    (fun rho : ℝ ↦ rho * perturbFn n rho - Real.sin rho) =O[atTop] (fun rho : ℝ ↦ rho⁻¹) := by
  rcases n with _ | _ | k
  · exact IsBigO.of_bound 0 (eventually_gt_atTop (0 : ℝ) |>.mono fun rho hr ↦ by
      rw [perturbFn_zero_of_ne_zero hr.ne', mul_div_cancel₀ _ hr.ne', sub_self, norm_zero,
        zero_mul])
  · refine IsBigO.of_bound 2 (eventually_gt_atTop (0 : ℝ) |>.mono fun rho hr ↦ ?_)
    rw [perturbFn_one_of_ne_zero hr.ne', Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      show rho * ((Real.cos rho - 1 + rho * Real.sin rho) / rho ^ 2) - Real.sin rho =
        (Real.cos rho - 1) / rho by field_simp [hr.ne']; ring, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub (Real.cos rho) 1).trans
      (by linarith [Real.abs_cos_le_one rho, abs_one (α := ℝ)])) hr.le
  · have hbd (rho : ℝ) : |perturbFn k rho| ≤ 1 := by
      rw [perturbFn_apply, ← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        ((intervalIntegral.integral_mono_on zero_le_one ((by fun_prop : Continuous fun u : ℝ ↦
          ‖u ^ k * Real.cos (rho * u)‖).intervalIntegrable 0 1) (intervalIntegrable_const (c := 1))
          fun u hu ↦ by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1] using (mul_le_mul
            (pow_le_one₀ hu.1 hu.2) (Real.abs_cos_le_one _) (abs_nonneg _)
            zero_le_one)).trans_eq (by simp))
    refine IsBigO.of_bound ((k : ℝ) + 2 + ((k : ℝ) + 2) * ((k : ℝ) + 1))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun rho hr ↦ ?_)
    rw [perturbFn_add_two k hr.ne', Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      show rho * ((((k : ℝ) + 2) * Real.cos rho + rho * Real.sin rho) / rho ^ 2 - ((k : ℝ) + 2) *
        ((k : ℝ) + 1) / rho ^ 2 * perturbFn k rho) - Real.sin rho = (((k : ℝ) + 2) * Real.cos rho
        - ((k : ℝ) + 2) * ((k : ℝ) + 1) * perturbFn k rho) / rho by field_simp [hr.ne']; ring,
      abs_div, abs_of_pos hr]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hr.le
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1))]
    nlinarith [Real.abs_cos_le_one rho, hbd rho, show (0 : ℝ) < (k : ℝ) + 2 by positivity,
      show (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1) by positivity]
theorem tendsto_mul_perturbFn_sub_sin_atTop (n : ℕ) :
    Tendsto (fun rho : ℝ ↦ rho * perturbFn n rho - Real.sin rho) atTop (𝓝 0) :=
  (mul_perturbFn_sub_sin_isBigO_inv n).trans_tendsto tendsto_inv_atTop_zero

/-! ### Part 4: `perturbKernelG2`, `expIntegralN`, and Polar Wick Form -/

theorem re_sqrtOneAddSq_pos_of_mem_ball {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    0 < (sqrtOneAddSq ε).re :=
  sqrtOneAddSq_apply ε ▸ Complex.re_cpow_half_pos_of_mem_slitPlane (one_add_sq_mem_slitPlane hε)
theorem sqrtOneAddSq_add_one_ne_zero_of_mem_ball {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    sqrtOneAddSq ε + 1 ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [re_sqrtOneAddSq_pos_of_mem_ball hε]
theorem analyticOnNhd_perturbKernelG2 (y : ℂ) :
    AnalyticOnNhd ℂ (perturbKernelG2 y) (Metric.ball (0 : ℂ) 1) := by
  rw [show perturbKernelG2 y = fun ε ↦ exp (-I * y * ε / (sqrtOneAddSq ε + 1)) from
    funext (perturbKernelG2_apply y)]
  exact ((analyticOnNhd_const.mul analyticOnNhd_id).div (analyticOnNhd_sqrtOneAddSq_ball.add
    analyticOnNhd_const) fun _ hε ↦ sqrtOneAddSq_add_one_ne_zero_of_mem_ball hε).cexp
theorem div_sqrtOneAddSq_add_one_eq {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) (hε0 : ε ≠ 0) :
    ε / (sqrtOneAddSq ε + 1) = (sqrtOneAddSq ε - 1) / ε := by
  rw [div_eq_div_iff (sqrtOneAddSq_add_one_ne_zero_of_mem_ball hε) hε0]
  linear_combination -sqrtOneAddSq_sq hε
theorem hasSum_perturbKernelG2 (y : ℂ) {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG2 y) 0 / (n ! : ℂ)) * ε ^ n)
      (perturbKernelG2 y ε) := hasSum_of_analyticOnNhd_ball (analyticOnNhd_perturbKernelG2 y) hε
private def g2Coeff (y : ℂ) : ℕ → ℂ
  | 0 => (-I)^0 | 1 => (-I)^1*y/2 | 2 => (-I)^2*y^2/8 | 3 => (-I)^3*(y/8*(6+y^2))/6
  | 4 => (-I)^4*(y^2/16*(24+y^2))/24 | 5 => (-I)^5*(y/32*(240+60*y^2+y^4))/120
  | 6 => (-I)^6*(y^2/64*(1800+120*y^2+y^4))/720
  | 7 => (-I)^7*(y/128*(25200+7560*y^2+210*y^4+y^6))/5040
  | 8 => (-I)^8*(y^2/256*(282240+23520*y^2+336*y^4+y^6))/40320 | _ => 0
private def g2ExpQ (y : ℂ) : ℕ → ℂ
  | 1 => -I * y / 2 | 3 => I * y / 8 | 5 => -I * y / 16 | 7 => 5 * I * y / 128 | _ => 0
private lemma g2_deriv_eq (y : ℂ) {n : ℕ} (hn : n < 9) :
    iteratedDeriv n (perturbKernelG2 y) 0 = (n ! : ℂ) * g2Coeff y n := by
  have hvq : (fun ε : ℂ ↦ -I * y * ε / (sqrtOneAddSq ε + 1) -
      ∑ k ∈ Finset.range 9, g2ExpQ y k * ε ^ k) =O[𝓝 0] (fun ε : ℂ ↦ ε ^ 9) :=
    ((sqrtOneAddSq_sub_poly_isBigO.const_mul_left (-I * y)).mul (isBigO_refl (fun ε : ℂ ↦ ε⁻¹)
      (𝓝 0))).congr' (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun ε hε ↦ by
        dsimp only; by_cases hε0 : ε = 0
        · simp [hε0, Finset.sum_range_succ, g2ExpQ]
        · rw [show -I * y * ε / (sqrtOneAddSq ε + 1) = (-I * y) * (ε / (sqrtOneAddSq ε + 1)) by
            ring, div_sqrtOneAddSq_add_one_eq hε hε0]
          simp [Finset.sum_range_succ, g2ExpQ]; field_simp [hε0]; ring)
      (Eventually.of_forall fun ε ↦ by
        by_cases hε0 : ε = 0 <;> simp [hε0, show (10 : ℕ) = 9 + 1 by rfl, pow_succ, mul_assoc])
  have hrec : ∀ j < 8, ((j + 1 : ℕ) : ℂ) * g2Coeff y (j + 1) = ∑ k ∈ Finset.range (j + 1),
      ((k + 1 : ℕ) : ℂ) * g2ExpQ y (k + 1) * g2Coeff y (j - k) := fun j hj ↦ by
    interval_cases j <;> simp [Finset.sum_range_succ, g2Coeff, g2ExpQ] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  exact iteratedDeriv_eq_of_sub_sum_isBigO (analyticOnNhd_perturbKernelG2 y 0
    (mem_ball_self one_pos)) (g2Coeff y) ((cexp_sub_poly_isBigO_pow (by omega : 1 ≤ 9)
      (g2Coeff y) (g2ExpQ y) rfl rfl hvq hrec).congr'
      (Eventually.of_forall fun _ ↦ by rw [perturbKernelG2_def])
      (Eventually.of_forall fun _ ↦ rfl)) hn

/-- Exact Taylor coefficients `g₂^{(n)}(y)` for `n = 0..8` (`Eq:g2Expansion`). -/
theorem perturbKernelG2_iteratedDeriv_zero (y : ℂ) :
    iteratedDeriv 0 (perturbKernelG2 y) 0 = (-I) ^ 0 := by simp
theorem perturbKernelG2_iteratedDeriv_one (y : ℂ) : iteratedDeriv 1 (perturbKernelG2 y) 0 =
    (-I) ^ 1 * y / 2 := by rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff]
theorem perturbKernelG2_iteratedDeriv_two (y : ℂ) : iteratedDeriv 2 (perturbKernelG2 y) 0 =
    (-I) ^ 2 * y ^ 2 / 2 ^ 2 := by rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff]; ring
theorem perturbKernelG2_iteratedDeriv_three (y : ℂ) :
    iteratedDeriv 3 (perturbKernelG2 y) 0 = (-I) ^ 3 * (y / 2 ^ 3 * (6 + y ^ 2)) := by
  rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff, Nat.factorial]; ring
theorem perturbKernelG2_iteratedDeriv_four (y : ℂ) : iteratedDeriv 4 (perturbKernelG2 y) 0 =
    (-I) ^ 4 * (y ^ 2 / 2 ^ 4 * (24 + y ^ 2)) := by
  rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff, Nat.factorial]; ring
theorem perturbKernelG2_iteratedDeriv_five (y : ℂ) : iteratedDeriv 5 (perturbKernelG2 y) 0 =
    (-I) ^ 5 * (y / 2 ^ 5 * (240 + 60 * y ^ 2 + y ^ 4)) := by
  rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff, Nat.factorial]; ring
theorem perturbKernelG2_iteratedDeriv_six (y : ℂ) : iteratedDeriv 6 (perturbKernelG2 y) 0 =
    (-I) ^ 6 * (y ^ 2 / 2 ^ 6 * (1800 + 120 * y ^ 2 + y ^ 4)) := by
  rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff, Nat.factorial]; ring
theorem perturbKernelG2_iteratedDeriv_seven (y : ℂ) : iteratedDeriv 7 (perturbKernelG2 y) 0 =
    (-I) ^ 7 * (y / 2 ^ 7 * (25200 + 7560 * y ^ 2 + 210 * y ^ 4 + y ^ 6)) := by
  rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff, Nat.factorial]; ring
theorem perturbKernelG2_iteratedDeriv_eight (y : ℂ) : iteratedDeriv 8 (perturbKernelG2 y) 0 =
    (-I) ^ 8 * (y ^ 2 / 2 ^ 8 * (282240 + 23520 * y ^ 2 + 336 * y ^ 4 + y ^ 6)) := by
  rw [g2_deriv_eq y (by omega)]; norm_num [g2Coeff, Nat.factorial]; ring
private lemma integrableOn_zpow_mul_cexp (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ))) (Ioi 1) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 1).integrable.mono' (by fun_prop :
    Measurable fun u : ℝ ↦ (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ))).aestronglyMeasurable
    (ae_restrict_mem measurableSet_Ioi |>.mono fun u (hu : 1 < u) ↦ by
      rw [norm_mul, Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp, zpow_neg,
        zpow_natCast, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ hu.le)))

/-- Exponential-integral cosine reduction for `0 < z.re`. -/
theorem integral_zpow_mul_cexp_mul_cos (n : ℕ) {z : ℂ} (hz : 0 < z.re) (alpha : ℝ) :
    (∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ)) * (Real.cos (alpha * u) : ℂ)) =
      (1 / 2 : ℂ) * (expIntegralN n (z - I * (alpha : ℂ)) +
        expIntegralN n (z + I * (alpha : ℂ))) := by
  rw [expIntegralN_apply, expIntegralN_apply, ← integral_add (integrableOn_zpow_mul_cexp n
    (by simpa using hz)) (integrableOn_zpow_mul_cexp n (by simpa using hz)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hc := two_mul_ofReal_cos (alpha * u)
  rw [show -(z - I * (alpha : ℂ)) * (u : ℂ) = -z * (u : ℂ) + I * ((alpha * u : ℝ) : ℂ) by
    push_cast; ring, show -(z + I * (alpha : ℂ)) * (u : ℂ) = -z * (u : ℂ) +
    -(I * ((alpha * u : ℝ) : ℂ)) by push_cast; ring, exp_add, exp_add]
  linear_combination ((1 / 2 : ℂ) * (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ))) * hc

private lemma summable_g2_taylor_aux (y : ℂ) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n (perturbKernelG2 y) 0 / (n ! : ℂ)‖) := by
  let c₂ : ℕ → ℂ := fun n ↦ if Odd n then (binomHalf ((n + 1) / 2) : ℂ) else 0
  have hnorm_sum : HasSum (fun n : ℕ ↦ ‖c₂ n‖) (∑' k : ℕ, |binomHalf (k + 1)|) := by
    have he : HasSum (fun k : ℕ ↦ ‖c₂ (2 * k)‖) 0 :=
      (hasSum_zero).congr_fun fun k ↦ by simp [c₂, Nat.not_odd_iff_even]
    have ho : HasSum (fun k : ℕ ↦ ‖c₂ (2 * k + 1)‖) (∑' k : ℕ, |binomHalf (k + 1)|) :=
      summable_abs_binomHalf_succ.1.hasSum.congr_fun fun k ↦ by
        simp [c₂, Complex.norm_real, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    have h := HasSum.even_add_odd (f := fun n ↦ ‖c₂ n‖) he ho; rwa [zero_add] at h
  have hv_ball : ∀ ε ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c₂ n * ε ^ n) (ε / (sqrtOneAddSq ε + 1)) := fun ε hε ↦ by
    by_cases hε0 : ε = 0
    · subst hε0; rw [zero_div]
      exact (hasSum_zero).congr_fun fun n ↦ by rcases n with _ | n <;> simp [c₂]
    · rw [div_sqrtOneAddSq_add_one_eq hε hε0]
      have ho : HasSum (fun k : ℕ ↦ c₂ (2 * k + 1) * ε ^ (2 * k + 1))
          ((sqrtOneAddSq ε - 1) / ε) := by
        refine ((hasSum_binomHalf_sq hε).div_const ε).congr_fun fun k ↦ ?_
        simp only [c₂, odd_two_mul_add_one, ite_true, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
        rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        field_simp [hε0]; ring
      have he : HasSum (fun k : ℕ ↦ c₂ (2 * k) * ε ^ (2 * k)) 0 :=
        (hasSum_zero).congr_fun fun k ↦ by simp [c₂, Nat.not_odd_iff_even]
      have h := HasSum.even_add_odd (f := fun n ↦ c₂ n * ε ^ n) he ho; rwa [zero_add] at h
  exact (summable_norm_taylor_of_l1_exp (by simp [c₂]) hnorm_sum.summable
    (hnorm_sum.tsum_eq ▸ summable_abs_binomHalf_succ.2) (-I * y) hv_ball
    (fun ε _ ↦ by rw [perturbKernelG2_apply]; ring_nf)
    (analyticOnNhd_perturbKernelG2 y 0 (mem_ball_self one_pos))).1
/-- Absolute summability of the Maclaurin coefficients of `perturbKernelG2 y`. -/
theorem summable_norm_taylorCoeff_perturbKernelG2 (y : ℂ) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n (perturbKernelG2 y) 0 / (n ! : ℂ)‖) :=
  summable_g2_taylor_aux y
/-- Combined termwise series-integral interchange for `perturbKernelG2` over `(1, ∞)`
(`0 < z.re`), reducing to `expIntegralN`. -/
theorem hasSum_integral_perturbKernelG2_mul_cexp_cos (y : ℂ) {z : ℂ} (hz : 0 < z.re)
    (alpha : ℝ) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (perturbKernelG2 y) 0 / (n ! : ℂ)) *
        ((1 / 2 : ℂ) * (expIntegralN n (z - I * (alpha : ℂ)) +
          expIntegralN n (z + I * (alpha : ℂ)))))
      (∫ u in Ioi (1 : ℝ), exp (-z * (u : ℂ)) * perturbKernelG2 y ((u : ℂ)⁻¹) *
        (Real.cos (alpha * u) : ℂ)) := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n (perturbKernelG2 y) 0 / (n ! : ℂ)
  let F : ℕ → ℝ → ℂ := fun n u ↦
    a n * ((u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ)) * (Real.cos (alpha * u) : ℂ))
  have hF_int (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 1)) :=
    ((integrableOn_zpow_mul_cexp n hz).integrable.norm.mono' ((by fun_prop : Measurable fun u : ℝ ↦
      (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ)) * (Real.cos (alpha * u) : ℂ)).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)))).const_mul (a n)
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ u in Ioi (1 : ℝ), ‖F n u‖) :=
    ((summable_norm_taylorCoeff_perturbKernelG2 y).mul_right (∫ u in Ioi (1 : ℝ),
      Real.exp (-z.re * u))).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun n ↦ ((setIntegral_mono_on (hF_int n).norm
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 1).integrable.const_mul ‖a n‖)
        measurableSet_Ioi fun u (hu : 1 < u) ↦ by
          dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, zpow_neg, zpow_natCast, norm_inv,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp,
            show (-z * (u : ℂ)).re = -z.re * u by simp, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (mul_nonneg
            (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (Real.exp_pos _).le)
            (Real.abs_cos_le_one _)).trans (mul_le_of_le_one_left (Real.exp_pos _).le
            (inv_le_one_of_one_le₀ (one_le_pow₀ hu.le)))) (norm_nonneg _)).trans_eq
        (integral_const_mul _ _))
  have hs := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  rw [show (∫ u in Ioi (1 : ℝ), ∑' n : ℕ, F n u) = ∫ u in Ioi (1 : ℝ), exp (-z * (u : ℂ)) *
      perturbKernelG2 y ((u : ℂ)⁻¹) * (Real.cos (alpha * u) : ℂ) from
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ by
      have hu_ball : (u : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact inv_lt_one_of_one_lt₀ hu
      rw [← (((hasSum_perturbKernelG2 y hu_ball).mul_left (exp (-z * (u : ℂ)))).mul_right
        (Real.cos (alpha * u) : ℂ)).tsum_eq]
      exact tsum_congr fun n ↦ by
        dsimp only [F, a]; rw [zpow_neg, zpow_natCast, inv_pow]; ring] at hs
  exact hs.congr_fun fun n ↦ by
    dsimp only [F, a]; rw [integral_const_mul, integral_zpow_mul_cexp_mul_cos n hz alpha]
/-- Full perturbative expansion of `salpeterG2Reg m eps x t` (`0 < m`, `0 < eps`) in terms of
`expIntegralN` (`Eq:g2_final` with repaired `1 / (2π)` prefactor and `e^{i m t}` phase). -/
theorem hasSum_salpeterG2Reg {m : ℝ} (hm : 0 < m) {eps : ℝ} (heps : 0 < eps) (x t : ℝ) :
    HasSum (fun n : ℕ ↦ ((m : ℂ) / (2 * (Real.pi : ℂ))) *
        exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) *
        (iteratedDeriv n (perturbKernelG2 ((m : ℂ) * ((t : ℂ) - I * (eps : ℂ)))) 0 / (n ! : ℂ)) *
        (expIntegralN n ((m : ℂ) * ((eps : ℂ) + I * (t : ℂ) - I * (x : ℂ))) +
          expIntegralN n ((m : ℂ) * ((eps : ℂ) + I * (t : ℂ) + I * (x : ℂ)))))
      (salpeterG2Reg m eps x t) := by
  let z : ℂ := ((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)
  have hz_re : 0 < z.re := by dsimp only [z]; simpa using mul_pos heps hm
  have hs := (hasSum_integral_perturbKernelG2_mul_cexp_cos ((m : ℂ) * ((t : ℂ) - I * (eps : ℂ)))
    (z := z) hz_re (m * x)).mul_left (((m : ℂ) / (Real.pi : ℂ)) * exp z)
  rw [show ((m : ℂ) / (Real.pi : ℂ)) * exp z * ∫ u in Ioi (1 : ℝ), exp (-z * (u : ℂ)) *
      perturbKernelG2 ((m : ℂ) * ((t : ℂ) - I * (eps : ℂ))) ((u : ℂ)⁻¹) *
      (Real.cos (m * x * u) : ℂ) = salpeterG2Reg m eps x t from by
    rw [salpeterG2Reg_eq_changeOfVar hm heps x t]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm (m * x) u,
      show -z * (u : ℂ) = -((eps : ℂ) + I * (t : ℂ)) * (m : ℂ) * (u : ℂ) from by
        dsimp [z]; ring]] at hs
  exact hs.congr_fun fun n ↦ by
    rw [show z - I * ((m * x : ℝ) : ℂ) = (m : ℂ) * ((eps : ℂ) + I * (t : ℂ) - I * (x : ℂ)) by
        dsimp [z]; push_cast; ring, show z + I * ((m * x : ℝ) : ℂ) = (m : ℂ) * ((eps : ℂ) + I *
        (t : ℂ) + I * (x : ℂ)) by dsimp [z]; push_cast; ring]; ring

/-- Boundary values and `z → 0` limits for `expIntegralN`. -/
theorem expIntegralN_zero {z : ℂ} (hz : 0 < z.re) : expIntegralN 0 z = exp (-z) / z := by
  have ht : Tendsto (fun x : ℝ ↦ ‖exp (-z * (x : ℂ))‖) atTop (𝓝 0) := by
    simp_rw [Complex.norm_exp, show ∀ x : ℝ, (-z * (x : ℂ)).re = -z.re * x from fun _ ↦ by simp]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))
  rw [expIntegralN_apply]; simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ (((Complex.ofRealCLM.hasDerivAt
    (x := u)).const_mul (-z)).cexp.neg.div_const z).congr_deriv (by
      simp [Complex.ofRealCLM_apply]; field_simp [show z ≠ 0 from fun h ↦ by simp [h] at hz]))
    (by simpa using integrableOn_zpow_mul_cexp 0 hz)
    ((tendsto_zero_iff_norm_tendsto_zero.mpr ht).neg.div_const z)]; simp [neg_div]
theorem expIntegralN_one_ofReal {x : ℝ} (hx : 0 < x) :
    expIntegralN 1 (x : ℂ) = (Real.expIntegralE1 x : ℂ) := by
  have hc := MeasureTheory.integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t) / t) 1 hx
  rw [mul_one, smul_eq_mul] at hc
  have hi : IntegrableOn (fun u : ℝ ↦ Real.exp (-x * u) / u) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 1).integrable.mono' (by fun_prop :
      Measurable fun u : ℝ ↦ Real.exp (-x * u) / u).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_pos (zero_lt_one.trans hu)]; exact div_le_self (Real.exp_pos _).le hu.le)
  have hcm := Complex.ofRealCLM.integral_comp_comm hi; simp only [Complex.ofRealCLM_apply] at hcm
  rw [expIntegralN_apply, Real.expIntegralE1_apply, (inv_mul_eq_iff_eq_mul₀ hx.ne').mp hc.symm,
    ← integral_const_mul, show (∫ u in Ioi (1 : ℝ), (x : ℝ) * (Real.exp (-(x * u)) / (x * u))) =
      ∫ u in Ioi (1 : ℝ), Real.exp (-x * u) / u from setIntegral_congr_fun measurableSet_Ioi
      fun _ hu ↦ by field_simp [hx.ne', (zero_lt_one.trans hu).ne'], ← hcm]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    simp; field_simp [ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne']
theorem tendsto_expIntegralE1_add_log_add_gamma :
    Tendsto (fun x : ℝ ↦ Real.expIntegralE1 x + Real.log x + Real.eulerMascheroniConstant)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (show Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[>] 0) (𝓝 0) by
      simpa [mul_zero] using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
        nhdsWithin_le_nhds) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x ⟨hx0, hx1⟩
  rw [show Real.expIntegralE1 x + Real.log x + Real.eulerMascheroniConstant = ∑' n : ℕ, (-1 : ℝ) ^
    n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) from by
    rw [Real.expIntegralE1_eq_tsum hx0]; ring]
  refine norm_tsum_le_two_mul_of_le_half_pow fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos hx0 _), abs_of_pos (by positivity : (0 : ℝ) < _)]
  exact (div_le_self (pow_nonneg hx0.le _) (by
    nlinarith [(by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ (n + 1 : ℕ)),
      (by exact_mod_cast Nat.factorial_pos (n + 1) : (1 : ℝ) ≤ (n + 1).factorial)])).trans
    (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1.le n) hx0.le)
theorem tendsto_expIntegralN_nhdsWithin {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun z : ℂ ↦ expIntegralN n z) (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 (1 / ((n : ℂ) - 1))) := by
  have hn1 : -(n : ℝ) < -1 := by rw [neg_lt_neg_iff]; exact_mod_cast (by omega : 1 < n)
  have hzpow {u : ℝ} (hu : 1 < u) : ((u ^ (-(n : ℝ)) : ℝ) : ℂ) = (u : ℂ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by linarith), Real.rpow_natCast]; push_cast; rfl
  have hint : ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-(n : ℤ)) = 1 / ((n : ℂ) - 1) := by
    have h := Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_rpow_of_lt hn1 zero_lt_one)
    rw [integral_Ioi_rpow_of_lt hn1 zero_lt_one, Real.one_rpow] at h
    simp only [Complex.ofRealCLM_apply] at h
    rw [← setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ hzpow hu, h]; push_cast
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp [show (n : ℂ) - 1 ≠ 0 by exact_mod_cast (by linarith : (n : ℝ) - 1 ≠ 0),
      show -(n : ℂ) + 1 ≠ 0 by exact_mod_cast (by linarith : -(n : ℝ) + 1 ≠ 0)]; ring
  simp_rw [expIntegralN_apply]; rw [← hint]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun u : ℝ ↦ u ^ (-(n : ℝ)))
    (eventually_of_mem self_mem_nhdsWithin fun w hw ↦
      (integrableOn_zpow_mul_cexp n hw).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun w (hw : 0 < w.re) ↦ ae_restrict_mem
      measurableSet_Ioi |>.mono fun u (hu : 1 < u) ↦ by
      rw [norm_mul, ← hzpow hu, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg
        (by linarith) _)]
      refine mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) ?_
      rw [Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le)
        (by linarith))) (integrableOn_Ioi_rpow_of_lt hn1 zero_lt_one)
    (ae_restrict_mem measurableSet_Ioi |>.mono fun u _ ↦ by
      simpa using (by fun_prop : Continuous fun w : ℂ ↦ (u : ℂ) ^ (-(n : ℤ)) *
        exp (-w * (u : ℂ))).tendsto 0 |>.mono_left nhdsWithin_le_nhds)

/-- Polar Wick-rotated propagator (`Eq:Main1` / `Eq:SP`) for `m ≠ 0`, `0 < tau`. -/
theorem baeumerPropagatorClosed_eq_polar {m x tau : ℝ} (hm : m ≠ 0) (htau : 0 < tau) :
    baeumerPropagatorClosed m x tau = (m / Real.pi) * Real.cos (Real.arctan (x / tau)) *
      Real.exp (m * Real.sqrt (x ^ 2 + tau ^ 2) * Real.cos (Real.arctan (x / tau))) *
      Real.besselK 1 (m * Real.sqrt (x ^ 2 + tau ^ 2)) := by
  have hcos : Real.cos (Real.arctan (x / tau)) = tau / Real.sqrt (x ^ 2 + tau ^ 2) := by
    rw [Real.cos_arctan, show Real.sqrt (1 + (x / tau) ^ 2) = Real.sqrt (x ^ 2 + tau ^ 2) / tau by
      rw [show 1 + (x / tau) ^ 2 = (x ^ 2 + tau ^ 2) / tau ^ 2 by field_simp [htau.ne']; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq htau.le], one_div_div]
  rw [baeumerPropagatorClosed_of_ne_zero hm, hcos, show m * Real.sqrt (x ^ 2 + tau ^ 2) *
    (tau / Real.sqrt (x ^ 2 + tau ^ 2)) = m * tau from by
    field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (x ^ 2 + tau ^ 2)).ne']]; ring

/-- **Refuted source claim**: algebraic difference for the inner Wick formula (`0 < m`, `0 < t`,
`x^2 < t^2`). -/
theorem erratum_appx3_wick_inner_diff {m x t : ℝ} (hm : 0 < m) (_ht : 0 < t)
    (hxt : x ^ 2 < t ^ 2) :
    I * ((m : ℂ) / 2) * ((t : ℂ) / (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) *
        exp (I * (m : ℂ) * (t : ℂ)) *
        Complex.hankelH1 1 ((m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ) -
      salpeterPropagator m x t =
      ((m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) / (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) *
        ((1 + I) * ((Real.besselJ 1 (m * Real.sqrt (t ^ 2 - x ^ 2)) : ℂ) -
          (Real.besselY 1 (m * Real.sqrt (t ^ 2 - x ^ 2)) : ℂ))) := by
  let y := m * Real.sqrt (t ^ 2 - x ^ 2)
  have hy : 0 < y := mul_pos hm (Real.sqrt_pos.mpr (sub_pos.mpr hxt))
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [salpeterPropagator_inner hm.ne' hxt, Complex.hankelH1_one_neg_ofReal hy,
    Complex.hankelH1_eq 1 hyC, Complex.hankelH2_eq 1 hyC, show Complex.besselJ 1 (y : ℂ) =
      (Real.besselJ 1 y : ℂ) from by simpa using (Real.ofReal_besselJ_intCast 1 y).symm,
    show Complex.besselY 1 (y : ℂ) = (Real.besselY 1 y : ℂ) from
      (Real.ofReal_besselY_of_pos 1 hy).symm]
  change _ = ((m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) /
    (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) * ((1 + I) * ((Real.besselJ 1 y : ℂ) -
      (Real.besselY 1 y : ℂ)))
  linear_combination ((m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) /
    (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ))) * (Real.besselY 1 y : ℂ) * I_sq

/-- **Refuted source claim**: for every `m > 0` and `x : ℝ`, there exists `t > |x|` where the
printed inner Wick formula disagrees with `salpeterPropagator m x t`. -/
theorem erratum_appx3_wick_inner_ne {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∃ t : ℝ, x ^ 2 < t ^ 2 ∧ 0 < t ∧
      I * ((m : ℂ) / 2) * ((t : ℂ) / (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) *
        exp (I * (m : ℂ) * (t : ℂ)) *
        Complex.hankelH1 1 ((m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ) ≠
      salpeterPropagator m x t := by
  have hex : ∃ y : ℝ, 0 < y ∧ Real.besselJ 1 y ≠ Real.besselY 1 y := by
    by_contra hall; push Not at hall
    have hdJ (y : ℝ) : HasDerivAt (Real.besselJ 0) (-Real.besselJ 1 y) y :=
      (by simpa using Real.hasDerivAt_besselJ_int 0 y : HasDerivAt (Real.besselJ 0) _ y).congr_deriv
        (by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.besselJ_neg_int]; ring)
    obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi (fun y hy ↦
      ((hdJ y).sub (Real.hasDerivAt_besselY0 hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ((hdJ y).sub (Real.hasDerivAt_besselY0 hy)).deriv.trans (by simp [hall y hy])
    let y₀ := 1 / (Real.pi * (|C| + 1)); have hy₀ : 0 < y₀ := by positivity
    have hwr := Real.besselJ_mul_besselY_sub 0 hy₀; dsimp at hC
    rw [zero_add, ← hall y₀ hy₀, show Real.besselY 0 y₀ = Real.besselJ 0 y₀ - C by
      linarith [hC y₀ hy₀]] at hwr
    have hle : |C * Real.besselJ 1 y₀| ≤ |C| := by
      simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg C) (Real.abs_besselJ_int_le_one 1 y₀)
    rw [show C * Real.besselJ 1 y₀ = -2 / (Real.pi * y₀) by linarith, abs_div, abs_neg, abs_two,
      abs_of_pos (mul_pos Real.pi_pos hy₀), show Real.pi * y₀ = 1 / (|C| + 1) by
        dsimp [y₀]; field_simp [Real.pi_pos.ne'], div_div_eq_mul_div, div_one] at hle
    linarith [abs_nonneg C]
  obtain ⟨y, hy, hne⟩ := hex; let t := Real.sqrt (x ^ 2 + (y / m) ^ 2)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hts : t ^ 2 = x ^ 2 + (y / m) ^ 2 := Real.sq_sqrt (by positivity)
  have hxt : x ^ 2 < t ^ 2 := by rw [hts]; linarith [sq_pos_of_pos (div_pos hy hm)]
  refine ⟨t, hxt, ht0, fun heq ↦ ?_⟩
  have hd := erratum_appx3_wick_inner_diff hm ht0 hxt
  rw [heq, sub_self, show m * Real.sqrt (t ^ 2 - x ^ 2) = y by
    rw [hts, add_sub_cancel_left, Real.sqrt_sq (div_pos hy hm).le]; field_simp [hm.ne'],
    zero_eq_mul] at hd
  rcases hd with h | h
  · simp [hm.ne', ht0.ne', Complex.exp_ne_zero, (Real.sqrt_pos.mpr (sub_pos.mpr hxt)).ne'] at h
  · rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd (congrArg Complex.re h1) (by norm_num)
    · exact hne (sub_eq_zero.mp (by simpa using congrArg Complex.re h2))

end Papers.arxiv_2407_00096
end

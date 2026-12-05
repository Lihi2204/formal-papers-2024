module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bartman-Szwarc, Anna Ochal, Mircea
   Sofonea, Domingo A. Tarzia, "A new penalty method for elliptic quasivariational
   inequalities", arXiv:2409.16031v1, https://arxiv.org/abs/2409.16031v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2409_16031.ContactSetup
public import Papers.arxiv_2409_16031.Defs

import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_16031.ConvergenceAndExistence
import Papers.arxiv_2409_16031.PenaltyMethod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Normal Compliance Examples and Finite-Element Discretization (`arxiv-2409.16031`, §4–§5)

Formalization of Section 4 Remark 1–Example 10 (`\label{R1}`, `\label{CC.Example1}`,
`\label{CC.Example2}`, `\label{CC.Example10}`, via `ex1Pν_def`, `ex1Jν_def`, `ex2Pν_def`,
`ex2Jν_def`, `ex3Pν_def`, `ex3Jν_def`) and Section 5 numerical finite-element discretization
(`\label{s6}`, `\mathcal{P}^{ch}`, `\mathcal{P}^{ch}_n`, 2D isotropic Lamé tensor
`\eqref{elastic_tensor}`, and benchmark parameters `E = 12000`, `κ = 0.42`) in
Bartman-Szwarc–Ochal–Sofonea–Tarzia (`arXiv:2409.16031`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16031

open Bornology Filter Function MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

variable {d : ℕ}

/-! ### 1. Normal Compliance Contact Potentials (`\eqref{G12.E0m}`–`\eqref{G.XJ1n}`) -/

section NormalCompliance

/-- Normal compliance potential `j_ν(r) = ∫_0^r p_ν(s) ds` (`\eqref{G.XJ1n}`). -/
def normalCompliancePotential (pν : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, pν s

theorem normalCompliancePotential_def (pν : ℝ → ℝ) :
    normalCompliancePotential pν = fun r ↦ ∫ s in (0 : ℝ)..r, pν s := by rfl

@[simp, grind =] theorem normalCompliancePotential_apply (pν : ℝ → ℝ) (r : ℝ) :
    normalCompliancePotential pν r = ∫ s in (0 : ℝ)..r, pν s := by rfl

/-- Strict derivative of `normalCompliancePotential pν` when `pν` is continuous. -/
theorem hasStrictDerivAt_normalCompliancePotential {pν : ℝ → ℝ} (hp : Continuous pν) (r : ℝ) :
    HasStrictDerivAt (normalCompliancePotential pν) (pν r) r := by
  rw [normalCompliancePotential_def]
  convert hp.integral_hasStrictDerivAt 0 r

private lemma toSpanSingleton_eq_smul_id (c : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]

/-- Clarke subdifferential collapse `∂ j_ν(r) = {p_ν(r)}` for continuous normal compliance. -/
theorem clarkeSubdiff_normalCompliancePotential {pν : ℝ → ℝ} (hp : Continuous pν) (r : ℝ) :
    TauCeti.clarkeSubdiff (normalCompliancePotential pν) r =
      {pν r • ContinuousLinearMap.id ℝ ℝ} := by
  have hsf := (hasStrictDerivAt_normalCompliancePotential hp r).hasStrictFDerivAt
  rw [toSpanSingleton_eq_smul_id] at hsf
  exact TauCeti.clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt hsf

/-- Clarke directional derivative `j_ν⁰(r; w) = p_ν(r) * w` for continuous normal compliance. -/
theorem clarkeDirDeriv_normalCompliancePotential {pν : ℝ → ℝ} (hp : Continuous pν) (r w : ℝ) :
    TauCeti.clarkeDirDeriv (normalCompliancePotential pν) r w = pν r * w := by
  have hsf := (hasStrictDerivAt_normalCompliancePotential hp r).hasStrictFDerivAt
  rw [TauCeti.clarkeDirDeriv_eq_of_hasStrictFDerivAt hsf w]
  simp [smul_eq_mul, mul_comm]

/-- `normalCompliancePotential pν` is locally Lipschitz whenever `pν` is continuous. -/
theorem locallyLipschitz_normalCompliancePotential {pν : ℝ → ℝ} (hp : Continuous pν) :
    LocallyLipschitz (normalCompliancePotential pν) := fun r ↦ by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r - 1) (b := r + 1)).bddAbove_image hp.abs.continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, ball r 1, ball_mem_nhds r one_pos,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hsub : normalCompliancePotential pν x - normalCompliancePotential pν y =
      ∫ s in y..x, pν s := by
    rw [normalCompliancePotential_apply, normalCompliancePotential_apply]
    exact intervalIntegral.integral_interval_sub_left
      (hp.intervalIntegrable 0 x) (hp.intervalIntegrable 0 y)
  have hbd : ∀ s ∈ uIoc y x, ‖pν s‖ ≤ max M 0 := fun s hs ↦ by
    have hxy : uIoc y x ⊆ Icc (r - 1) (r + 1) := Ioc_subset_Icc_self.trans <| uIcc_subset_Icc
      (by rw [mem_ball, Real.dist_eq, abs_lt] at hy; constructor <;> linarith)
      (by rw [mem_ball, Real.dist_eq, abs_lt] at hx; constructor <;> linarith)
    exact (Real.norm_eq_abs _).le.trans ((hM ⟨s, hxy hs, rfl⟩).trans (le_max_left _ _))
  rw [Real.dist_eq, Real.dist_eq, hsub, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq rfl

/-- `normalCompliancePotential pν` is Clarke regular whenever `pν` is continuous. -/
theorem isClarkeRegular_normalCompliancePotential {pν : ℝ → ℝ} (hp : Continuous pν) :
    IsClarkeRegular (normalCompliancePotential pν) := isClarkeRegular_iff.2 fun r w ↦ by
  rw [clarkeDirDeriv_normalCompliancePotential hp r w]
  have hderiv := (hasStrictDerivAt_normalCompliancePotential hp r).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hcont : Continuous (fun t : ℝ ↦ r + t * w) := by fun_prop
    have ht0 : Tendsto (fun t : ℝ ↦ r + t * w) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
      have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_mul, add_zero] at h
    have hmap : Tendsto (fun t : ℝ ↦ r + t * w) (𝓝[>] (0 : ℝ)) (𝓝[≠] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht0,
        Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
          simp [mem_compl_iff, mem_singleton_iff, mul_ne_zero ht.ne' hw]⟩
    refine ((hderiv.comp hmap).mul_const w).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    rw [slope_def_field, add_sub_cancel_left, smul_eq_mul]
    field_simp [ht.ne', hw]

/-- Remark 1 (`\eqref{j1'}`): nonnegativity and vanishing on `r < 0` imply `(j1n)`. -/
theorem normalCompliance_isNormalPotentialNegCone {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {pν : ℝ → ℝ} (hp_cont : Continuous pν)
    (hp_nonneg : ∀ r, 0 ≤ pν r) (hp_neg : ∀ r < 0, pν r = 0) :
    IsNormalPotentialNegCone Ω Γ₃ (fun _ ↦ normalCompliancePotential pν) :=
  isNormalPotentialNegCone_iff.2 <| Eventually.of_forall fun _ r s hs ↦ by
    rw [clarkeDirDeriv_normalCompliancePotential hp_cont]
    rcases lt_or_ge r 0 with hr | hr
    · rw [hp_neg r hr, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hp_nonneg r) (by linarith)

/-- Remark 1 (`\eqref{j2'}`): positivity on `r > 0` yields sign-detection `(j2n)`. -/
theorem normalCompliance_isNormalPotentialPosNeg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {pν : ℝ → ℝ} (hp_cont : Continuous pν)
    (hp_pos : ∀ r : ℝ, 0 < r → 0 < pν r) :
    IsNormalPotentialPosNeg Ω Γ₃ (fun _ ↦ normalCompliancePotential pν) :=
  isNormalPotentialPosNeg_iff.2 <| Eventually.of_forall fun _ r hr ↦ by
    by_contra! hgt
    have h0 := hr 0 le_rfl
    rw [clarkeDirDeriv_normalCompliancePotential hp_cont, zero_sub] at h0
    have hlt : pν r * (-r) < 0 := mul_neg_of_pos_of_neg (hp_pos r hgt) (neg_lt_zero.mpr hgt)
    linarith

/-- Normal compliance potential satisfies `(jnu)` (`\eqref{jnu}`) with `d_ν = 0`. -/
theorem normalCompliance_isAdmissibleNormalPotential {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {c₀ c₁ : ℝ} {pν : ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hp_cont : Continuous pν)
    (hp_nonneg : ∀ r, 0 ≤ pν r) (hp_neg : ∀ r < 0, pν r = 0)
    (hp_growth : ∀ r, |pν r| ≤ c₀ + c₁ * |r|) :
    IsAdmissibleNormalPotential Ω Γ₃ c₀ c₁ 0 (fun _ ↦ normalCompliancePotential pν) := by
  refine isAdmissibleNormalPotential_iff.2 ⟨hc₀, hc₁, le_rfl,
    fun _ ↦ aestronglyMeasurable_const, ⟨0, MemLp.zero, by simp [normalCompliancePotential_apply]⟩,
    Eventually.of_forall fun _ ↦ locallyLipschitz_normalCompliancePotential hp_cont,
    Eventually.of_forall fun _ r ζ hζ ↦ ?_,
    isNormalPotentialNonnegDissip_of_isNormalPotentialNegCone
      (normalCompliance_isNormalPotentialNegCone hp_cont hp_nonneg hp_neg),
    Eventually.of_forall fun _ ↦ isClarkeRegular_normalCompliancePotential hp_cont⟩
  rw [clarkeSubdiff_normalCompliancePotential hp_cont, mem_singleton_iff] at hζ
  subst hζ; rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  exact hp_growth r

end NormalCompliance

/-! ### 2. Examples 1, 2, and 10 (`\label{CC.Example1}`–`\label{CC.Example10}`) -/

section ContactExamples

/-- Example 1 normal compliance response `p_ν(r) = a r_+` (`\label{CC.Example1}`). -/
def ex1Pν (a r : ℝ) : ℝ := if r < 0 then 0 else a * r

theorem ex1Pν_def (a : ℝ) : ex1Pν a = fun r ↦ if r < 0 then 0 else a * r := by rfl

@[simp, grind =] theorem ex1Pν_apply (a r : ℝ) : ex1Pν a r = if r < 0 then 0 else a * r := by rfl

/-- Example 1 normal compliance potential `j_ν(r) = (a / 2) r_+^2` (`\label{CC.Example1}`). -/
def ex1Jν (a r : ℝ) : ℝ := if r < 0 then 0 else a * r ^ 2 / 2

theorem ex1Jν_def (a : ℝ) : ex1Jν a = fun r ↦ if r < 0 then 0 else a * r ^ 2 / 2 := by rfl

@[simp, grind =] theorem ex1Jν_apply (a r : ℝ) :
    ex1Jν a r = if r < 0 then 0 else a * r ^ 2 / 2 := by rfl

private lemma ex1Pν_eq_max (a r : ℝ) : ex1Pν a r = a * max r 0 := by
  rw [ex1Pν_apply]; split_ifs with h
  · rw [max_eq_right h.le, mul_zero]
  · rw [max_eq_left (not_lt.mp h)]

theorem continuous_ex1Pν (a : ℝ) : Continuous (ex1Pν a) := by
  simp_rw [funext (ex1Pν_eq_max a)]; exact continuous_const.mul (continuous_id.max continuous_const)

/-- `ex1Jν a r = ∫_0^r ex1Pν a s ds` (`\eqref{G.XJ1n}`). -/
theorem ex1Jν_eq_integral (a r : ℝ) : ex1Jν a r = normalCompliancePotential (ex1Pν a) r := by
  rw [normalCompliancePotential_apply, ex1Jν_apply]; split_ifs with hr
  · have hcongr : (uIoo 0 r).EqOn (ex1Pν a) 0 := fun s hs ↦ by
      rw [uIoo_of_ge hr.le] at hs; rw [ex1Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]; rfl
    simpa using (intervalIntegral.integral_congr_uIoo hcongr).symm
  · have hcongr : EqOn (ex1Pν a) (fun s ↦ a * s) (uIcc 0 r) := fun s hs ↦ by
      rw [uIcc_of_le (not_lt.mp hr)] at hs
      rw [ex1Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    ring

private lemma ex1Pν_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 ≤ ex1Pν a r := by
  rw [ex1Pν_apply]; split_ifs with h; exacts [le_rfl, mul_nonneg ha.le (not_lt.mp h)]

theorem ex1_isAdmissibleNormalPotential {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ} (ha : 0 < a) :
    IsAdmissibleNormalPotential Ω Γ₃ 0 a 0 (fun _ ↦ ex1Jν a) := by
  simp_rw [funext (ex1Jν_eq_integral a)]
  refine normalCompliance_isAdmissibleNormalPotential le_rfl ha.le (continuous_ex1Pν a)
    (ex1Pν_nonneg ha) (fun r hr ↦ by rw [ex1Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h])
    fun r ↦ by
      rw [ex1Pν_apply]; split_ifs with h
      · simp [mul_nonneg ha.le (abs_nonneg r)]
      · rw [zero_add, abs_mul, abs_of_pos ha, abs_of_nonneg (not_lt.mp h)]

theorem ex1_isNormalPotentialNegCone {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ} (ha : 0 < a) :
    IsNormalPotentialNegCone Ω Γ₃ (fun _ ↦ ex1Jν a) := by
  simp_rw [funext (ex1Jν_eq_integral a)]
  exact normalCompliance_isNormalPotentialNegCone (continuous_ex1Pν a) (ex1Pν_nonneg ha)
    fun r hr ↦ by rw [ex1Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

theorem ex1_isNormalPotentialPosNeg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ} (ha : 0 < a) :
    IsNormalPotentialPosNeg Ω Γ₃ (fun _ ↦ ex1Jν a) := by
  simp_rw [funext (ex1Jν_eq_integral a)]
  exact normalCompliance_isNormalPotentialPosNeg (continuous_ex1Pν a) fun r hr ↦ by
    rw [ex1Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr.not_gt]; exact mul_pos ha hr

/-- Example 2 elastic–perfect plastic response `p_ν` (`\label{CC.Example2}`). -/
def ex2Pν (a l r : ℝ) : ℝ := if r < 0 then 0 else if r ≤ l then a * r else a * l

theorem ex2Pν_def (a l : ℝ) :
    ex2Pν a l = fun r ↦ if r < 0 then 0 else if r ≤ l then a * r else a * l := by rfl

@[simp, grind =] theorem ex2Pν_apply (a l r : ℝ) :
    ex2Pν a l r = if r < 0 then 0 else if r ≤ l then a * r else a * l := by rfl

/-- Example 2 elastic–perfect plastic potential `j_ν` (`\label{CC.Example2}`). -/
def ex2Jν (a l r : ℝ) : ℝ :=
  if r < 0 then 0 else if r ≤ l then a * r ^ 2 / 2 else a * l * r - a * l ^ 2 / 2

theorem ex2Jν_def (a l : ℝ) :
    ex2Jν a l = fun r ↦
      if r < 0 then 0 else if r ≤ l then a * r ^ 2 / 2 else a * l * r - a * l ^ 2 / 2 := by rfl

@[simp, grind =] theorem ex2Jν_apply (a l r : ℝ) :
    ex2Jν a l r =
      if r < 0 then 0 else if r ≤ l then a * r ^ 2 / 2 else a * l * r - a * l ^ 2 / 2 := by rfl

private lemma ex2Pν_eq_min_max {a l : ℝ} (hl : 0 < l) (r : ℝ) :
    ex2Pν a l r = a * min (max r 0) l := by
  rw [ex2Pν_apply]; split_ifs with h0 hl'
  · rw [max_eq_right h0.le, min_eq_left hl.le, mul_zero]
  · rw [max_eq_left (not_lt.mp h0), min_eq_left hl']
  · rw [max_eq_left (not_lt.mp h0), min_eq_right (not_le.mp hl').le]

theorem continuous_ex2Pν {a l : ℝ} (hl : 0 < l) : Continuous (ex2Pν a l) := by
  simp_rw [funext (ex2Pν_eq_min_max hl)]
  exact continuous_const.mul ((continuous_id.max continuous_const).min continuous_const)

/-- `ex2Jν a l r = ∫_0^r ex2Pν a l s ds` (`\eqref{G.XJ1n}`). -/
theorem ex2Jν_eq_integral {a l : ℝ} (hl : 0 < l) (r : ℝ) :
    ex2Jν a l r = normalCompliancePotential (ex2Pν a l) r := by
  rw [normalCompliancePotential_apply, ex2Jν_apply]
  have hcont := continuous_ex2Pν (a := a) hl
  split_ifs with hr hrl
  · have hcongr : (uIoo 0 r).EqOn (ex2Pν a l) 0 := fun s hs ↦ by
      rw [uIoo_of_ge hr.le] at hs; rw [ex2Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]; rfl
    simpa using (intervalIntegral.integral_congr_uIoo hcongr).symm
  · have hcongr : EqOn (ex2Pν a l) (fun s ↦ a * s) (uIcc 0 r) := fun s hs ↦ by
      rw [uIcc_of_le (not_lt.mp hr)] at hs
      rw [ex2Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1),
        ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans hrl) h]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    ring
  · have h1 : ∫ s in (0 : ℝ)..l, ex2Pν a l s = a * l ^ 2 / 2 := by
      have hcongr : EqOn (ex2Pν a l) (fun s ↦ a * s) (uIcc 0 l) := fun s hs ↦ by
        rw [uIcc_of_le hl.le] at hs
        rw [ex2Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1),
          ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
      ring
    have h2 : ∫ s in l..r, ex2Pν a l s = (r - l) * (a * l) := by
      have hcongr : (uIoo l r).EqOn (ex2Pν a l) (fun _ ↦ a * l) := fun s hs ↦ by
        rw [uIoo_of_le (not_le.mp hrl).le] at hs
        rw [ex2Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hl.le.trans hs.1.le)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)]
      rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_const, smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 l) (hcont.intervalIntegrable l r), h1, h2]; ring

private lemma ex2Pν_nonneg {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (r : ℝ) : 0 ≤ ex2Pν a l r := by
  rw [ex2Pν_apply]; split_ifs with h0 hl'
  exacts [le_rfl, mul_nonneg ha.le (not_lt.mp h0), mul_nonneg ha.le hl.le]

theorem ex2_isAdmissibleNormalPotential {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    IsAdmissibleNormalPotential Ω Γ₃ (a * l) 0 0 (fun _ ↦ ex2Jν a l) := by
  simp_rw [funext (ex2Jν_eq_integral hl)]
  refine normalCompliance_isAdmissibleNormalPotential (mul_nonneg ha.le hl.le) le_rfl
    (continuous_ex2Pν hl) (ex2Pν_nonneg ha hl)
    (fun r hr ↦ by rw [ex2Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]) fun r ↦ ?_
  rw [zero_mul, add_zero, ex2Pν_apply]; split_ifs with h0 hl'
  · rw [abs_zero]; exact mul_nonneg ha.le hl.le
  · rw [abs_mul, abs_of_pos ha, abs_of_nonneg (not_lt.mp h0)]
    exact mul_le_mul_of_nonneg_left hl' ha.le
  · rw [abs_of_nonneg (mul_nonneg ha.le hl.le)]

theorem ex2_isNormalPotentialNegCone {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    IsNormalPotentialNegCone Ω Γ₃ (fun _ ↦ ex2Jν a l) := by
  simp_rw [funext (ex2Jν_eq_integral hl)]
  exact normalCompliance_isNormalPotentialNegCone (continuous_ex2Pν hl) (ex2Pν_nonneg ha hl)
    fun r hr ↦ by rw [ex2Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

theorem ex2_isNormalPotentialPosNeg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    IsNormalPotentialPosNeg Ω Γ₃ (fun _ ↦ ex2Jν a l) := by
  simp_rw [funext (ex2Jν_eq_integral hl)]
  refine normalCompliance_isNormalPotentialPosNeg (continuous_ex2Pν hl) fun r hr ↦ ?_
  rw [ex2Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr.not_gt]
  split_ifs with hl'; exacts [mul_pos ha hr, mul_pos ha hl]

/-- Example 10 softening normal compliance response `p_ν` (`\label{CC.Example10}`). -/
def ex3Pν (a b r : ℝ) : ℝ :=
  if r < 0 then 0 else if r ≤ b then (a + Real.exp (-b)) / b * r else Real.exp (-r) + a

theorem ex3Pν_def (a b : ℝ) :
    ex3Pν a b = fun r ↦
      if r < 0 then 0 else if r ≤ b then (a + Real.exp (-b)) / b * r else Real.exp (-r) + a := by
  rfl

@[simp, grind =] theorem ex3Pν_apply (a b r : ℝ) :
    ex3Pν a b r =
      if r < 0 then 0 else if r ≤ b then (a + Real.exp (-b)) / b * r else Real.exp (-r) + a := by
  rfl

/-- Example 10 nonconvex softening potential `j_ν` (`\label{CC.Example10}`). -/
def ex3Jν (a b r : ℝ) : ℝ :=
  if r < 0 then 0
  else if r ≤ b then (a + Real.exp (-b)) / (2 * b) * r ^ 2
  else a * r - Real.exp (-r) + ((b + 2) * Real.exp (-b) - a * b) / 2

theorem ex3Jν_def (a b : ℝ) :
    ex3Jν a b = fun r ↦
      if r < 0 then 0
      else if r ≤ b then (a + Real.exp (-b)) / (2 * b) * r ^ 2
      else a * r - Real.exp (-r) + ((b + 2) * Real.exp (-b) - a * b) / 2 := by rfl

@[simp, grind =] theorem ex3Jν_apply (a b r : ℝ) :
    ex3Jν a b r =
      if r < 0 then 0
      else if r ≤ b then (a + Real.exp (-b)) / (2 * b) * r ^ 2
      else a * r - Real.exp (-r) + ((b + 2) * Real.exp (-b) - a * b) / 2 := by rfl

private lemma ex3Pν_eq_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (r : ℝ) :
    ex3Pν a b r = max 0 (if r ≤ b then (a + Real.exp (-b)) / b * r else Real.exp (-r) + a) := by
  rw [ex3Pν_apply]
  have hc : 0 < (a + Real.exp (-b)) / b := div_pos (by positivity) hb
  split_ifs with h0 hrb
  · exact (max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le h0.le)).symm
  · linarith
  · exact (max_eq_right (mul_nonneg hc.le (not_lt.mp h0))).symm
  · exact (max_eq_right (by positivity)).symm

theorem continuous_ex3Pν {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : Continuous (ex3Pν a b) := by
  simp_rw [funext (ex3Pν_eq_max ha hb)]
  refine continuous_const.max (Continuous.if_le (continuous_const.mul continuous_id)
    ((Real.continuous_exp.comp continuous_neg).add continuous_const) continuous_id continuous_const
    fun r hr ↦ ?_)
  rw [hr]; field_simp [hb.ne']; ring

/-- `ex3Jν a b r = ∫_0^r ex3Pν a b s ds` (`\eqref{G.XJ1n}`). -/
theorem ex3Jν_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (r : ℝ) :
    ex3Jν a b r = normalCompliancePotential (ex3Pν a b) r := by
  rw [normalCompliancePotential_apply, ex3Jν_apply]
  have hcont := continuous_ex3Pν ha hb
  split_ifs with hr hrb
  · have hcongr : (uIoo 0 r).EqOn (ex3Pν a b) 0 := fun s hs ↦ by
      rw [uIoo_of_ge hr.le] at hs; rw [ex3Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]; rfl
    simpa using (intervalIntegral.integral_congr_uIoo hcongr).symm
  · have hcongr : EqOn (ex3Pν a b) (fun s ↦ (a + Real.exp (-b)) / b * s) (uIcc 0 r) :=
      fun s hs ↦ by
        rw [uIcc_of_le (not_lt.mp hr)] at hs
        rw [ex3Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1),
          ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans hrb) h]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    ring
  · have h1 : ∫ s in (0 : ℝ)..b, ex3Pν a b s = (a + Real.exp (-b)) * b / 2 := by
      have hcongr : EqOn (ex3Pν a b) (fun s ↦ (a + Real.exp (-b)) / b * s) (uIcc 0 b) :=
        fun s hs ↦ by
          rw [uIcc_of_le hb.le] at hs
          rw [ex3Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1),
            ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
      field_simp [hb.ne']; ring
    have h2 : ∫ s in b..r, ex3Pν a b s = Real.exp (-b) - Real.exp (-r) + a * (r - b) := by
      have hcongr : (uIoo b r).EqOn (ex3Pν a b) (fun s ↦ Real.exp (-s) + a) := fun s hs ↦ by
        rw [uIoo_of_le (not_le.mp hrb).le] at hs
        rw [ex3Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hb.le.trans hs.1.le)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)]
      have hexp_int : ∫ s in b..r, Real.exp (-s) = Real.exp (-b) - Real.exp (-r) := by
        have h1 := intervalIntegral.integral_comp_neg (a := b) (b := r) Real.exp
        rw [integral_exp] at h1; linarith
      have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
        Real.continuous_exp.comp continuous_neg
      rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_add
        (hexp_cont.intervalIntegrable b r) (continuous_const.intervalIntegrable b r),
        hexp_int, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b r), h1, h2]
    field_simp [hb.ne']; ring

private lemma ex3Pν_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (r : ℝ) : 0 ≤ ex3Pν a b r := by
  rw [ex3Pν_apply]; split_ifs with h0 hrb
  exacts [le_rfl, mul_nonneg (div_nonneg (by positivity) hb.le) (not_lt.mp h0), by positivity]

private lemma ex3Pν_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (r : ℝ) :
    |ex3Pν a b r| ≤ a + 1 := by
  rw [abs_of_nonneg (ex3Pν_nonneg ha hb r), ex3Pν_apply]; split_ifs with h0 hrb
  · linarith
  · have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hrb (div_nonneg (by positivity) hb.le)).trans
      ((div_mul_cancel₀ _ hb.ne').le.trans (by linarith))
  · have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [not_le.mp hrb])
    linarith

theorem ex3_isAdmissibleNormalPotential {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsAdmissibleNormalPotential Ω Γ₃ (a + 1) 0 0 (fun _ ↦ ex3Jν a b) := by
  simp_rw [funext (ex3Jν_eq_integral ha hb)]
  exact normalCompliance_isAdmissibleNormalPotential (by linarith) le_rfl (continuous_ex3Pν ha hb)
    (ex3Pν_nonneg ha hb) (fun r hr ↦ by rw [ex3Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h])
    fun r ↦ by simpa using ex3Pν_bound ha hb r

theorem ex3_isNormalPotentialNegCone {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsNormalPotentialNegCone Ω Γ₃ (fun _ ↦ ex3Jν a b) := by
  simp_rw [funext (ex3Jν_eq_integral ha hb)]
  exact normalCompliance_isNormalPotentialNegCone (continuous_ex3Pν ha hb) (ex3Pν_nonneg ha hb)
    fun r hr ↦ by rw [ex3Pν_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

theorem ex3_isNormalPotentialPosNeg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsNormalPotentialPosNeg Ω Γ₃ (fun _ ↦ ex3Jν a b) := by
  simp_rw [funext (ex3Jν_eq_integral ha hb)]
  refine normalCompliance_isNormalPotentialPosNeg (continuous_ex3Pν ha hb) fun r hr ↦ ?_
  rw [ex3Pν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr.not_gt]
  split_ifs with hrb; exacts [mul_pos (div_pos (by positivity) hb) hr, by positivity]

/-- Softening potential `ex3Jν a b` is non-convex (`\label{CC.Example10}`, `main.tex:1174-1177`). -/
theorem not_convexOn_ex3Jν {a b : ℝ} (hb : 0 < b) : ¬ ConvexOn ℝ Set.univ (ex3Jν a b) := by
  intro hconv
  have hmid := hconv.2 (mem_univ b) (mem_univ (b + 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (b + 2) = b + 1 by
    rw [smul_eq_mul, smul_eq_mul]; ring] at hmid
  have hjb : ex3Jν a b b = a * b - Real.exp (-b) + ((b + 2) * Real.exp (-b) - a * b) / 2 := by
    rw [ex3Jν_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb.not_gt,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; field_simp [hb.ne']; ring
  have hjb1 : ex3Jν a b (b + 1) =
      a * (b + 1) - Real.exp (-(b + 1)) + ((b + 2) * Real.exp (-b) - a * b) / 2 := by
    rw [ex3Jν_apply, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith)]
  have hjb2 : ex3Jν a b (b + 2) =
      a * (b + 2) - Real.exp (-(b + 2)) + ((b + 2) * Real.exp (-b) - a * b) / 2 := by
    rw [ex3Jν_apply, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith)]
  rw [hjb, hjb1, hjb2, smul_eq_mul, smul_eq_mul] at hmid
  have hexp1 : Real.exp (-b) = Real.exp (-(b + 2)) * (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(b + 1)) = Real.exp (-(b + 2)) * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : 0 < Real.exp (-(b + 2)) * (Real.exp 1 - 1) ^ 2 := mul_pos (Real.exp_pos _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr one_pos).ne'))
  linarith

end ContactExamples

/-! ### 3. Section 5 FEM Discretization (`\label{s6}`, `\mathcal{P}^{ch}`, `\mathcal{P}^{ch}_n`) -/

section FEMDiscretization

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "σ∂" => euclideanSurfaceMeasure

section DiscreteProblems

variable {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}

/-- Discrete unilateral constraint set `K^h = K ∩ V^h` viewed inside `V^h`. -/
def discreteContactK (Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) : Set Vh :=
  {v : Vh | (v : ContactSpace hd hΩ Γ₁) ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas}

theorem discreteContactK_def (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) :
    discreteContactK Γ₃ ν hν hν_meas Vh =
      {v : Vh | (v : ContactSpace hd hΩ Γ₁) ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas} := by rfl

@[simp, grind =] theorem mem_discreteContactK_iff {Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)} {v : Vh} :
    v ∈ discreteContactK Γ₃ ν hν hν_meas Vh ↔
      (v : ContactSpace hd hΩ Γ₁) ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas := Iff.rfl

/-- Discrete Problem `\mathcal{P}^{ch}` (`main.tex:1205-1212`) on a subspace `Vh ≤ V`. -/
def IsSolPch (Γ₂ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (ℱ : Euc → SymmTensor d → SymmTensor d) (F_b : Euc → ℝ)
    (f₀ f₂ : Euc → Euc) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) (u : Vh) : Prop :=
  u ∈ discreteContactK Γ₃ ν hν hν_meas Vh ∧ ∀ v ∈ discreteContactK Γ₃ ν hν hν_meas Vh,
    (∫ x in ↑Ω, ⟪f₀ x, valueVecEval
      (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
      (∫ x in Γ₂, ⟪f₂ x, traceVecEval
        (contactTraceL hd hΩ Γ₁ Γ₂ ((v - u : Vh) : ContactSpace hd hΩ Γ₁)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
    (∫ x in ↑Ω, ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
      strainEval ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x -
        strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
      ∫ x in Γ₃, F_b x * (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas
        (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁))) x‖ - ‖traceVecEval
        (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃
          (u : ContactSpace hd hΩ Γ₁))) x‖) ∂σ∂ ↑Ω

@[simp, grind =] theorem isSolPch_iff {Γ₂ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {ℱ : Euc → SymmTensor d → SymmTensor d} {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    {Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)} {u : Vh} :
    IsSolPch Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ Vh u ↔
      u ∈ discreteContactK Γ₃ ν hν hν_meas Vh ∧ ∀ v ∈ discreteContactK Γ₃ ν hν hν_meas Vh,
        (∫ x in ↑Ω, ⟪f₀ x, valueVecEval
          (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
          (∫ x in Γ₂, ⟪f₂ x, traceVecEval
            (contactTraceL hd hΩ Γ₁ Γ₂ ((v - u : Vh) : ContactSpace hd hΩ Γ₁)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
        (∫ x in ↑Ω, ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
          strainEval ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x -
            strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
          ∫ x in Γ₃, F_b x * (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas
            (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁))) x‖ - ‖traceVecEval
            (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃
              (u : ContactSpace hd hΩ Γ₁))) x‖) ∂σ∂ ↑Ω := Iff.rfl

/-- Discrete penalty Problem `\mathcal{P}^{ch}_n` (`main.tex:1215-1222`) on `Vh ≤ V`. -/
def IsSolPchn (Γ₂ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (ℱ : Euc → SymmTensor d → SymmTensor d) (F_b : Euc → ℝ)
    (f₀ f₂ : Euc → Euc) (jν : Euc → ℝ → ℝ) (lam : ℝ)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) (u : Vh) : Prop :=
  ∀ v : Vh,
    (∫ x in ↑Ω, ⟪f₀ x, valueVecEval
      (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
      (∫ x in Γ₂, ⟪f₂ x, traceVecEval
        (contactTraceL hd hΩ Γ₁ Γ₂ ((v - u : Vh) : ContactSpace hd hΩ Γ₁)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
    (∫ x in ↑Ω, ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
      strainEval ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x -
        strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
      (∫ x in Γ₃, F_b x * (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas
        (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁))) x‖ - ‖traceVecEval
        (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃
          (u : ContactSpace hd hΩ Γ₁))) x‖) ∂σ∂ ↑Ω) +
      lam⁻¹ * ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁)) x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁)) x -
          normalCompL Γ₃ ν hν hν_meas
            (contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁)) x) ∂σ∂ ↑Ω

@[simp, grind =] theorem isSolPchn_iff {Γ₂ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {ℱ : Euc → SymmTensor d → SymmTensor d} {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    {jν : Euc → ℝ → ℝ} {lam : ℝ} {Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)} {u : Vh} :
    IsSolPchn Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν lam Vh u ↔
      ∀ v : Vh,
        (∫ x in ↑Ω, ⟪f₀ x, valueVecEval
          (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
          (∫ x in Γ₂, ⟪f₂ x, traceVecEval
            (contactTraceL hd hΩ Γ₁ Γ₂ ((v - u : Vh) : ContactSpace hd hΩ Γ₁)) x⟫_ℝ ∂σ∂ ↑Ω) ≤
        (∫ x in ↑Ω, ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
          strainEval ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x -
            strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) +
          (∫ x in Γ₃, F_b x * (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas
            (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁))) x‖ - ‖traceVecEval
            (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃
              (u : ContactSpace hd hΩ Γ₁))) x‖) ∂σ∂ ↑Ω) +
          lam⁻¹ * ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
            (normalCompL Γ₃ ν hν hν_meas
              (contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁)) x)
            (normalCompL Γ₃ ν hν hν_meas
              (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁)) x -
              normalCompL Γ₃ ν hν hν_meas
                (contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁)) x) ∂σ∂ ↑Ω := Iff.rfl

/-- Constant normal trace surjectivity within a discrete subspace `Vh ≤ V`.

Scope note: this is an abstract compatibility hypothesis on the finite-element subspace `Vh`
(mirroring `\eqref{bdd}` at the discrete level, e.g. realized on flat contact boundaries by
piecewise-linear hat functions with constant normal displacement on `Γ₃`). Constructing a
concrete triangulated mesh/FE space witness is outside the scope of the abstract FEM convergence
theorems below. -/
def HasDiscreteConstantNormalTrace (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) : Prop :=
  ∀ s : ℝ, ∃ v : Vh, (normalCompL Γ₃ ν hν hν_meas
    (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁)) : Euc → ℝ) =ᵐ[
      (σ∂ ↑Ω).restrict Γ₃] fun _ ↦ s

@[simp, grind =] theorem hasDiscreteConstantNormalTrace_iff {Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)} :
    HasDiscreteConstantNormalTrace Γ₃ ν hν hν_meas Vh ↔
      ∀ s : ℝ, ∃ v : Vh, (normalCompL Γ₃ ν hν hν_meas
        (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁)) : Euc → ℝ) =ᵐ[
          (σ∂ ↑Ω).restrict Γ₃] fun _ ↦ s := Iff.rfl

private lemma isFiniteMeasure_surface {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) : IsFiniteMeasure (σ∂ (Ω : Set Euc)) :=
  ⟨by rw [euclideanSurfaceMeasure_univ]
      have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
      rwa [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt⟩

private lemma integrable_mul_norm_of_memLp' {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α} {f : α → E} {g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ ∧
      ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hprod : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[μ] fun x ↦ ⟪hf.norm.toLp _ x, hg.norm.toLp _ x⟫_ℝ := by
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply]
  refine ⟨(L2.integrable_inner (hf.norm.toLp _) (hg.norm.toLp _)).congr hprod.symm, ?_⟩
  rw [integral_congr_ae hprod, ← L2.inner_def]
  exact (real_inner_le_norm _ _).trans_eq (by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hf.aestronglyMeasurable,
      eLpNorm_norm _ hg.aestronglyMeasurable])

private lemma strainNorm_le_norm (v : ContactSpace hd hΩ Γ₁) : strainNorm v ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  have h1 := pow_le_pow_left₀ (strainNorm_nonneg v)
    (norm_sobolevSymmStrainL_le_norm_sobolevGradL (v : SobolevH1Vec Ω)) 2
  have h2 : ‖sobolevGradL (v : SobolevH1Vec Ω)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← Submodule.norm_coe v, norm_sobolevH1Vec_sq_eq]
    linarith [sq_nonneg ‖sobolevH1VecValueL (v : SobolevH1Vec Ω)‖]
  exact h1.trans h2

private lemma eLpNorm_strainEval_eq (u : ContactSpace hd hΩ Γ₁) :
    (eLpNorm (strainEval (u : SobolevH1Vec Ω)) 2 (volume.restrict ↑Ω)).toReal = strainNorm u := by
  have hmem := memLp_strainEval (u : SobolevH1Vec Ω)
  have hsq : ‖hmem.toLp _‖ ^ 2 = strainNorm u ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : (fun x ↦ ‖hmem.toLp _ x‖ ^ 2) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ ⟪strainEval (u : SobolevH1Vec Ω) x, strainEval (u : SobolevH1Vec Ω) x⟫_ℝ :=
      hmem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hcongr, integral_inner_strainEval_eq, real_inner_self_eq_norm_sq]; rfl
  rw [← Lp.norm_toLp _ hmem]
  exact (sq_eq_sq₀ (norm_nonneg _) (strainNorm_nonneg u)).mp hsq

private lemma eLpNorm_valueVecEval_le (u : SobolevH1Vec Ω) :
    (eLpNorm (valueVecEval u) 2 (volume.restrict ↑Ω)).toReal ≤ ‖u‖ := by
  have hmem := memLp_valueVecEval u; rw [← Lp.norm_toLp _ hmem]
  refine le_of_sq_le_sq ?_ (norm_nonneg u); rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hcongr : (fun x ↦ ‖hmem.toLp _ x‖ ^ 2) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ ∑ i : Fin d, ‖sobolevH1VecValueL u i x‖ ^ 2 :=
    hmem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, EuclideanSpace.norm_sq_eq]; rfl
  rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun i _ ↦
    (Lp.memLp (sobolevH1VecValueL u i)).norm.integrable_sq]
  have hsum : (∑ i : Fin d, ∫ x in ↑Ω, ‖sobolevH1VecValueL u i x‖ ^ 2) =
      ‖sobolevH1VecValueL u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ Lp.integral_norm_sq_eq_norm_sq _
  rw [hsum, norm_sobolevH1Vec_sq_eq]; linarith [sq_nonneg ‖sobolevGradL u‖]

private lemma eLpNorm_traceVecEval_eq {Γ : Set Euc} (ξ : TraceSpace Ω Γ) :
    (eLpNorm (traceVecEval ξ) 2 ((σ∂ ↑Ω).restrict Γ)).toReal = ‖ξ‖ := by
  have hmem := memLp_traceVecEval ξ; rw [← Lp.norm_toLp _ hmem]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg ξ)).mp ?_; rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hcongr : (fun x ↦ ‖hmem.toLp _ x‖ ^ 2) =ᵐ[(σ∂ ↑Ω).restrict Γ]
      fun x ↦ ∑ i : Fin d, ‖ξ i x‖ ^ 2 :=
    hmem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, EuclideanSpace.norm_sq_eq]; rfl
  rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun i _ ↦
    (Lp.memLp (ξ i)).norm.integrable_sq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ Lp.integral_norm_sq_eq_norm_sq (ξ i)

private lemma strainEval_add_ae (u v : SobolevH1Vec Ω) :
    strainEval (u + v) =ᵐ[volume.restrict ↑Ω] fun x ↦ strainEval u x + strainEval v x := by
  have hc : ∀ i j : Fin d, ((sobolevSymmStrainL (u + v) i j : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ sobolevSymmStrainL u i j x + sobolevSymmStrainL v i j x :=
    fun i j ↦ by rw [map_add]; exact (Lp.coeFn_add _ _).mono fun _ hx ↦ hx
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hc i)] with x hx
  exact Subtype.ext <| PiLp.ext fun i ↦ PiLp.ext fun j ↦ hx i j

private lemma strainEval_smul_ae (c : ℝ) (u : SobolevH1Vec Ω) :
    strainEval (c • u) =ᵐ[volume.restrict ↑Ω] fun x ↦ c • strainEval u x := by
  have hc : ∀ i j : Fin d, ((sobolevSymmStrainL (c • u) i j : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ c * sobolevSymmStrainL u i j x :=
    fun i j ↦ by rw [map_smul]; exact (Lp.coeFn_smul _ _).mono fun _ hx ↦ hx
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hc i)] with x hx
  exact Subtype.ext <| PiLp.ext fun i ↦ PiLp.ext fun j ↦ hx i j

private lemma valueVecEval_add_ae (u v : SobolevH1Vec Ω) :
    valueVecEval (u + v) =ᵐ[volume.restrict ↑Ω] fun x ↦ valueVecEval u x + valueVecEval v x := by
  have hc : ∀ i : Fin d, ((sobolevH1VecValueL (u + v) i : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ sobolevH1VecValueL u i x + sobolevH1VecValueL v i x :=
    fun i ↦ by rw [map_add]; exact (Lp.coeFn_add _ _).mono fun _ hx ↦ hx
  filter_upwards [ae_all_iff.mpr hc] with x hx; exact PiLp.ext hx

private lemma valueVecEval_smul_ae (c : ℝ) (u : SobolevH1Vec Ω) :
    valueVecEval (c • u) =ᵐ[volume.restrict ↑Ω] fun x ↦ c • valueVecEval u x := by
  have hc : ∀ i : Fin d, ((sobolevH1VecValueL (c • u) i : Lp ℝ 2 _) : Euc → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ c * sobolevH1VecValueL u i x :=
    fun i ↦ by rw [map_smul]; exact (Lp.coeFn_smul _ _).mono fun _ hx ↦ hx
  filter_upwards [ae_all_iff.mpr hc] with x hx; exact PiLp.ext hx

private lemma traceVecEval_add_ae {Γ : Set Euc} (ξ η : TraceSpace Ω Γ) :
    traceVecEval (ξ + η) =ᵐ[(σ∂ ↑Ω).restrict Γ] fun x ↦ traceVecEval ξ x + traceVecEval η x := by
  filter_upwards [ae_all_iff.mpr fun i ↦ Lp.coeFn_add (ξ i) (η i)] with x hx; exact PiLp.ext hx

private lemma traceVecEval_smul_ae {Γ : Set Euc} (c : ℝ) (ξ : TraceSpace Ω Γ) :
    traceVecEval (c • ξ) =ᵐ[(σ∂ ↑Ω).restrict Γ] fun x ↦ c • traceVecEval ξ x := by
  filter_upwards [ae_all_iff.mpr fun i ↦ Lp.coeFn_smul c (ξ i)] with x hx; exact PiLp.ext hx

private lemma traceVecEval_sub_ae {Γ : Set Euc} (ξ η : TraceSpace Ω Γ) :
    traceVecEval (ξ - η) =ᵐ[(σ∂ ↑Ω).restrict Γ] fun x ↦ traceVecEval ξ x - traceVecEval η x := by
  filter_upwards [ae_all_iff.mpr fun i ↦ Lp.coeFn_sub (ξ i) (η i)] with x hx; exact PiLp.ext hx

private def vOpA {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u : ContactSpace hd hΩ Γ₁) :
    StrongDual ℝ (ContactSpace hd hΩ Γ₁) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x), strainEval (v : SobolevH1Vec Ω) x⟫_ℝ
      map_add' := fun v₁ v₂ ↦
        (integral_congr_ae ((strainEval_add_ae (v₁ : SobolevH1Vec Ω)
          (v₂ : SobolevH1Vec Ω)).mono fun _ hx ↦ by
            rw [Submodule.coe_add, hx, inner_add_right])).trans
          (integral_add (integrable_elasticPairing hℱ (u : SobolevH1Vec Ω) (v₁ : SobolevH1Vec Ω))
            (integrable_elasticPairing hℱ (u : SobolevH1Vec Ω) (v₂ : SobolevH1Vec Ω)))
      map_smul' := fun c v ↦
        (integral_congr_ae ((strainEval_smul_ae c (v : SobolevH1Vec Ω)).mono fun _ hx ↦ by
          rw [Submodule.coe_smul, hx, inner_smul_right])).trans
          (integral_const_mul c _) }
    (eLpNorm (fun x ↦ ℱ x (strainEval (u : SobolevH1Vec Ω) x)) 2 (volume.restrict ↑Ω)).toReal
    fun v ↦ by
      have hcs := integrable_mul_norm_of_memLp'
        (memLp_elasticOp_strainEval hℱ (u : SobolevH1Vec Ω)) (memLp_strainEval (v : SobolevH1Vec Ω))
      have hint := integrable_elasticPairing hℱ (u : SobolevH1Vec Ω) (v : SobolevH1Vec Ω)
      refine (abs_integral_le_integral_abs.trans (integral_mono_ae hint.abs hcs.1
        (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _))).trans (hcs.2.trans ?_)
      rw [eLpNorm_strainEval_eq v]
      exact mul_le_mul_of_nonneg_left (strainNorm_le_norm v) ENNReal.toReal_nonneg

private lemma vOpA_apply {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u v : ContactSpace hd hΩ Γ₁) :
    vOpA hℱ u v =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x), strainEval (v : SobolevH1Vec Ω) x⟫_ℝ :=
  rfl

private lemma vOpA_sub_apply {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u₁ u₂ v : ContactSpace hd hΩ Γ₁) :
    (vOpA hℱ u₁ - vOpA hℱ u₂) v =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval (u₁ : SobolevH1Vec Ω) x) -
        ℱ x (strainEval (u₂ : SobolevH1Vec Ω) x), strainEval (v : SobolevH1Vec Ω) x⟫_ℝ := by
  have hsub : (vOpA hℱ u₁ - vOpA hℱ u₂) v = vOpA hℱ u₁ v - vOpA hℱ u₂ v := rfl
  rw [hsub, vOpA_apply, vOpA_apply, ← integral_sub
    (integrable_elasticPairing hℱ (u₁ : SobolevH1Vec Ω) (v : SobolevH1Vec Ω))
    (integrable_elasticPairing hℱ (u₂ : SobolevH1Vec Ω) (v : SobolevH1Vec Ω))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (inner_sub_left _ _ _).symm)

private lemma eLpNorm_elasticOp_sub_le {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u₁ u₂ : SobolevH1Vec Ω) :
    (eLpNorm (fun x ↦ ℱ x (strainEval u₁ x) - ℱ x (strainEval u₂ x)) 2
      (volume.restrict ↑Ω)).toReal ≤
      Lℱ * (eLpNorm (strainEval (u₁ - u₂)) 2 (volume.restrict ↑Ω)).toReal := by
  have hL := (isAdmissibleElasticityOp_iff.mp hℱ).1
  have hLip := (isAdmissibleElasticityOp_iff.mp hℱ).2.2.1
  have hdiff_mem := (memLp_elasticOp_strainEval hℱ u₁).sub (memLp_elasticOp_strainEval hℱ u₂)
  have hm := (memLp_strainEval (u₁ - u₂)).norm.const_mul Lℱ
  have hpt : ∀ᵐ x ∂(volume.restrict ↑Ω),
      ‖ℱ x (strainEval u₁ x) - ℱ x (strainEval u₂ x)‖ ≤ ‖Lℱ * ‖strainEval (u₁ - u₂) x‖‖ := by
    filter_upwards [hLip, strainEval_sub_ae u₁ u₂] with x hxLip hsub
    rw [hsub, Real.norm_of_nonneg (mul_nonneg hL.le (norm_nonneg _))]; exact hxLip _ _
  have he := ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_ae hdiff_mem.aestronglyMeasurable hpt)
  have hmul : (eLpNorm (fun x ↦ Lℱ * ‖strainEval (u₁ - u₂) x‖) 2 (volume.restrict ↑Ω)).toReal =
      Lℱ * (eLpNorm (strainEval (u₁ - u₂)) 2 (volume.restrict ↑Ω)).toReal := by
    rw [show (fun x ↦ Lℱ * ‖strainEval (u₁ - u₂) x‖) = Lℱ • fun x ↦ ‖strainEval (u₁ - u₂) x‖
        from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hL,
      ENNReal.toReal_ofReal hL.le, eLpNorm_norm]
    exact (memLp_strainEval (u₁ - u₂)).aestronglyMeasurable
  exact he.trans_eq hmul

private lemma isLipschitzDualOp_vOpA {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) :
    IsLipschitzDualOp Lℱ (vOpA (hd := hd) (hΩ := hΩ) (Γ₁ := Γ₁) hℱ) := by
  have hL := (isAdmissibleElasticityOp_iff.mp hℱ).1
  refine isLipschitzDualOp_iff.2 ⟨hL, fun u₁ u₂ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL.le (norm_nonneg _)) fun v ↦ ?_
  have hdiff_mem := (memLp_elasticOp_strainEval hℱ (u₁ : SobolevH1Vec Ω)).sub
    (memLp_elasticOp_strainEval hℱ (u₂ : SobolevH1Vec Ω))
  have hcs := integrable_mul_norm_of_memLp' hdiff_mem (memLp_strainEval (v : SobolevH1Vec Ω))
  have hdiff_int := ((integrable_elasticPairing hℱ (u₁ : SobolevH1Vec Ω) (v : SobolevH1Vec Ω)).sub
    (integrable_elasticPairing hℱ (u₂ : SobolevH1Vec Ω) (v : SobolevH1Vec Ω))).congr
    (Eventually.of_forall fun _ ↦ (inner_sub_left _ _ _).symm)
  have hnorm_le : (eLpNorm (fun x ↦ ℱ x (strainEval (u₁ : SobolevH1Vec Ω) x) -
      ℱ x (strainEval (u₂ : SobolevH1Vec Ω) x)) 2 (volume.restrict ↑Ω)).toReal ≤
      Lℱ * ‖u₁ - u₂‖ := by
    have h1 := eLpNorm_elasticOp_sub_le hℱ (u₁ : SobolevH1Vec Ω) (u₂ : SobolevH1Vec Ω)
    have hs := (Submodule.coe_sub (mixedDirichletSubmodule hd hΩ Γ₁) u₁ u₂).symm
    have h2 : (eLpNorm (strainEval ((u₁ : SobolevH1Vec Ω) - (u₂ : SobolevH1Vec Ω))) 2
        (volume.restrict ↑Ω)).toReal = strainNorm (u₁ - u₂) :=
      (congrArg (fun z : SobolevH1Vec Ω ↦
        (eLpNorm (strainEval z) 2 (volume.restrict ↑Ω)).toReal) hs).trans
          (eLpNorm_strainEval_eq (u₁ - u₂))
    exact h1.trans ((congrArg (Lℱ * ·) h2).le.trans
      (mul_le_mul_of_nonneg_left (strainNorm_le_norm _) hL.le))
  have hEv : (eLpNorm (strainEval (v : SobolevH1Vec Ω)) 2 (volume.restrict ↑Ω)).toReal ≤ ‖v‖ :=
    (eLpNorm_strainEval_eq v).trans_le (strainNorm_le_norm v)
  rw [Real.norm_eq_abs, vOpA_sub_apply]
  exact (abs_integral_le_integral_abs.trans (integral_mono_ae hdiff_int.abs hcs.1
    (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _))).trans
    (hcs.2.trans (mul_le_mul hnorm_le hEv ENNReal.toReal_nonneg (mul_nonneg hL.le (norm_nonneg _))))

private lemma isStronglyMonotoneDualOp_vOpA (hconn : IsConnected (Ω : Set Euc))
    (hΓ₁_meas : MeasurableSet Γ₁) (hΓ₁_sub : Γ₁ ⊆ frontier ↑Ω) (hΓ₁_pos : 0 < σ∂ ↑Ω Γ₁)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) :
    ∃ mA : ℝ, 0 < mA ∧ Variational.IsStronglyMonotoneDualOp mA
      (vOpA (hd := hd) (hΩ := hΩ) (Γ₁ := Γ₁) hℱ) := by
  have hmℱ := (isAdmissibleElasticityOp_iff.mp hℱ).2.1
  have hMon := (isAdmissibleElasticityOp_iff.mp hℱ).2.2.2.1
  obtain ⟨CK, hCK, hKorn⟩ := korn_norm_equivalence hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  refine ⟨mℱ * CK, mul_pos hmℱ hCK, Variational.isStronglyMonotoneDualOp_iff.2 fun u₁ u₂ ↦ ?_⟩
  have hdiff_int := ((integrable_elasticPairing hℱ (u₁ : SobolevH1Vec Ω)
    ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω)).sub
    (integrable_elasticPairing hℱ (u₂ : SobolevH1Vec Ω)
      ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω))).congr
    (Eventually.of_forall fun _ ↦ (inner_sub_left _ _ _).symm)
  have hsq_int : Integrable (fun x ↦
      mℱ * ‖strainEval ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x‖ ^ 2)
      (volume.restrict ↑Ω) := ((memLp_strainEval _).norm.integrable_sq).const_mul mℱ
  have hle_int := integral_mono_ae hsq_int hdiff_int (by
    filter_upwards [hMon, strainEval_sub_ae (u₁ : SobolevH1Vec Ω) (u₂ : SobolevH1Vec Ω)]
      with x hxMon hsub
    rw [Submodule.coe_sub (mixedDirichletSubmodule hd hΩ Γ₁) u₁ u₂, hsub]; exact hxMon _ _)
  have hmul := MeasureTheory.integral_const_mul mℱ (fun x ↦
    ‖strainEval ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x‖ ^ 2)
    (μ := volume.restrict ↑Ω)
  have hsq_inner : (∫ x in ↑Ω,
      ‖strainEval ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x‖ ^ 2) =
      strainNorm (u₁ - u₂) ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq, integral_inner_strainEval_eq,
      strainNorm_sq_eq_strainInner, strainInner_eq]
  have hkorn_le : mℱ * CK * ‖u₁ - u₂‖ ^ 2 ≤ mℱ * strainNorm (u₁ - u₂) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hKorn _).1 hmℱ.le
  refine hkorn_le.trans (((hmul.trans (congrArg (mℱ * ·) hsq_inner)).symm.le).trans
    (hle_int.trans_eq (vOpA_sub_apply hℱ u₁ u₂ (u₁ - u₂)).symm))

private def discreteOpA {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁))
    (u : Vh) : StrongDual ℝ Vh :=
  (vOpA hℱ (u : ContactSpace hd hΩ Γ₁)).comp Vh.subtypeL

private lemma isLipschitzDualOp_discreteOpA {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) :
    IsLipschitzDualOp Lℱ (discreteOpA hℱ Vh) := by
  have hLip := isLipschitzDualOp_iff.mp
    (isLipschitzDualOp_vOpA (hd := hd) (hΩ := hΩ) (Γ₁ := Γ₁) hℱ)
  refine isLipschitzDualOp_iff.2 ⟨hLip.1, fun u₁ u₂ ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hLip.1.le (norm_nonneg _)) fun v ↦ ?_⟩
  have h12 : ‖(u₁ : ContactSpace hd hΩ Γ₁) - (u₂ : ContactSpace hd hΩ Γ₁)‖ = ‖u₁ - u₂‖ :=
    congrArg norm (Submodule.coe_sub Vh u₁ u₂).symm
  have hle := ((vOpA hℱ (u₁ : ContactSpace hd hΩ Γ₁) -
    vOpA hℱ (u₂ : ContactSpace hd hΩ Γ₁)).le_opNorm (v : ContactSpace hd hΩ Γ₁)).trans
    (mul_le_mul_of_nonneg_right (hLip.2 _ _) (norm_nonneg _))
  exact hle.trans_eq (congrArg₂ (fun a b ↦ Lℱ * a * b) h12 rfl)

private lemma isAdmissibleOperator_discreteOpA (hconn : IsConnected (Ω : Set Euc))
    (hΓ₁_meas : MeasurableSet Γ₁) (hΓ₁_sub : Γ₁ ⊆ frontier ↑Ω) (hΓ₁_pos : 0 < σ∂ ↑Ω Γ₁)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) :
    ∃ mA : ℝ, IsAdmissibleOperator mA (discreteOpA hℱ Vh) := by
  have hsmV := isStronglyMonotoneDualOp_vOpA (hd := hd) (hΩ := hΩ) (Γ₁ := Γ₁)
    hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos hℱ
  have hsm : Variational.IsStronglyMonotoneDualOp hsmV.choose (discreteOpA hℱ Vh) := by
    refine Variational.isStronglyMonotoneDualOp_iff.2 fun u₁ u₂ ↦ ?_
    have hsub := congrArg (vOpA hℱ (u₁ : ContactSpace hd hΩ Γ₁) -
      vOpA hℱ (u₂ : ContactSpace hd hΩ Γ₁)) (Submodule.coe_sub Vh u₁ u₂)
    have hbd := (Variational.isStronglyMonotoneDualOp_iff.mp hsmV.choose_spec.2)
      (u₁ : ContactSpace hd hΩ Γ₁) (u₂ : ContactSpace hd hΩ Γ₁)
    have h12 : ‖(u₁ : ContactSpace hd hΩ Γ₁) - (u₂ : ContactSpace hd hΩ Γ₁)‖ = ‖u₁ - u₂‖ :=
      congrArg norm (Submodule.coe_sub Vh u₁ u₂).symm
    exact (le_of_eq_of_le (congrArg (fun r ↦ hsmV.choose * r ^ 2) h12.symm) hbd).trans_eq
      hsub.symm
  exact ⟨hsmV.choose, isAdmissibleOperator_iff.2 ⟨stronglyMonotone_and_lipschitz_isPseudomonotone
    hsmV.choose_spec.1 hsm (isLipschitzDualOp_discreteOpA hℱ Vh), hsmV.choose_spec.1, hsm⟩⟩

private def tracePhi (Γ₃ : Set Euc) (F_b : Euc → ℝ) (ξ : TraceSpace Ω Γ₃) : ℝ :=
  ∫ x in Γ₃, F_b x * ‖traceVecEval ξ x‖ ∂σ∂ ↑Ω

private lemma integrable_tracePhi {Γ₃ : Set Euc} {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (ξ : TraceSpace Ω Γ₃) :
    Integrable (fun x ↦ F_b x * ‖traceVecEval ξ x‖) ((σ∂ ↑Ω).restrict Γ₃) :=
  (integrable_mul_norm_of_memLp' hFb (memLp_traceVecEval ξ)).1.mono'
    (hFb.aestronglyMeasurable.mul (memLp_traceVecEval ξ).aestronglyMeasurable.norm)
    (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_norm])

private lemma abs_tracePhi_sub_le {Γ₃ : Set Euc} {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (ξ η : TraceSpace Ω Γ₃) :
    |tracePhi Γ₃ F_b ξ - tracePhi Γ₃ F_b η| ≤
      (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * ‖ξ - η‖ := by
  have h1 := integrable_tracePhi hFb ξ; have h2 := integrable_tracePhi hFb η
  have hcs := integrable_mul_norm_of_memLp' hFb (memLp_traceVecEval (ξ - η))
  have hle : |tracePhi Γ₃ F_b ξ - tracePhi Γ₃ F_b η| ≤
      ∫ x in Γ₃, ‖F_b x‖ * ‖traceVecEval (ξ - η) x‖ ∂σ∂ ↑Ω := by
    rw [tracePhi, tracePhi, ← integral_sub h1 h2]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (h1.sub h2).abs hcs.1 ?_)
    filter_upwards [traceVecEval_sub_ae ξ η] with x hx
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, ← Real.norm_eq_abs (F_b x), hx]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)
  exact hle.trans (hcs.2.trans_eq (by rw [eLpNorm_traceVecEval_eq]))

private lemma convexOn_tracePhi {Γ₃ : Set Euc} {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (hFb_nonneg : IsNonnegFrictionBound Ω Γ₃ F_b) :
    ConvexOn ℝ Set.univ (tracePhi (Ω := Ω) Γ₃ F_b) := by
  refine ⟨convex_univ, fun ξ _ η _ a b ha hb _ ↦ ?_⟩
  have h1 := integrable_tracePhi hFb ξ; have h2 := integrable_tracePhi hFb η
  have hle : tracePhi Γ₃ F_b (a • ξ + b • η) ≤ ∫ x in Γ₃,
      (a * (F_b x * ‖traceVecEval ξ x‖) + b * (F_b x * ‖traceVecEval η x‖)) ∂σ∂ ↑Ω := by
    refine integral_mono_ae (integrable_tracePhi hFb _) ((h1.const_mul a).add (h2.const_mul b)) ?_
    filter_upwards [isNonnegFrictionBound_iff.mp hFb_nonneg, traceVecEval_add_ae (a • ξ) (b • η),
      traceVecEval_smul_ae a ξ, traceVecEval_smul_ae b η] with x hxFb hadd hsa hsb
    rw [hadd, hsa, hsb]
    calc F_b x * ‖a • traceVecEval ξ x + b • traceVecEval η x‖
        ≤ F_b x * (‖a • traceVecEval ξ x‖ + ‖b • traceVecEval η x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hxFb
      _ = a * (F_b x * ‖traceVecEval ξ x‖) + b * (F_b x * ‖traceVecEval η x‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
  exact hle.trans_eq (by
    rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul,
      smul_eq_mul, smul_eq_mul]; rfl)

private def discretePhi (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) (F_b : Euc → ℝ)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) (v : Vh) : ℝ :=
  tracePhi Γ₃ F_b (tangentialCompL Γ₃ ν hν hν_meas
    (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁)))

private lemma isBoundedBallLipschitz_discretePhi (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃))
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) :
    ∃ Lφ : ℝ, 0 ≤ Lφ ∧ ∀ u v : Vh,
      |discretePhi Γ₃ ν hν hν_meas F_b Vh u - discretePhi Γ₃ ν hν hν_meas F_b Vh v| ≤
        Lφ * ‖u - v‖ := by
  let γ := contactTraceL hd hΩ Γ₁ Γ₃; let τ := tangentialCompL Γ₃ ν hν hν_meas
  refine ⟨(eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * ‖γ‖,
    mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _), fun u v ↦ ?_⟩
  have h1 := abs_tracePhi_sub_le hFb (τ (γ (u : ContactSpace hd hΩ Γ₁)))
    (τ (γ (v : ContactSpace hd hΩ Γ₁)))
  have hτ : ‖τ (γ (u : ContactSpace hd hΩ Γ₁)) - τ (γ (v : ContactSpace hd hΩ Γ₁))‖ ≤
      ‖γ (u : ContactSpace hd hΩ Γ₁) - γ (v : ContactSpace hd hΩ Γ₁)‖ :=
    (congrArg norm (map_sub τ _ _).symm).le.trans (norm_tangentialCompL_apply_le _ _ _ _)
  have hγ : ‖γ (u : ContactSpace hd hΩ Γ₁) - γ (v : ContactSpace hd hΩ Γ₁)‖ ≤
      ‖γ‖ * ‖(u : ContactSpace hd hΩ Γ₁) - (v : ContactSpace hd hΩ Γ₁)‖ :=
    (congrArg norm (map_sub γ _ _).symm).le.trans (γ.le_opNorm _)
  have huv : ‖(u : ContactSpace hd hΩ Γ₁) - (v : ContactSpace hd hΩ Γ₁)‖ = ‖u - v‖ :=
    congrArg norm (Submodule.coe_sub Vh u v).symm
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (hτ.trans (hγ.trans_eq (congrArg (‖γ‖ * ·) huv))) ENNReal.toReal_nonneg).trans_eq
    (mul_assoc _ _ _).symm)

private lemma isConvexLsc_discretePhi (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃))
    (hFb_nonneg : IsNonnegFrictionBound Ω Γ₃ F_b)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) :
    IsConvexLsc (discretePhi Γ₃ ν hν hν_meas F_b Vh) := by
  let γ := contactTraceL hd hΩ Γ₁ Γ₃; let τ := tangentialCompL Γ₃ ν hν hν_meas
  let T : Vh →ₗ[ℝ] TraceSpace Ω Γ₃ := (τ.toLinearMap.comp γ.toLinearMap).comp Vh.subtype
  have hcont_tr : Continuous (tracePhi (Ω := Ω) Γ₃ F_b) :=
    (LipschitzWith.of_dist_le_mul
      (K := ⟨(eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal, ENNReal.toReal_nonneg⟩)
      fun ξ η ↦ by rw [Real.dist_eq, dist_eq_norm]; exact abs_tracePhi_sub_le hFb ξ η).continuous
  have hfn : discretePhi Γ₃ ν hν hν_meas F_b Vh = tracePhi Γ₃ F_b ∘ T := rfl
  rw [hfn]
  exact isConvexLsc_iff.2 ⟨(convexOn_tracePhi hFb hFb_nonneg).comp_linearMap T,
    (hcont_tr.comp (τ.continuous.comp
      (γ.continuous.comp continuous_subtype_val))).lowerSemicontinuous⟩

private def bodyDual (f₀ : Euc → Euc) (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) :
    StrongDual ℝ (SobolevH1Vec Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x in ↑Ω, ⟪f₀ x, valueVecEval v x⟫_ℝ
      map_add' := fun v₁ v₂ ↦
        (integral_congr_ae ((valueVecEval_add_ae v₁ v₂).mono fun _ h ↦ by
          rw [h, inner_add_right])).trans
          (integral_add (integrable_bodyForce_pairing hf₀ v₁) (integrable_bodyForce_pairing hf₀ v₂))
      map_smul' := fun c v ↦
        (integral_congr_ae ((valueVecEval_smul_ae c v).mono fun _ h ↦ by
          rw [h, inner_smul_right])).trans (integral_const_mul c _) }
    (eLpNorm f₀ 2 (volume.restrict ↑Ω)).toReal fun v ↦ by
      have hcs := integrable_mul_norm_of_memLp' hf₀ (memLp_valueVecEval v); rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae
        (integrable_bodyForce_pairing hf₀ v).abs hcs.1
        (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)).trans
        (hcs.2.trans (mul_le_mul_of_nonneg_left (eLpNorm_valueVecEval_le v) ENNReal.toReal_nonneg)))

private lemma integrable_traction_trace {Γ₂ : Set Euc} {f₂ : Euc → Euc}
    (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)) (ξ : TraceSpace Ω Γ₂) :
    Integrable (fun x ↦ ⟪f₂ x, traceVecEval ξ x⟫_ℝ) ((σ∂ ↑Ω).restrict Γ₂) :=
  (integrable_mul_norm_of_memLp' hf₂ (memLp_traceVecEval ξ)).1.mono'
    (hf₂.aestronglyMeasurable.inner (memLp_traceVecEval ξ).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm ▸ abs_real_inner_le_norm _ _)

private def tractionDual (Γ₂ : Set Euc) (f₂ : Euc → Euc)
    (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)) : StrongDual ℝ (TraceSpace Ω Γ₂) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∫ x in Γ₂, ⟪f₂ x, traceVecEval ξ x⟫_ℝ ∂σ∂ ↑Ω
      map_add' := fun ξ₁ ξ₂ ↦
        (integral_congr_ae ((traceVecEval_add_ae ξ₁ ξ₂).mono fun _ h ↦ by
          rw [h, inner_add_right])).trans
          (integral_add (integrable_traction_trace hf₂ ξ₁) (integrable_traction_trace hf₂ ξ₂))
      map_smul' := fun c ξ ↦
        (integral_congr_ae ((traceVecEval_smul_ae c ξ).mono fun _ h ↦ by
          rw [h, inner_smul_right])).trans (integral_const_mul c _) }
    (eLpNorm f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)).toReal fun ξ ↦ by
      have hcs := integrable_mul_norm_of_memLp' hf₂ (memLp_traceVecEval ξ); rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae
        (integrable_traction_trace hf₂ ξ).abs hcs.1
        (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)).trans
        (hcs.2.trans_eq (by rw [eLpNorm_traceVecEval_eq])))

private def discreteRhs (Γ₂ : Set Euc) (f₀ f₂ : Euc → Euc)
    (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂))
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) : StrongDual ℝ Vh :=
  (bodyDual f₀ hf₀).comp ((mixedDirichletSubmodule hd hΩ Γ₁).subtypeL.comp Vh.subtypeL) +
    (tractionDual Γ₂ f₂ hf₂).comp ((contactTraceL hd hΩ Γ₁ Γ₂).comp Vh.subtypeL)

private lemma isAdmissibleConstraint_discreteContactK (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) :
    IsAdmissibleConstraint (discreteContactK Γ₃ ν hν hν_meas Vh) :=
  isAdmissibleConstraint_iff.2 ⟨⟨0, mem_discreteContactK_iff.2
    (zero_mem_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas)⟩,
    (isClosed_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas).preimage continuous_subtype_val,
    (convex_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas).linear_preimage Vh.subtype⟩

private lemma discreteOpA_sub_rhs {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁))
    (u v : Vh) :
    discreteOpA hℱ Vh u (v - u) =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
        strainEval ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x -
          strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ := by
  have h0 : discreteOpA hℱ Vh u (v - u) =
      vOpA hℱ (u : ContactSpace hd hΩ Γ₁) ((v - u : Vh) : ContactSpace hd hΩ Γ₁) :=
    ContinuousLinearMap.comp_apply _ _ _
  have hvu : (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) =
      ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) -
        ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) :=
    (congrArg (fun z : ContactSpace hd hΩ Γ₁ ↦ (z : SobolevH1Vec Ω))
      (Submodule.coe_sub Vh v u)).trans (Submodule.coe_sub (mixedDirichletSubmodule hd hΩ Γ₁) _ _)
  have h1 := vOpA_apply hℱ (u : ContactSpace hd hΩ Γ₁) ((v - u : Vh) : ContactSpace hd hΩ Γ₁)
  have hcongr : (fun x ↦ ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
      strainEval (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦
      ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x),
        strainEval ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x -
          strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ :=
    (strainEval_sub_ae ((v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω)
      ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω)).mono fun x hx ↦
      congrArg (fun w : SymmTensor d ↦
        ⟪ℱ x (strainEval ((u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x), w⟫_ℝ)
        ((congrArg (fun z : SobolevH1Vec Ω ↦ strainEval z x) hvu).trans hx)
  exact (h0.trans h1).trans (integral_congr_ae hcongr)

private lemma discretePhi_sub_rhs (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁))
    (u v : Vh) :
    discretePhi Γ₃ ν hν hν_meas F_b Vh v - discretePhi Γ₃ ν hν hν_meas F_b Vh u =
      ∫ x in Γ₃, F_b x *
        (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas
          (contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁))) x‖ -
         ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas
          (contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁))) x‖) ∂σ∂ ↑Ω :=
  (integral_sub (integrable_friction_tangential hd hν hν_meas hFb (v : ContactSpace hd hΩ Γ₁))
    (integrable_friction_tangential hd hν hν_meas hFb
      (u : ContactSpace hd hΩ Γ₁))).symm.trans
    (integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm))

private lemma j_int_contactTraceL_sub (Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {c₀ν c₁ν dν : ℝ}
    {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (u v : ContactSpace hd hΩ Γ₁) :
    TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν)
        (contactTraceL hd hΩ Γ₁ Γ₃ u)
        (contactTraceL hd hΩ Γ₁ Γ₃ v - contactTraceL hd hΩ Γ₁ Γ₃ u) =
      ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) x -
          normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x) ∂σ∂ ↑Ω := by
  let N := normalCompL Γ₃ ν hν hν_meas; let γ := contactTraceL hd hΩ Γ₁ Γ₃
  have hγ : γ v - γ u = γ (v - u) := (map_sub γ v u).symm
  have hN : N (γ (v - u)) = N (γ v) - N (γ u) := (congrArg N hγ.symm).trans (map_sub N (γ v) (γ u))
  refine (congrArg (TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν) (γ u)) hγ).trans
    ((clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν (γ u) (γ (v - u))).trans
      (integral_congr_ae ?_))
  filter_upwards [Lp.coeFn_sub (N (γ v)) (N (γ u))] with x hsub
  exact congrArg (TauCeti.clarkeDirDeriv (jν x) (N (γ u) x))
    ((congrArg (fun f : Lp ℝ 2 _ ↦ f x) hN).trans hsub)

private lemma isSolPch_iff_isSolP {Γ₂ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω))
    (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)) (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁))
    (u : Vh) :
    IsSolPch Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ Vh u ↔
      IsSolP (discreteContactK Γ₃ ν hν hν_meas Vh) (discreteOpA hℱ Vh)
        (discretePhi Γ₃ ν hν hν_meas F_b Vh) (discreteRhs Γ₂ f₀ f₂ hf₀ hf₂ Vh) u := by
  simp only [isSolPch_iff, isSolP_iff]
  refine and_congr Iff.rfl (forall₂_congr fun v _ ↦ ?_)
  have hA := discreteOpA_sub_rhs hℱ Vh u v
  have hφ := discretePhi_sub_rhs Γ₃ ν hν hν_meas hFb Vh u v
  have hR : discreteRhs Γ₂ f₀ f₂ hf₀ hf₂ Vh (v - u) =
      (∫ x in ↑Ω, ⟪f₀ x, valueVecEval (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω)
        x⟫_ℝ) + ∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂
          ((v - u : Vh) : ContactSpace hd hΩ Γ₁)) x⟫_ℝ ∂σ∂ ↑Ω := rfl
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma isSolPchn_iff_isSolQ {Γ₂ Γ₃ : Set Euc} {ν : Euc → Euc}
    {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω))
    (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)) {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ}
    (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν) {lam : ℝ}
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) (u : Vh) :
    IsSolPchn Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν lam Vh u ↔
      IsSolQ (discreteOpA hℱ Vh) (discretePhi Γ₃ ν hν hν_meas F_b Vh)
        (j_int Ω Γ₃ ν hν hν_meas jν) ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) lam
        (discreteRhs Γ₂ f₀ f₂ hf₀ hf₂ Vh) u := by
  simp only [isSolPchn_iff, isSolQ_iff]
  refine forall_congr' fun v ↦ ?_
  have hA := discreteOpA_sub_rhs hℱ Vh u v
  have hφ := discretePhi_sub_rhs Γ₃ ν hν hν_meas hFb Vh u v
  have hR : discreteRhs Γ₂ f₀ f₂ hf₀ hf₂ Vh (v - u) =
      (∫ x in ↑Ω, ⟪f₀ x, valueVecEval (((v - u : Vh) : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω)
        x⟫_ℝ) + ∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂
          ((v - u : Vh) : ContactSpace hd hΩ Γ₁)) x⟫_ℝ ∂σ∂ ↑Ω := rfl
  have hJu : ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) u =
      contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁) := ContinuousLinearMap.comp_apply _ _ _
  have hJv : ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) v =
      contactTraceL hd hΩ Γ₁ Γ₃ (v : ContactSpace hd hΩ Γ₁) := ContinuousLinearMap.comp_apply _ _ _
  have hJ := (congrArg₂ (TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν))
      hJu (congrArg₂ (· - ·) hJv hJu)).trans (j_int_contactTraceL_sub Γ₃ ν hν hν_meas hjν
        (u : ContactSpace hd hΩ Γ₁) (v : ContactSpace hd hΩ Γ₁))
  have hJ' := congrArg (lam⁻¹ * ·) hJ
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Unique solvability of discrete Problem `\mathcal{P}^{ch}` on finite-dimensional `Vh ≤ V`. -/
theorem existsUnique_isSolPch
    (hconn : IsConnected (Ω : Set Euc)) {Γ₂ Γ₃ : Set Euc}
    (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃) {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hloads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nonneg : IsNonnegFrictionBound Ω Γ₃ F_b)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) [FiniteDimensional ℝ Vh] :
    ∃! u : Vh, IsSolPch Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ Vh u := by
  have hP' := isContactBoundaryPartition_iff.mp hpart
  have hL' := isAdmissibleContactLoads_iff.mp hloads
  have hA_ex := isAdmissibleOperator_discreteOpA hconn hP'.1 hpart.subset_frontier_one
    hP'.2.2.2.2.2.2.2.1 hℱ Vh
  have hres := theorem_1_existsUnique_solP
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (isAdmissibleConstraint_discreteContactK Γ₃ ν hν hν_meas Vh) hA_ex.choose_spec
    (isConvexLsc_discretePhi Γ₃ ν hν hν_meas hL'.1 hFb_nonneg Vh)
    (discreteRhs Γ₂ f₀ f₂ hL'.2.1 hL'.2.2 Vh)
  have hiff := fun w ↦ isSolPch_iff_isSolP (ν := ν) (hν := hν) (hν_meas := hν_meas)
    hℱ hL'.1 hL'.2.1 hL'.2.2 Vh w
  exact ⟨hres.choose, (hiff _).mpr hres.choose_spec.1,
    fun v hv ↦ hres.choose_spec.2 v ((hiff v).mp hv)⟩

/-- Solvability of discrete penalty Problem `\mathcal{P}^{ch}_n` on finite-dimensional `Vh ≤ V`. -/
theorem exists_isSolPchn
    (hconn : IsConnected (Ω : Set Euc)) {Γ₂ Γ₃ : Set Euc}
    (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃) {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hloads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nonneg : IsNonnegFrictionBound Ω Γ₃ F_b) {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ}
    (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν) {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)) [FiniteDimensional ℝ Vh] (n : ℕ) :
    ∃ u : Vh, IsSolPchn Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) Vh u := by
  have hP' := isContactBoundaryPartition_iff.mp hpart
  have hL' := isAdmissibleContactLoads_iff.mp hloads
  have hA_ex := isAdmissibleOperator_discreteOpA hconn hP'.1 hpart.subset_frontier_one
    hP'.2.2.2.2.2.2.2.1 hℱ Vh
  have hres := exists_solQn TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    hA_ex.choose_spec (isConvexLsc_discretePhi Γ₃ ν hν hν_meas hL'.1 hFb_nonneg Vh)
    (isAdmissiblePenaltyPotential_j_int hΩ hν hν_meas hjν)
    (γ := (contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL)
    ((isCompactOperator_contactTraceL hd hΩ Γ₁ Γ₃).comp_clm Vh.subtypeL) hlam
    (discreteRhs Γ₂ f₀ f₂ hL'.2.1 hL'.2.2 Vh) n
  exact ⟨hres.choose,
    (isSolPchn_iff_isSolQ (ν := ν) (hν := hν) (hν_meas := hν_meas)
      hℱ hL'.1 hL'.2.1 hL'.2.2 hjν Vh _).mpr (isSolQn_iff.mp hres.choose_spec)⟩

private lemma trace_clarkeDirDeriv_nonpos (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hneg : IsNormalPotentialNegCone Ω Γ₃ jν) {ξ η : TraceSpace Ω Γ₃}
    (hη : normalCompL Γ₃ ν hν hν_meas η ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] 0) :
    TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν) ξ (η - ξ) ≤ 0 := by
  let σ₃ := (σ∂ ↑Ω).restrict Γ₃; let N := normalCompL Γ₃ ν hν hν_meas
  rw [clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν]
  refine integral_nonpos_of_ae ?_
  filter_upwards [isNormalPotentialNegCone_iff.mp hneg, hη,
    Lp.coeFn_sub (N η) (N ξ)] with x hxneg hηx hsub
  have hN : N (η - ξ) x = N η x - N ξ x :=
    (congrArg (fun f : Lp ℝ 2 _ ↦ f x) (map_sub N η ξ)).trans hsub
  exact hN ▸ hxneg (N ξ x) (N η x) hηx

private lemma trace_normal_nonpos_of_forall_const (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hneg : IsNormalPotentialNegCone Ω Γ₃ jν) (hpos : IsNormalPotentialPosNeg Ω Γ₃ jν)
    {ξ : TraceSpace Ω Γ₃}
    (hconst : ∀ q : {q : ℚ // q ≤ 0}, ∃ η : TraceSpace Ω Γ₃,
      (normalCompL Γ₃ ν hν hν_meas η : Euc → ℝ) =ᵐ[(σ∂ ↑Ω).restrict Γ₃] (fun _ ↦ (q.1 : ℝ)) ∧
        0 ≤ TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν) ξ (η - ξ)) :
    normalCompL Γ₃ ν hν hν_meas ξ ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] 0 := by
  let σ₃ := (σ∂ ↑Ω).restrict Γ₃; let N := normalCompL Γ₃ ν hν hν_meas
  have hfin : IsFiniteMeasure σ₃ := have := isFiniteMeasure_surface hΩ; inferInstance
  have hLoc := (isAdmissibleNormalPotential_iff.mp hjν).2.2.2.2.2.1
  have hq : ∀ q : {q : ℚ // q ≤ 0}, ∀ᵐ x ∂σ₃,
      TauCeti.clarkeDirDeriv (jν x) (N ξ x) ((q.1 : ℝ) - N ξ x) = 0 := fun q ↦ by
    obtain ⟨η, hη_eq, hge0⟩ := hconst q
    rw [clarkeDirDeriv_j_int_eq_integral hΩ hν hν_meas hjν] at hge0
    have hint_eq : (fun x ↦ TauCeti.clarkeDirDeriv (jν x) (N ξ x) (N (η - ξ) x)) =ᵐ[σ₃]
        fun x ↦ TauCeti.clarkeDirDeriv (jν x) (N ξ x) ((q.1 : ℝ) - N ξ x) := by
      filter_upwards [hη_eq, Lp.coeFn_sub (N η) (N ξ)] with x hx hsub
      have hN : N (η - ξ) x = (q.1 : ℝ) - N ξ x :=
        (congrArg (fun f : Lp ℝ 2 _ ↦ f x) (map_sub N η ξ)).trans
          (hsub.trans ((Pi.sub_apply _ _ x).trans (congrArg (· - N ξ x) hx)))
      rw [hN]
    rw [integral_congr_ae hint_eq] at hge0
    have hle0_ae : ∀ᵐ x ∂σ₃, TauCeti.clarkeDirDeriv (jν x) (N ξ x) ((q.1 : ℝ) - N ξ x) ≤ 0 :=
      (isNormalPotentialNegCone_iff.mp hneg).mono fun x hx ↦ hx _ _ (Rat.cast_nonpos.mpr q.2)
    have hint_int := (integrable_clarkeDirDeriv_normalPotential hΩ hjν (Lp.memLp (N ξ))
      (Lp.memLp (N (η - ξ)))).congr hint_eq
    have hint0 : ∫ x, -TauCeti.clarkeDirDeriv (jν x) (N ξ x) ((q.1 : ℝ) - N ξ x) ∂σ₃ = 0 := by
      rw [integral_neg, le_antisymm (integral_nonpos_of_ae hle0_ae) hge0, neg_zero]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (hle0_ae.mono fun _ h ↦ neg_nonneg.mpr h) hint_int.neg).mp hint0
    filter_upwards [hae0] with x hx; exact neg_eq_zero.mp hx
  filter_upwards [ae_all_iff.2 hq, hLoc, isNormalPotentialPosNeg_iff.mp hpos]
    with x hxq hxLoc hxpos
  refine hxpos (N ξ x) fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs with rfl | hslt
  · have h0 : TauCeti.clarkeDirDeriv (jν x) (N ξ x) (((0 : ℚ) : ℝ) - N ξ x) = 0 :=
      hxq ⟨0, le_rfl⟩
    rw [Rat.cast_zero] at h0; exact h0.symm.le
  · choose qs hqs_lo hqs_hi using fun n : ℕ ↦ exists_rat_btwn
      (sub_lt_self s (inv_pos.mpr (add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one)))
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hqs_lim : Tendsto (fun n ↦ (qs n : ℝ)) atTop (𝓝 s) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub ht)
        tendsto_const_nhds (fun n ↦ (hqs_lo n).le) (fun n ↦ (hqs_hi n).le)
    have hcont : Continuous (fun d' ↦ TauCeti.clarkeDirDeriv (jν x) (N ξ x) d') :=
      TauCeti.continuous_clarkeDirDeriv isOpen_univ hxLoc.locallyLipschitzOn (mem_univ _)
    exact isClosed_Ici.mem_of_tendsto ((hcont.tendsto (s - N ξ x)).comp (hqs_lim.sub_const (N ξ x)))
      (Eventually.of_forall fun n ↦
        (hxq ⟨qs n, Rat.cast_nonpos.mp ((hqs_hi n).trans hslt).le⟩).symm.le)

/-- Derive discrete penalty compatibility `(j1)`–`(j2)` from `(j1n)`, `(j2n)`, and
`HasDiscreteConstantNormalTrace`. -/
theorem isPenaltyCompatK_discreteContactK {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hneg : IsNormalPotentialNegCone Ω Γ₃ jν) (hpos : IsNormalPotentialPosNeg Ω Γ₃ jν)
    {Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)}
    (hconst : HasDiscreteConstantNormalTrace Γ₃ ν hν hν_meas Vh) :
    IsPenaltyCompatK (discreteContactK Γ₃ ν hν hν_meas Vh)
      ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) (j_int Ω Γ₃ ν hν hν_meas jν) := by
  refine isPenaltyCompatK_iff.2 ⟨fun u v hv ↦ ?_, fun u hu ↦ ?_⟩
  · exact trace_clarkeDirDeriv_nonpos hΩ hν hν_meas hjν hneg
      (mem_contactK_iff.mp (mem_discreteContactK_iff.mp hv))
  · refine mem_discreteContactK_iff.2 (mem_contactK_iff.2 ?_)
    refine trace_normal_nonpos_of_forall_const hΩ hν hν_meas hjν hneg hpos fun q ↦ ?_
    have hv_ex := (hasDiscreteConstantNormalTrace_iff.mp hconst) (q.1 : ℝ)
    have hv_mem : hv_ex.choose ∈ discreteContactK Γ₃ ν hν hν_meas Vh := by
      rw [mem_discreteContactK_iff, mem_contactK_iff]
      filter_upwards [hv_ex.choose_spec] with x hx
      exact hx.le.trans (Rat.cast_nonpos.mpr q.2)
    have h0 := hu hv_ex.choose hv_mem
    have h1 : ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) u =
        contactTraceL hd hΩ Γ₁ Γ₃ (u : ContactSpace hd hΩ Γ₁) :=
      ContinuousLinearMap.comp_apply _ _ _
    have h2 : ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) hv_ex.choose =
        contactTraceL hd hΩ Γ₁ Γ₃ (hv_ex.choose : ContactSpace hd hΩ Γ₁) :=
      ContinuousLinearMap.comp_apply _ _ _
    exact ⟨contactTraceL hd hΩ Γ₁ Γ₃ (hv_ex.choose : ContactSpace hd hΩ Γ₁),
      hv_ex.choose_spec, le_of_le_of_eq h0
        (congrArg₂ (TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν))
          h1 (congrArg₂ (· - ·) h2 h1))⟩

/-- Discrete penalty convergence `u^h_n → u^h` in `Vh` and `ContactSpace` as `λ_n → 0`. -/
theorem tendsto_isSolPchn_isSolPch
    (hconn : IsConnected (Ω : Set Euc)) {Γ₂ Γ₃ : Set Euc}
    (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃) {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hloads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nonneg : IsNonnegFrictionBound Ω Γ₃ F_b) {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ}
    (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    {Vh : Submodule ℝ (ContactSpace hd hΩ Γ₁)} [FiniteDimensional ℝ Vh]
    (hcompat : IsPenaltyCompatK (discreteContactK Γ₃ ν hν hν_meas Vh)
      ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) (j_int Ω Γ₃ ν hν hν_meas jν))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0))
    {u : Vh} (hu : IsSolPch Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ Vh u)
    {uSeq : ℕ → Vh} (huSeq : ∀ n, IsSolPchn Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) Vh (uSeq n)) :
    Tendsto uSeq atTop (𝓝 u) ∧
      Tendsto (fun n ↦ (uSeq n : ContactSpace hd hΩ Γ₁)) atTop
        (𝓝 (u : ContactSpace hd hΩ Γ₁)) := by
  have hP' := isContactBoundaryPartition_iff.mp hpart
  have hL' := isAdmissibleContactLoads_iff.mp hloads
  have hA_ex := isAdmissibleOperator_discreteOpA hconn hP'.1 hpart.subset_frontier_one
    hP'.2.2.2.2.2.2.2.1 hℱ Vh
  have hLip := isBoundedBallLipschitz_discretePhi Γ₃ ν hν hν_meas hL'.1 Vh
  have hφlip : IsBoundedBallLipschitz (discretePhi Γ₃ ν hν hν_meas F_b Vh) :=
    isBoundedBallLipschitz_iff.2 fun _ _ ↦ ⟨max 1 hLip.choose,
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x y _ _ ↦
        (hLip.choose_spec.2 x y).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  have hu' := (isSolPch_iff_isSolP (ν := ν) (hν := hν) (hν_meas := hν_meas)
    hℱ hL'.1 hL'.2.1 hL'.2.2 Vh u).mp hu
  have huSeq' : ∀ n, IsSolQn (discreteOpA hℱ Vh) (discretePhi Γ₃ ν hν hν_meas F_b Vh)
      (j_int Ω Γ₃ ν hν hν_meas jν) ((contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL) lam
      (discreteRhs Γ₂ f₀ f₂ hL'.2.1 hL'.2.2 Vh) n (uSeq n) := fun n ↦
    isSolQn_iff.2 ((isSolPchn_iff_isSolQ (ν := ν) (hν := hν) (hν_meas := hν_meas)
      hℱ hL'.1 hL'.2.1 hL'.2.2 hjν Vh (uSeq n)).mp (huSeq n))
  have hlim := theorem_5_penalty_convergence
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (isAdmissibleConstraint_discreteContactK Γ₃ ν hν hν_meas Vh) hA_ex.choose_spec
    (isConvexLsc_discretePhi Γ₃ ν hν hν_meas hL'.1 hFb_nonneg Vh)
    (isAdmissiblePenaltyPotential_j_int hΩ hν hν_meas hjν)
    (γ := (contactTraceL hd hΩ Γ₁ Γ₃).comp Vh.subtypeL)
    ((isCompactOperator_contactTraceL hd hΩ Γ₁ Γ₃).comp_clm Vh.subtypeL)
    (isLipschitzDualOp_discreteOpA hℱ Vh) hφlip hcompat hlam_pos hlam_lim hu' huSeq'
  exact ⟨hlim, (continuous_subtype_val.tendsto u).comp hlim⟩

end DiscreteProblems

section LameAndBenchmark

/-- 2D isotropic linear elastic Lamé tensor `\mathcal{F}\omega` (`\eqref{elastic_tensor}`,
`main.tex:1235`) parametrized by Young's modulus `E` and Poisson's ratio `κ`. -/
def lameElasticTensor (E κ : ℝ) (ω : SymmTensor 2) : SymmTensor 2 :=
  ⟨WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦
    E * κ / ((1 + κ) * (1 - 2 * κ)) * (ω.1 0 0 + ω.1 1 1) * (if i = j then 1 else 0) +
      E / (1 + κ) * ω.1 i j)),
    fun i j ↦ by simp only [(mem_symmTensorSubmodule_iff.mp ω.2) i j, @eq_comm _ i j]⟩

theorem lameElasticTensor_def (E κ : ℝ) (ω : SymmTensor 2) :
    lameElasticTensor E κ ω =
      ⟨WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦
        E * κ / ((1 + κ) * (1 - 2 * κ)) * (ω.1 0 0 + ω.1 1 1) * (if i = j then 1 else 0) +
          E / (1 + κ) * ω.1 i j)),
        fun i j ↦ by simp only [(mem_symmTensorSubmodule_iff.mp ω.2) i j, @eq_comm _ i j]⟩ := by
  rfl

@[simp, grind =] theorem lameElasticTensor_apply (E κ : ℝ) (ω : SymmTensor 2) (i j : Fin 2) :
    (lameElasticTensor E κ ω : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) i j =
      E * κ / ((1 + κ) * (1 - 2 * κ)) * (ω.1 0 0 + ω.1 1 1) * (if i = j then 1 else 0) +
        E / (1 + κ) * ω.1 i j := by rfl

theorem lameElasticTensor_zero (E κ : ℝ) : lameElasticTensor E κ 0 = 0 := by ext i j; simp

theorem lameElasticTensor_sub (E κ : ℝ) (ε₁ ε₂ : SymmTensor 2) :
    lameElasticTensor E κ ε₁ - lameElasticTensor E κ ε₂ = lameElasticTensor E κ (ε₁ - ε₂) := by
  ext i j; simp only [Submodule.coe_sub, PiLp.sub_apply, lameElasticTensor_apply]; ring

private lemma symmTensor2_norm_sq (τ : SymmTensor 2) :
    ‖τ‖ ^ 2 = (τ.1 0 0) ^ 2 + (τ.1 0 1) ^ 2 + (τ.1 1 0) ^ 2 + (τ.1 1 1) ^ 2 := by
  change ‖τ.1‖ ^ 2 = _
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring

/-- For `0 < E`, `0 < κ < 1 / 2`, the 2D Lamé tensor satisfies `(IF)` (`\eqref{IF}`) with
sharp Lipschitz constant `E / ((1 + κ) * (1 - 2 * κ))` and monotonicity `E / (1 + κ)`. -/
theorem isAdmissibleElasticityOp_lameElasticTensor
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {E κ : ℝ} (hE : 0 < E) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1 / 2) :
    IsAdmissibleElasticityOp Ω (E / ((1 + κ) * (1 - 2 * κ))) (E / (1 + κ))
      (fun _ ↦ lameElasticTensor E κ) := by
  have h1κ : 0 < 1 + κ := by linarith
  have h2κ : 0 < 1 - 2 * κ := by linarith
  have h2κ' : 1 - κ * 2 ≠ 0 := by linarith
  let lam := E * κ / ((1 + κ) * (1 - 2 * κ)); let twoMu := E / (1 + κ)
  have hlam : 0 ≤ lam := by positivity
  have hL_eq : E / ((1 + κ) * (1 - 2 * κ)) = 2 * lam + twoMu := by
    dsimp [lam, twoMu]; field_simp [h1κ.ne', h2κ.ne', h2κ']; ring
  refine isAdmissibleElasticityOp_iff.2 ⟨div_pos hE (mul_pos h1κ h2κ), div_pos hE h1κ,
    Eventually.of_forall fun _ ε₁ ε₂ ↦ ?_, Eventually.of_forall fun _ ε₁ ε₂ ↦ ?_,
    fun _ ↦ aestronglyMeasurable_const, ?_⟩
  · rw [lameElasticTensor_sub, hL_eq]
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg _))
    set τ := ε₁ - ε₂
    have hnorm_F : ‖lameElasticTensor E κ τ‖ ^ 2 =
        (lam * (τ.1 0 0 + τ.1 1 1) + twoMu * τ.1 0 0) ^ 2 + (twoMu * τ.1 0 1) ^ 2 +
          (twoMu * τ.1 1 0) ^ 2 + (lam * (τ.1 0 0 + τ.1 1 1) + twoMu * τ.1 1 1) ^ 2 := by
      change ‖(lameElasticTensor E κ τ).1‖ ^ 2 = _
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        lameElasticTensor_apply]
      dsimp only [lam, twoMu]; norm_num; ring
    rw [mul_pow, hnorm_F, symmTensor2_norm_sq τ]
    have htr_all : (τ.1 0 0 + τ.1 1 1) ^ 2 ≤
        2 * ((τ.1 0 0) ^ 2 + (τ.1 0 1) ^ 2 + (τ.1 1 0) ^ 2 + (τ.1 1 1) ^ 2) := by
      nlinarith [sq_nonneg (τ.1 0 0 - τ.1 1 1), sq_nonneg (τ.1 0 1), sq_nonneg (τ.1 1 0)]
    nlinarith [mul_le_mul_of_nonneg_left htr_all
      (show 0 ≤ 2 * lam ^ 2 + 2 * lam * twoMu by positivity)]
  · rw [lameElasticTensor_sub]; set τ := ε₁ - ε₂
    have hinn : ⟪lameElasticTensor E κ τ, τ⟫_ℝ =
        lam * (τ.1 0 0 + τ.1 1 1) ^ 2 +
          twoMu * ((τ.1 0 0) ^ 2 + (τ.1 0 1) ^ 2 + (τ.1 1 0) ^ 2 + (τ.1 1 1) ^ 2) := by
      change ⟪(lameElasticTensor E κ τ).1, τ.1⟫_ℝ = _
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, lameElasticTensor_apply]
      dsimp only [lam, twoMu]; norm_num; ring
    rw [hinn, symmTensor2_norm_sq τ]; nlinarith [mul_nonneg hlam (sq_nonneg (τ.1 0 0 + τ.1 1 1))]
  · simp_rw [lameElasticTensor_zero]; exact MemLp.zero

/-- Joint admissibility of the §5 numerical benchmark parameters (`main.tex:1239-1240`) on any
bounded Lipschitz domain `Ω ⊂ ℝ²`: `E = 12000`, `κ = 0.42`, `f₀ = !₂[-200, -800]`,
`F_b = 10`, `f₂ = 0`, and softening potential `ex3Jν 0.1 0.1`. -/
theorem benchmark_contact_params_admissible
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin 2))) :
    let E : ℝ := 12000
    let κ : ℝ := 0.42
    let ℱ : EuclideanSpace ℝ (Fin 2) → SymmTensor 2 → SymmTensor 2 :=
      fun _ ↦ lameElasticTensor E κ
    let F_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 10
    let f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[-200, -800]
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let jν : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ ↦ ex3Jν 0.1 0.1
    IsAdmissibleElasticityOp Ω (E / ((1 + κ) * (1 - 2 * κ))) (E / (1 + κ)) ℱ ∧
      IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂ ∧
      IsNonnegFrictionBound Ω Γ₃ F_b ∧
      IsAdmissibleNormalPotential Ω Γ₃ (0.1 + 1) 0 0 jν ∧
      IsNormalPotentialNegCone Ω Γ₃ jν ∧
      IsNormalPotentialPosNeg Ω Γ₃ jν ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ¬ ConvexOn ℝ Set.univ (jν x) := by
  have hvol : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        obtain ⟨R, hR⟩ := (isBoundedLipschitzDomain_iff.mp hΩ).1.subset_closedBall 0
        exact (measure_mono hR).trans_lt measure_closedBall_lt_top⟩
  have hsurf : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ₃) :=
    have := isFiniteMeasure_surface hΩ; inferInstance
  exact ⟨isAdmissibleElasticityOp_lameElasticTensor (by norm_num) (by norm_num) (by norm_num),
    isAdmissibleContactLoads_iff.2 ⟨memLp_const _, memLp_const _, MemLp.zero⟩,
    isNonnegFrictionBound_iff.2 (Eventually.of_forall fun _ ↦ by norm_num),
    ex3_isAdmissibleNormalPotential (a := 0.1) (b := 0.1) (by norm_num) (by norm_num),
    ex3_isNormalPotentialNegCone (a := 0.1) (b := 0.1) (by norm_num) (by norm_num),
    ex3_isNormalPotentialPosNeg (a := 0.1) (b := 0.1) (by norm_num) (by norm_num),
    fun _ ↦ not_convexOn_ex3Jν (by norm_num)⟩

end LameAndBenchmark
end FEMDiscretization

end Papers.arxiv_2409_16031

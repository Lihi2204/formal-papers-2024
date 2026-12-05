module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2402_02493.SubspaceSwitching

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Volterra System and Second-Order ODE for Subspace-Switching Characteristic Functions

Formalizes Theorem 3 and its proof in Subsection 4.4 (lines 531–670) of Valery Doobko and Elena
Karachanskaya, *Indicator Random Processes and its Application for Modeling Open Stochastic Systems*
(`arXiv:2402.02493v1`), covering the coupled Volterra integral system, positivity and $C^\infty$
regularity on $[0, \infty)$, the second-order linear differential equation for the
subspace-switching characteristic function, and the source erratum counterexample for the extra
$\beta^2$ factor in `\label{2022}`.

## Main declarations

- **Volterra system, smooth regularity, and second-order ODE**:
  `Papers.arxiv_2402_02493.subspaceSwitchingAuxK`,
  `Papers.arxiv_2402_02493.subspaceSwitching_volterra_system`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_zero`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_pos`,
  `Papers.arxiv_2402_02493.hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici`,
  `Papers.arxiv_2402_02493.hasDerivWithinAt_subspaceSwitchingAuxK_Ici`,
  `Papers.arxiv_2402_02493.derivWithin_subspaceSwitchingRealCharFun_zero`,
  `Papers.arxiv_2402_02493.contDiffOn_subspaceSwitchingRealCharFun`,
  `Papers.arxiv_2402_02493.hasDerivWithinAt_derivWithin_subspaceSwitchingRealCharFun_Ici`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_ode_Ici`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_ode_Ioi`,
  `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_ode_Ici`,
  `Papers.arxiv_2402_02493.erratum2_subspaceSwitching_paper_ode_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`, Subsection 4.4, lines 531–670):
  - Theorem 3, Eq. (21), Eqs. (24)–(25), lines 531–669:
    `Papers.arxiv_2402_02493.subspaceSwitching_volterra_system`,
    `Papers.arxiv_2402_02493.contDiffOn_subspaceSwitchingRealCharFun`,
    `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_ode_Ici`,
    `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun_ode_Ioi`,
    `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_ode_Ici`,
    `Papers.arxiv_2402_02493.erratum2_subspaceSwitching_paper_ode_ne_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_02493

/-! ### Second-order ODE for the subspace-switching characteristic function -/

section SubspaceSwitchingODE

private def dyadicLeftTime (k : ℕ) (τ : ℝ) : ℝ≥0 :=
  ((⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ)

private lemma dyadicLeftTime_le (k : ℕ) (τ : ℝ) : dyadicLeftTime k τ ≤ τ.toNNReal := by
  have hk : (0 : ℝ≥0) < ((2 : ℕ) ^ k : ℕ) := by positivity
  exact (div_le_iff₀ hk).mpr (Nat.floor_le (by positivity))

private lemma dyadicLeftTime_mono_k (τ : ℝ) : Monotone (fun k : ℕ ↦ dyadicLeftTime k τ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hk : (0 : ℝ≥0) < ((2 : ℕ) ^ k : ℕ) := by positivity
  have hk1 : (0 : ℝ≥0) < ((2 : ℕ) ^ (k + 1) : ℕ) := by positivity
  rw [dyadicLeftTime, dyadicLeftTime, div_le_div_iff₀ hk hk1]
  have hpow : (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ≥0) = 2 * (((2 : ℕ) ^ k : ℕ) : ℝ≥0) := by
    push_cast; ring
  rw [hpow, show ((⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ : ℕ) : ℝ≥0) *
      (2 * (((2 : ℕ) ^ k : ℕ) : ℝ≥0)) =
      (((2 * ⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ : ℕ) : ℝ≥0)) * (((2 : ℕ) ^ k : ℕ) : ℝ≥0) by
    push_cast; ring]
  refine mul_le_mul_of_nonneg_right ?_ hk.le
  rw [← show (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ≥0) = 2 * (((2 : ℕ) ^ k : ℕ) : ℝ≥0) from hpow]
  exact_mod_cast Nat.le_floor (by
    have hfl : (⌊τ.toNNReal * (2 : ℝ≥0) ^ k⌋₊ : ℝ≥0) ≤ τ.toNNReal * (2 : ℝ≥0) ^ k :=
      Nat.floor_le (by positivity)
    calc ((2 * ⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ : ℕ) : ℝ≥0)
        = 2 * (⌊τ.toNNReal * (2 : ℝ≥0) ^ k⌋₊ : ℝ≥0) := by push_cast; ring
      _ ≤ 2 * (τ.toNNReal * (2 : ℝ≥0) ^ k) := mul_le_mul_of_nonneg_left hfl (by positivity)
      _ = τ.toNNReal * ((2 : ℝ≥0) ^ (k + 1)) := by rw [pow_succ']; ring
      _ = τ.toNNReal * ((2 : ℕ) ^ (k + 1) : ℕ) := by norm_cast)

private lemma tendsto_dyadicLeftTime {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun k : ℕ ↦ (dyadicLeftTime k τ : ℝ)) atTop (𝓝 τ) := by
  have h1 : Tendsto (fun k : ℕ ↦ τ - (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 τ) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [one_div_pow] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlt := Nat.lt_floor_add_one (τ.toNNReal * ((2 : ℕ) ^ k : ℕ))
    have hlt_real : τ * (2 : ℝ) ^ k < (⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ : ℝ) + 1 := by
      have hcast : ((τ.toNNReal * ((2 : ℕ) ^ k : ℕ) : ℝ≥0) : ℝ) <
          (((⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ + 1 : ℕ) : ℝ≥0) : ℝ) := by
        exact_mod_cast hlt
      simpa [Real.coe_toNNReal τ hτ] using hcast
    have hdiv : τ - 1 / (2 : ℝ) ^ k < (dyadicLeftTime k τ : ℝ) := by
      rw [dyadicLeftTime]
      push_cast
      rw [lt_div_iff₀ hk, sub_mul, one_div_mul_cancel hk.ne', sub_lt_iff_lt_add]
      simpa using hlt_real
    exact hdiv.le
  · simpa [Real.coe_toNNReal τ hτ] using NNReal.coe_le_coe.mpr (dyadicLeftTime_le k τ)

private lemma intervalIntegrable_of_bound_real {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (C : ℝ) (hb : ∀ τ, ‖f τ‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hf.restrict C (.of_forall hb)

private lemma pathwise_exp_integral_sub_one {m : ℝ → ℕ} (hm : Monotone m) (g : ℕ → ℝ)
    {C : ℝ} (hg : ∀ n, |g n| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-∫ τ in (0 : ℝ)..t, g (m τ)) - 1 =
      -∫ s in (0 : ℝ)..t, g (m s) * Real.exp (-∫ τ in (0 : ℝ)..s, g (m τ)) := by
  have hgm_meas : Measurable (fun τ : ℝ ↦ g (m τ)) :=
    (measurable_of_countable g).comp hm.measurable
  have hgm_int (a b : ℝ) : IntervalIntegrable (fun τ ↦ g (m τ)) volume a b :=
    intervalIntegrable_of_bound_real hgm_meas.aestronglyMeasurable C (fun τ ↦ by
      simpa [Real.norm_eq_abs] using hg (m τ)) a b
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g (m τ)
  have hA_cont : Continuous A := intervalIntegral.continuous_primitive hgm_int 0
  let F : ℝ → ℝ := fun s ↦ Real.exp (-A s)
  have hF_cont : Continuous F := Real.continuous_exp.comp hA_cont.neg
  let rLim : ℝ → ℕ := fun x ↦ sInf (m '' Ioi x)
  have hderiv (x : ℝ) (_ : x ∈ Ioo 0 t) :
      HasDerivWithinAt F (-g (rLim x) * F x) (Ioi x) x := by
    have hne : (m '' Ioi x).Nonempty := ⟨m (x + 1), x + 1, by simp, rfl⟩
    obtain ⟨y₀, hy₀_gt, hy₀_eq⟩ := Nat.sInf_mem hne
    have hy₀_mem : x < y₀ := hy₀_gt
    have hconst : ∀ u ∈ Ioo x y₀, m u = rLim x := fun u hu ↦ by
      have h1 : m u ≤ m y₀ := hm hu.2.le
      have h2 : m y₀ = rLim x := hy₀_eq
      exact le_antisymm (h2 ▸ h1) (Nat.sInf_le ⟨u, hu.1, rfl⟩)
    have hA_aff : ∀ u ∈ Ioo x y₀, A u = A x + (u - x) * g (rLim x) := fun u hu ↦ by
      have hadj := (intervalIntegral.integral_add_adjacent_intervals (hgm_int 0 x)
        (hgm_int x u)).symm
      have hxu : ∫ τ in x..u, g (m τ) = (u - x) * g (rLim x) := by
        have hcongr : ∫ τ in x..u, g (m τ) = ∫ _ in x..u, g (rLim x) := by
          refine intervalIntegral.integral_congr_ae_restrict ?_
          rw [uIoc_of_le hu.1.le]
          exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun τ hτ ↦
            congrArg g (hconst τ ⟨hτ.1, hτ.2.trans_lt hu.2⟩))
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [A]
      linarith
    have hA_d : HasDerivWithinAt A (g (rLim x)) (Ioi x) x := by
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ A x + (u - x) * g (rLim x)) (g (rLim x))
          (Ioi x) x := by
        simpa using (((hasDerivWithinAt_id x (Ioi x)).sub_const x).mul_const (g (rLim x))
          ).const_add (A x)
      exact hlin.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy₀_mem) hA_aff) (by ring)
    have hexp := (Real.hasDerivAt_exp (-A x)).comp_hasDerivWithinAt x hA_d.neg
    refine hexp.congr_deriv ?_
    dsimp only [F]
    ring
  have hae_eq : (fun s : ℝ ↦ -g (rLim s) * F s) =ᵐ[volume] (fun s : ℝ ↦ -g (m s) * F s) := by
    have hnull : volume {s : ℝ | ¬ ContinuousAt m s} = 0 :=
      hm.countable_not_continuousAt.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
    have hcont_s : ContinuousAt m s := not_not.mp hs
    have hev : ∀ᶠ u in 𝓝 s, m u = m s :=
      hcont_s.tendsto (isOpen_discrete {m s} |>.mem_nhds rfl)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hne : (m '' Ioi s).Nonempty := ⟨m (s + 1), s + 1, by simp, rfl⟩
    obtain ⟨y₀, hy₀_gt, hy₀_eq⟩ := Nat.sInf_mem hne
    have hy₀_mem : s < y₀ := hy₀_gt
    let u := min (s + δ / 2) ((s + y₀) / 2)
    have hu_gt : s < u := lt_min (by linarith) (by linarith)
    have hu_lt_y₀ : u ≤ y₀ := (min_le_right _ _).trans (by linarith)
    have hu_dist : dist u s < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (s + δ / 2) ((s + y₀) / 2)]
    have hmu : m u = m s := hball hu_dist
    have hr_eq : rLim s = m s := by
      have h1 : m u ≤ m y₀ := hm hu_lt_y₀
      have h2 : m y₀ = rLim s := hy₀_eq
      rw [hmu, h2] at h1
      exact le_antisymm (Nat.sInf_le ⟨u, hu_gt, hmu⟩) h1
    rw [hr_eq]
  have hrhs_int : IntervalIntegrable (fun s ↦ -g (m s) * F s) volume 0 t := by
    have hC_F : ∃ B, ∀ s ∈ uIcc 0 t, ‖F s‖ ≤ B :=
      isCompact_uIcc.exists_bound_of_continuousOn hF_cont.continuousOn
    obtain ⟨B, hB⟩ := hC_F
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr ?_
    have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (hgm_meas.neg.mul hF_cont.measurable).aestronglyMeasurable
      (max C 0 * max B 0) ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ ?_))
    rw [norm_mul, norm_neg, Real.norm_eq_abs]
    have hs_mem : s ∈ uIcc 0 t := uIcc_of_le ht ▸ ⟨hs.1.le, hs.2⟩
    exact mul_le_mul ((hg (m s)).trans (le_max_left C 0))
      ((hB s hs_mem).trans (le_max_left B 0)) (norm_nonneg _) (le_max_right C 0)
  have hlhs_int : IntervalIntegrable (fun s ↦ -g (rLim s) * F s) volume 0 t :=
    hrhs_int.congr_ae (ae_restrict_of_ae hae_eq.symm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF_cont.continuousOn
    hderiv hlhs_int
  have hF0 : F 0 = 1 := by simp [F, A]
  rw [hF0] at hftc
  have hcongr : ∫ s in (0 : ℝ)..t, -g (rLim s) * F s = ∫ s in (0 : ℝ)..t, -g (m s) * F s :=
    intervalIntegral.integral_congr_ae (hae_eq.mono fun _ h _ ↦ h)
  rw [← hftc, hcongr]
  simp_rw [neg_mul]
  exact intervalIntegral.integral_neg

section FixedPoissonODE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

private lemma measurable_dyadicCount (hM : ∀ t, Measurable (M t)) (k : ℕ) :
    Measurable (fun p : ℝ × Ω ↦ M (dyadicLeftTime k p.1) p.2) := by
  intro S _
  have hpre : (fun p : ℝ × Ω ↦ M (dyadicLeftTime k p.1) p.2) ⁻¹' S =
      ⋃ j : ℕ, {τ : ℝ | ⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ = j} ×ˢ
        {ω : Ω | M (((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ)) ω ∈ S} := by
    ext ⟨τ, ω⟩; simp [dyadicLeftTime]
  rw [hpre]
  refine MeasurableSet.iUnion fun j ↦ ?_
  have hτ_m : Measurable (fun τ : ℝ ↦ ⌊τ.toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊) :=
    ((continuous_real_toNNReal.measurable).mul measurable_const).nat_floor
  exact (hτ_m (measurableSet_singleton j)).prod (hM _ trivial)

private lemma ae_dyadicLim_eq_eval (hM : IsHomogeneousPoissonProcess M r P) (s : ℝ) :
    (fun ω ↦ limUnder atTop (fun k : ℕ ↦ M (dyadicLeftTime k s) ω)) =ᵐ[P]
      (fun ω ↦ M s.toNNReal ω) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  by_cases hs : s ≤ 0
  · have h0 : s.toNNReal = 0 := Real.toNNReal_of_nonpos hs
    have hd0 (k : ℕ) : dyadicLeftTime k s = 0 := by simp [dyadicLeftTime, h0]
    exact .of_forall fun ω ↦ by
      simp_rw [hd0, h0]
      exact (tendsto_const_nhds (x := M 0 ω)).limUnder_eq
  · push Not at hs
    let L : Ω → ℕ := fun ω ↦ limUnder atTop (fun k : ℕ ↦ M (dyadicLeftTime k s) ω)
    have hconv_mono : ∀ ω, Monotone (fun u ↦ M u ω) →
        Tendsto (fun k : ℕ ↦ M (dyadicLeftTime k s) ω) atTop (𝓝 (L ω)) ∧
          L ω ≤ M s.toNNReal ω := fun ω hmono ↦ by
      have hseq_mono : Monotone (fun k : ℕ ↦ M (dyadicLeftTime k s) ω) :=
        fun i j hij ↦ hmono (dyadicLeftTime_mono_k s hij)
      have hbdd : BddAbove (range fun k : ℕ ↦ M (dyadicLeftTime k s) ω) :=
        ⟨M s.toNNReal ω, by rintro _ ⟨k, rfl⟩; exact hmono (dyadicLeftTime_le k s)⟩
      have htend := tendsto_atTop_ciSup hseq_mono hbdd
      have hL_eq : L ω = ⨆ i : ℕ, M (dyadicLeftTime i s) ω := htend.limUnder_eq
      exact ⟨hL_eq ▸ htend, hL_eq ▸ ciSup_le fun k ↦ hmono (dyadicLeftTime_le k s)⟩
    have hbad_le (k : ℕ) :
        P {ω | Monotone (fun u ↦ M u ω) ∧ L ω ≠ M s.toNNReal ω} ≤
          P {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0} := by
      refine measure_mono fun ω ⟨hmono, hne⟩ ↦ ?_
      obtain ⟨htend, hle⟩ := hconv_mono ω hmono
      have hlt : L ω < M s.toNNReal ω := lt_of_le_of_ne hle hne
      have hmk_le : M (dyadicLeftTime k s) ω ≤ L ω :=
        ge_of_tendsto htend (eventually_ge_atTop k |>.mono fun j hj ↦
          hmono (dyadicLeftTime_mono_k s hj))
      change M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0
      omega
    have hprob_tend : Tendsto
        (fun k : ℕ ↦ P {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0}) atTop (𝓝 0) := by
      have hprob_eq (k : ℕ) :
          P.real {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω = 0} =
            Real.exp (-((r * (s.toNNReal - dyadicLeftTime k s) : ℝ≥0) : ℝ)) := by
        have hlaw := hM.hasLaw_sub (dyadicLeftTime_le k s)
        have hpre : {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω = 0} =
            (fun ω ↦ M s.toNNReal ω - M (dyadicLeftTime k s) ω) ⁻¹' {0} := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          (measurableSet_singleton 0), hlaw.map_eq, ← measureReal_def,
          poissonMeasure_real_singleton]
        simp
      have hexp_tend : Tendsto
          (fun k : ℕ ↦ Real.exp (-((r * (s.toNNReal - dyadicLeftTime k s) : ℝ≥0) : ℝ)))
          atTop (𝓝 1) := by
        rw [← Real.exp_zero]
        refine (Real.continuous_exp.tendsto 0).comp ?_
        have hsub : Tendsto (fun k : ℕ ↦ -(r : ℝ) * (s - (dyadicLeftTime k s : ℝ))) atTop
            (𝓝 (-(r : ℝ) * (s - s))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_dyadicLeftTime hs.le))
        rw [sub_self, mul_zero] at hsub
        refine hsub.congr fun k ↦ ?_
        have hle := dyadicLeftTime_le k s
        push_cast [NNReal.coe_sub hle, Real.coe_toNNReal s hs.le]
        ring
      have hreal_zero : Tendsto
          (fun k : ℕ ↦ P.real {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0})
          atTop (𝓝 0) := by
        have hcompl (k : ℕ) :
            P.real {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0} =
              1 - P.real {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω = 0} := by
          have hm0 : MeasurableSet {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω = 0} :=
            ((hM.measurable _).sub (hM.measurable _)) (measurableSet_singleton 0)
          exact probReal_compl_eq_one_sub hm0 (μ := P)
        simp_rw [hcompl, hprob_eq]
        simpa only [sub_self] using tendsto_const_nhds (x := (1 : ℝ)).sub hexp_tend
      have henn : (fun k : ℕ ↦ P {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0}) =
          fun k : ℕ ↦ ENNReal.ofReal
            (P.real {ω | M s.toNNReal ω - M (dyadicLeftTime k s) ω ≠ 0}) := by
        ext k; rw [ofReal_measureReal]
      rw [henn, ← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
    have hbad_null : P {ω | Monotone (fun u ↦ M u ω) ∧ L ω ≠ M s.toNNReal ω} = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hprob_tend hbad_le) zero_le
    filter_upwards [hM.ae_monotone, compl_mem_ae_iff.mpr hbad_null] with ω hmono hnotbad
    by_contra hne
    exact hnotbad ⟨hmono, hne⟩

omit [MeasurableSpace Ω] in
private lemma subspaceSwitchingFactor_eq_exp_neg_integral {M : ℝ≥0 → Ω → ℕ}
    (b α β : ℝ) {t : ℝ} {ω : Ω} (hmono : Monotone (fun u ↦ M u ω)) :
    subspaceSwitchingFactor M b α β t ω =
      Real.exp (-∫ τ in (0 : ℝ)..t,
        ((1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2 +
          (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2 * Real.cos (Real.pi * (M τ.toNNReal ω : ℝ)))) := by
  have hm_real : Measurable (fun τ : ℝ ↦ M τ.toNNReal ω) :=
    (Monotone.measurable (fun x y hxy ↦ hmono (Real.toNNReal_mono hxy)))
  let q₁ : ℝ → ℝ := fun τ ↦ (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2
  let q₂ : ℝ → ℝ := fun τ ↦ (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2
  have hq₁ : IntervalIntegrable q₁ volume 0 t :=
    intervalIntegrable_of_bound_real
      (((measurable_of_countable fun n : ℕ ↦
        (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (n : ℝ))) * b ^ 2).comp
          hm_real).aestronglyMeasurable) ((1 / 2 : ℝ) * b ^ 2)
      (fun τ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have hc := Real.neg_one_le_cos (Real.pi * (M τ.toNNReal ω : ℝ))
          exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg b))]
        change (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2 ≤
          (1 / 2 : ℝ) * b ^ 2
        nlinarith [Real.cos_le_one (Real.pi * (M τ.toNNReal ω : ℝ)), sq_nonneg b]) 0 t
  have hq₂ : IntervalIntegrable q₂ volume 0 t :=
    intervalIntegrable_of_bound_real
      (((measurable_of_countable fun n : ℕ ↦
        (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (n : ℝ))) * b ^ 2).comp
          hm_real).aestronglyMeasurable) ((1 / 2 : ℝ) * b ^ 2)
      (fun τ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have hc := Real.cos_le_one (Real.pi * (M τ.toNNReal ω : ℝ))
          exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg b))]
        change (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2 ≤
          (1 / 2 : ℝ) * b ^ 2
        nlinarith [Real.neg_one_le_cos (Real.pi * (M τ.toNNReal ω : ℝ)), sq_nonneg b]) 0 t
  rw [subspaceSwitchingFactor_apply]
  congr 1
  change -(α ^ 2 * ∫ τ in (0 : ℝ)..t, q₁ τ) - β ^ 2 * ∫ τ in (0 : ℝ)..t, q₂ τ = _
  rw [← intervalIntegral.integral_const_mul (α ^ 2) q₁,
    ← intervalIntegral.integral_const_mul (β ^ 2) q₂,
    sub_eq_neg_add, ← neg_add]
  congr 1
  rw [add_comm (∫ x in (0 : ℝ)..t, β ^ 2 * q₂ x),
    ← intervalIntegral.integral_add (hq₁.const_mul _) (hq₂.const_mul _)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  dsimp only [q₁, q₂]
  ring

private lemma indepFun_pastFactor_helper
    (hM : IsHomogeneousPoissonProcess M r P) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t)
    (g : ℕ → ℝ) :
    let c_inc : Ω → ℝ := fun ω ↦ Real.cos (Real.pi * ((M t.toNNReal ω - M s.toNNReal ω : ℕ) : ℝ))
    let pastFactor : Ω → ℝ := fun ω ↦
      Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
        (g (M s.toNNReal ω) * Real.exp (-∫ τ in (0 : ℝ)..s,
          g (limUnder atTop (fun k : ℕ ↦ M (dyadicLeftTime k (min τ s)) ω))))
    IndepFun c_inc pastFactor P ∧ Measurable pastFactor := by
  let c_inc : Ω → ℝ := fun ω ↦ Real.cos (Real.pi * ((M t.toNNReal ω - M s.toNNReal ω : ℕ) : ℝ))
  let pastHist : Ω → Set.Iic s.toNNReal → ℕ := fun ω u ↦ M u.1 ω
  let mLim_s : ℝ × Ω → ℕ := fun p ↦
    limUnder atTop (fun k : ℕ ↦ M (dyadicLeftTime k (min p.1 s)) p.2)
  let pastFactor : Ω → ℝ := fun ω ↦
    Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
      (g (M s.toNNReal ω) * Real.exp (-∫ τ in (0 : ℝ)..s, g (mLim_s (τ, ω))))
  let dIdx (k : ℕ) (τ : ℝ) : Set.Iic s.toNNReal :=
    ⟨dyadicLeftTime k (min τ s),
      (dyadicLeftTime_le k (min τ s)).trans (Real.toNNReal_mono (min_le_right τ s))⟩
  let mLim_F : ℝ × (Set.Iic s.toNNReal → ℕ) → ℕ := fun p ↦
    limUnder atTop (fun k : ℕ ↦ p.2 (dIdx k p.1))
  have hmLim_F_meas : Measurable mLim_F := by
    have hstep (k : ℕ) : Measurable (fun p : ℝ × (Set.Iic s.toNNReal → ℕ) ↦ p.2 (dIdx k p.1)) := by
      intro S hS
      have hpre : (fun p : ℝ × (Set.Iic s.toNNReal → ℕ) ↦ p.2 (dIdx k p.1)) ⁻¹' S =
          ⋃ j ∈ {j : ℕ | (((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ)) ≤ s.toNNReal},
            {τ : ℝ | ⌊(min τ s).toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ = j} ×ˢ
              {h : Set.Iic s.toNNReal → ℕ |
                ∃ hj : (((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ)) ≤ s.toNNReal,
                  h ⟨((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ), hj⟩ ∈ S} := by
        ext ⟨τ, h⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod,
          exists_prop, dIdx, dyadicLeftTime]
        constructor
        · intro hh
          have hj : (((⌊(min τ s).toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊ : ℕ) : ℝ≥0) /
              ((2 : ℕ) ^ k : ℕ)) ≤ s.toNNReal :=
            (dyadicLeftTime_le k (min τ s)).trans (Real.toNNReal_mono (min_le_right τ s))
          exact ⟨_, hj, rfl, hj, hh⟩
        · rintro ⟨j, hj, rfl, _, hh⟩
          exact hh
      rw [hpre]
      refine MeasurableSet.biUnion (to_countable _) fun j hj ↦ ?_
      have hτ_m : Measurable (fun τ : ℝ ↦ ⌊(min τ s).toNNReal * ((2 : ℕ) ^ k : ℕ)⌋₊) :=
        ((continuous_real_toNNReal.measurable.comp
          (continuous_id.min continuous_const).measurable).mul measurable_const).nat_floor
      have hh_eq : {h : Set.Iic s.toNNReal → ℕ |
          ∃ hj' : (((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ)) ≤ s.toNNReal,
            h ⟨((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ), hj'⟩ ∈ S} =
          (fun h : Set.Iic s.toNNReal → ℕ ↦
            h ⟨((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ), hj⟩) ⁻¹' S := by
        ext h
        exact ⟨fun ⟨_, hh⟩ ↦ hh, fun hh ↦ ⟨hj, hh⟩⟩
      rw [hh_eq]
      exact (hτ_m (measurableSet_singleton j)).prod
        ((measurable_pi_apply (⟨((j : ℕ) : ℝ≥0) / ((2 : ℕ) ^ k : ℕ), hj⟩ : Set.Iic s.toNNReal)) hS)
    exact (StronglyMeasurable.limUnder fun k ↦ (hstep k).stronglyMeasurable).measurable
  let F : (Set.Iic s.toNNReal → ℕ) → ℝ := fun h ↦
    Real.cos (Real.pi * (h ⟨s.toNNReal, le_rfl⟩ : ℝ)) *
      (g (h ⟨s.toNNReal, le_rfl⟩) * Real.exp (-∫ τ in (0 : ℝ)..s, g (mLim_F (τ, h))))
  have hF_meas : Measurable F := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 s)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hsm : StronglyMeasurable (fun p : ℝ × (Set.Iic s.toNNReal → ℕ) ↦ g (mLim_F p)) :=
      ((measurable_of_countable g).comp hmLim_F_meas).stronglyMeasurable
    have hA_m : Measurable (fun h : Set.Iic s.toNNReal → ℕ ↦
        ∫ τ in (0 : ℝ)..s, g (mLim_F (τ, h))) := by
      simpa only [intervalIntegral.integral_of_le hs0] using
        (hsm.integral_prod_left (μ := volume.restrict (Ioc 0 s))).measurable
    have hev : Measurable (fun h : Set.Iic s.toNNReal → ℕ ↦ h ⟨s.toNNReal, le_rfl⟩) :=
      measurable_pi_apply (⟨s.toNNReal, le_rfl⟩ : Set.Iic s.toNNReal)
    exact (((measurable_of_countable fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ))).comp hev).mul
      (((measurable_of_countable g).comp hev).mul (Real.continuous_exp.measurable.comp hA_m.neg)))
  have hF_eq : pastFactor = F ∘ pastHist := by
    ext ω
    dsimp only [pastFactor, F, Function.comp_apply, mLim_s, mLim_F, pastHist, dIdx]
  have hpastHist_meas : Measurable pastHist := measurable_pi_iff.mpr fun u ↦ hM.measurable u.1
  have hind_shift := hM.hasIndepIncrements.indepFun_shift_nat hM.measurable hM.ae_zero
    hM.ae_monotone s.toNNReal
  have hc_proj : Measurable (fun z : ℝ≥0 → ℕ ↦
      Real.cos (Real.pi * (z (t.toNNReal - s.toNNReal) : ℝ))) :=
    (measurable_of_countable fun x : ℕ ↦ Real.cos (Real.pi * (x : ℝ))).comp
      (measurable_pi_apply (t.toNNReal - s.toNNReal))
  have hcomp := hind_shift.comp hc_proj hF_meas
  have hinc_eq : ((fun z : ℝ≥0 → ℕ ↦ Real.cos (Real.pi * (z (t.toNNReal - s.toNNReal) : ℝ))) ∘
      fun ω d ↦ M (s.toNNReal + d) ω - M s.toNNReal ω) = c_inc := by
    ext ω
    dsimp only [Function.comp_apply, c_inc]
    rw [add_tsub_cancel_of_le (Real.toNNReal_mono hst)]
  rw [hinc_eq, ← hF_eq] at hcomp
  have hpast_meas : Measurable pastFactor := by
    rw [hF_eq]
    exact hF_meas.comp hpastHist_meas
  exact ⟨hcomp, hpast_meas⟩

private lemma volterra_system_subspaceSwitching (hM : IsHomogeneousPoissonProcess M r P)
    (b α β : ℝ) :
    let μp : ℝ := (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2
    let μm : ℝ := (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2
    let J : ℝ → ℝ := subspaceSwitchingRealCharFun M P b α β
    let K : ℝ → ℝ := fun t ↦
      ∫ ω, Real.cos (Real.pi * (M t.toNNReal ω : ℝ)) * subspaceSwitchingFactor M b α β t ω ∂P
    ContinuousOn J (Ici 0) ∧ ContinuousOn K (Ici 0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → Integrable (fun ω ↦ subspaceSwitchingFactor M b α β t ω) P) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → J t = 1 - ∫ s in (0 : ℝ)..t, (μp * J s + μm * K s)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → K t = Real.exp (-2 * (r : ℝ) * t) *
        (1 - ∫ s in (0 : ℝ)..t, Real.exp (2 * (r : ℝ) * s) * (μp * K s + μm * J s))) := by
  intro μp μm J K
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let g : ℕ → ℝ := fun n ↦ μp + μm * Real.cos (Real.pi * (n : ℝ))
  let B : ℝ := |μp| + |μm|
  have hg_bdd (n : ℕ) : |g n| ≤ B := by
    dsimp only [g, B]
    have habs : |μp + μm * Real.cos (Real.pi * (n : ℝ))| ≤
        |μp| + |μm * Real.cos (Real.pi * (n : ℝ))| := abs_add_le _ _
    have hmul : |μm * Real.cos (Real.pi * (n : ℝ))| ≤ |μm| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg μm) (Real.abs_cos_le_one _)
    linarith
  let mLim : ℝ × Ω → ℕ := fun p ↦ limUnder atTop (fun k : ℕ ↦ M (dyadicLeftTime k p.1) p.2)
  have hmLim_sm : StronglyMeasurable mLim :=
    StronglyMeasurable.limUnder fun k ↦ (measurable_dyadicCount hM.measurable k).stronglyMeasurable
  have hmLim_meas : Measurable mLim := hmLim_sm.measurable
  have hmLim_slice (s : ℝ) : (fun ω ↦ mLim (s, ω)) =ᵐ[P] (fun ω ↦ M s.toNNReal ω) :=
    ae_dyadicLim_eq_eval hM s
  have hmLim_ae_eq (ω : Ω) (hmono : Monotone (fun u ↦ M u ω)) :
      (fun s : ℝ ↦ mLim (s, ω)) =ᵐ[volume] (fun s : ℝ ↦ M s.toNNReal ω) := by
    have hm_real : Monotone (fun u : ℝ ↦ M u.toNNReal ω) := fun x y hxy ↦
      hmono (Real.toNNReal_mono hxy)
    have hnull : volume {s : ℝ | ¬ ContinuousAt (fun u : ℝ ↦ M u.toNNReal ω) s} = 0 :=
      hm_real.countable_not_continuousAt.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
    have hc : ContinuousAt (fun u : ℝ ↦ M u.toNNReal ω) s := not_not.mp hs
    by_cases hs0 : s ≤ 0
    · have h0 : s.toNNReal = 0 := Real.toNNReal_of_nonpos hs0
      have hd0 (k : ℕ) : dyadicLeftTime k s = 0 := by simp [dyadicLeftTime, h0]
      simp only [mLim, hd0, h0]
      exact (tendsto_const_nhds (x := M 0 ω)).limUnder_eq
    · push Not at hs0
      have hev : ∀ᶠ u in 𝓝 s, M u.toNNReal ω = M s.toNNReal ω :=
        hc.tendsto (isOpen_discrete {M s.toNNReal ω} |>.mem_nhds rfl)
      have htend_m : Tendsto (fun k : ℕ ↦ M (dyadicLeftTime k s) ω) atTop
          (𝓝 (M s.toNNReal ω)) := by
        have hcomp : Tendsto (fun k : ℕ ↦ M (dyadicLeftTime k s : ℝ).toNNReal ω) atTop
            (𝓝 (M s.toNNReal ω)) :=
          (tendsto_const_nhds (x := M s.toNNReal ω)).congr'
            (((tendsto_dyadicLeftTime hs0.le).eventually hev).mono fun _ h ↦ h.symm)
        simpa only [Real.toNNReal_coe] using hcomp
      exact htend_m.limUnder_eq
  let A_lim : ℝ → Ω → ℝ := fun u ω ↦ ∫ τ in (0 : ℝ)..u, g (mLim (τ, ω))
  let f_lim : ℝ → Ω → ℝ := fun u ω ↦ Real.exp (-A_lim u ω)
  have hgm_meas : Measurable (fun p : ℝ × Ω ↦ g (mLim p)) :=
    (measurable_of_countable g).comp hmLim_meas
  have hA_lim_meas (u : ℝ) : Measurable (fun ω ↦ A_lim u ω) := by
    have : IsFiniteMeasure (volume.restrict (uIoc 0 u)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hsm : StronglyMeasurable (Function.uncurry (fun τ ω ↦ g (mLim (τ, ω)))) :=
      hgm_meas.stronglyMeasurable
    have hint_m : Measurable (fun ω ↦ ∫ τ in uIoc 0 u, g (mLim (τ, ω))) :=
      (hsm.integral_prod_left (μ := volume.restrict (uIoc 0 u))).measurable
    rcases le_total 0 u with hu | hu
    · simpa only [A_lim, intervalIntegral.integral_of_le hu, uIoc_of_le hu] using hint_m
    · have hneg : Measurable (fun ω ↦ -(∫ τ in uIoc 0 u, g (mLim (τ, ω)))) := hint_m.neg
      simpa only [A_lim, intervalIntegral.integral_of_ge hu, uIoc_of_ge hu] using hneg
  have hf_lim_meas (u : ℝ) : Measurable (fun ω ↦ f_lim u ω) :=
    Real.continuous_exp.measurable.comp (hA_lim_meas u).neg
  have hf_ae_eq (u : ℝ) : (fun ω ↦ subspaceSwitchingFactor M b α β u ω) =ᵐ[P] f_lim u := by
    filter_upwards [hM.ae_monotone] with ω hmono
    rw [subspaceSwitchingFactor_eq_exp_neg_integral b α β hmono]
    congr 2
    exact intervalIntegral.integral_congr_ae
      ((hmLim_ae_eq ω hmono).mono fun τ hτ _ ↦ congrArg g hτ.symm)
  have hf_aestr (u : ℝ) : AEStronglyMeasurable (fun ω ↦ subspaceSwitchingFactor M b α β u ω) P :=
    (hf_lim_meas u).aestronglyMeasurable.congr (hf_ae_eq u).symm
  have hf_int (u : ℝ) (hu : 0 ≤ u) :
      Integrable (fun ω ↦ subspaceSwitchingFactor M b α β u ω) P :=
    Integrable.of_bound (hf_aestr u) 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (subspaceSwitchingFactor_pos M b α β u ω)]
      exact subspaceSwitchingFactor_le_one M b α β hu ω)
  have hcos_aestr (u : ℝ) :
      AEStronglyMeasurable (fun ω ↦ Real.cos (Real.pi * (M u.toNNReal ω : ℝ)) *
        subspaceSwitchingFactor M b α β u ω) P :=
    (((measurable_of_countable fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ))).comp
      (hM.measurable u.toNNReal)).aestronglyMeasurable).mul (hf_aestr u)
  have hcos_int (u : ℝ) (hu : 0 ≤ u) :
      Integrable (fun ω ↦ Real.cos (Real.pi * (M u.toNNReal ω : ℝ)) *
        subspaceSwitchingFactor M b α β u ω) P :=
    Integrable.of_bound (hcos_aestr u) 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (subspaceSwitchingFactor_pos M b α β u ω)]
      exact (mul_le_mul (Real.abs_cos_le_one _) (subspaceSwitchingFactor_le_one M b α β hu ω)
        (subspaceSwitchingFactor_pos M b α β u ω).le zero_le_one).trans_eq (one_mul 1))
  -- Joint measurability of `A_lim` and `f_lim` via floor approximation
  have hA_cont (ω : Ω) : Continuous (fun s ↦ A_lim s ω) := by
    refine intervalIntegral.continuous_primitive (fun a b' ↦ ?_) 0
    exact intervalIntegrable_of_bound_real
      ((hgm_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) B
      (fun τ ↦ by simpa [Real.norm_eq_abs] using hg_bdd (mLim (τ, ω))) a b'
  have hA_prod_meas : Measurable (Function.uncurry A_lim) := by
    let approx (k : ℕ) (p : ℝ × Ω) : ℝ :=
      A_lim (((⌊p.1 * ((k : ℝ) + 1)⌋ : ℤ) : ℝ) / ((k : ℝ) + 1)) p.2
    have h_approx_m (k : ℕ) : Measurable (approx k) := by
      intro S hS
      have hpre : approx k ⁻¹' S = ⋃ j : ℤ,
          {s : ℝ | ⌊s * ((k : ℝ) + 1)⌋ = j} ×ˢ
            {ω : Ω | A_lim ((j : ℝ) / ((k : ℝ) + 1)) ω ∈ S} := by
        ext ⟨s, ω⟩; simp [approx]
      rw [hpre]
      refine MeasurableSet.iUnion fun j ↦ ?_
      have hs_m : Measurable (fun s : ℝ ↦ ⌊s * ((k : ℝ) + 1)⌋) :=
        (measurable_id.mul measurable_const).floor
      exact (hs_m (measurableSet_singleton j)).prod (hA_lim_meas _ hS)
    refine measurable_of_tendsto_metrizable' atTop h_approx_m (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ ?_)
    have harg_tend : Tendsto (fun k : ℕ ↦ ((⌊s * ((k : ℝ) + 1)⌋ : ℤ) : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 s) := by
      have h1 : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1)) atTop (𝓝 s) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
        (fun k ↦ ?_) (fun k ↦ ?_)
      · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hk, sub_mul, one_div_mul_cancel hk.ne']
        linarith [Int.lt_floor_add_one (s * ((k : ℝ) + 1))]
      · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hk]
        exact Int.floor_le (s * ((k : ℝ) + 1))
    exact (hA_cont ω).continuousAt.tendsto.comp harg_tend
  have hf_prod_meas : Measurable (Function.uncurry f_lim) :=
    Real.continuous_exp.measurable.comp hA_prod_meas.neg
  have hf_lim_le_one {s : ℝ} (hs : 0 ≤ s) (ω : Ω) : f_lim s ω ≤ 1 := by
    dsimp only [f_lim, A_lim]
    rw [Real.exp_le_one_iff, neg_nonpos]
    refine intervalIntegral.integral_nonneg hs fun τ _ ↦ ?_
    dsimp only [g, μp, μm]
    have hcos_bd := Real.cos_le_one (Real.pi * (mLim (τ, ω) : ℝ))
    have hcos_lb := Real.neg_one_le_cos (Real.pi * (mLim (τ, ω) : ℝ))
    have hval : (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2 +
        (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2 * Real.cos (Real.pi * (mLim (τ, ω) : ℝ)) =
        (1 / 4 : ℝ) * b ^ 2 * (α ^ 2 * (1 + Real.cos (Real.pi * (mLim (τ, ω) : ℝ))) +
          β ^ 2 * (1 - Real.cos (Real.pi * (mLim (τ, ω) : ℝ)))) := by ring
    rw [hval]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg b))
      (add_nonneg (mul_nonneg (sq_nonneg α) (by linarith))
        (mul_nonneg (sq_nonneg β) (by linarith)))
  have hf_lim_pos (s : ℝ) (ω : Ω) : 0 < f_lim s ω := Real.exp_pos _
  -- Step 3: First integral equation for J
  have hJ_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → J t = 1 - ∫ s in (0 : ℝ)..t, (μp * J s + μm * K s) := by
    intro t ht
    have hpath : ∀ᵐ ω ∂P, subspaceSwitchingFactor M b α β t ω - 1 =
        -∫ s in (0 : ℝ)..t, g (mLim (s, ω)) * f_lim s ω := by
      filter_upwards [hM.ae_monotone] with ω hmono
      have hm_real : Monotone (fun τ : ℝ ↦ M τ.toNNReal ω) :=
        fun x y hxy ↦ hmono (Real.toNNReal_mono hxy)
      have hleft := subspaceSwitchingFactor_eq_exp_neg_integral b α β (t := t) hmono
      have hpath_exp := pathwise_exp_integral_sub_one hm_real g hg_bdd ht
      rw [← hleft] at hpath_exp
      rw [hpath_exp]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hmLim_ae_eq ω hmono] with s hs _
      have hs_eq : Real.exp (-∫ τ in (0 : ℝ)..s, g (M τ.toNNReal ω)) = f_lim s ω := by
        dsimp only [f_lim, A_lim]
        congr 2
        exact intervalIntegral.integral_congr_ae
          ((hmLim_ae_eq ω hmono).mono fun τ hτ _ ↦ congrArg g hτ.symm)
      rw [hs, hs_eq]
    have h1 : (∫ ω, subspaceSwitchingFactor M b α β t ω ∂P) - 1 =
        ∫ ω, (subspaceSwitchingFactor M b α β t ω - 1) ∂P := by
      rw [integral_sub (hf_int t ht) (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, mul_one]
    have hint_J_1 : J t - 1 =
        -∫ ω, (∫ s in Ioc 0 t, g (mLim (s, ω)) * f_lim s ω) ∂P := by
      change (∫ ω, subspaceSwitchingFactor M b α β t ω ∂P) - 1 = _
      rw [h1, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hpath] with ω hω
      have h_int_eq : (∫ s in (0 : ℝ)..t, g (mLim (s, ω)) * f_lim s ω) =
          ∫ s in Ioc 0 t, g (mLim (s, ω)) * f_lim s ω :=
        intervalIntegral.integral_of_le ht
      rw [hω, h_int_eq]
    have hprod_int : Integrable (fun p : ℝ × Ω ↦ g (mLim p) * f_lim p.1 p.2)
        ((volume.restrict (Ioc 0 t)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound (hgm_meas.mul hf_prod_meas).aestronglyMeasurable B ?_
      rw [Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × Ω ↦ ‖g (mLim x) * f_lim x.1 x.2‖ ≤ B)
        (measurableSet_le (hgm_meas.mul hf_prod_meas).norm measurable_const)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine .of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_lim_pos s ω)]
      exact (mul_le_mul (hg_bdd (mLim (s, ω))) (hf_lim_le_one hs.1.le ω)
        (hf_lim_pos s ω).le (abs_nonneg μp |>.trans (le_add_of_nonneg_right (abs_nonneg μm)))
        ).trans_eq (mul_one B)
    have hfubini : ∫ ω, (∫ s in Ioc 0 t, g (mLim (s, ω)) * f_lim s ω) ∂P =
        ∫ s in Ioc 0 t, (∫ ω, g (mLim (s, ω)) * f_lim s ω ∂P) :=
      (integral_integral_swap hprod_int).symm
    have hslice (s : ℝ) (hs : 0 ≤ s) :
        ∫ ω, g (mLim (s, ω)) * f_lim s ω ∂P = μp * J s + μm * K s := by
      have hcongr_s : (fun ω ↦ g (mLim (s, ω)) * f_lim s ω) =ᵐ[P]
          (fun ω ↦ μp * subspaceSwitchingFactor M b α β s ω +
            μm * (Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
              subspaceSwitchingFactor M b α β s ω)) := by
        filter_upwards [hmLim_slice s, hf_ae_eq s] with ω hm_ω hf_ω
        rw [hm_ω, ← hf_ω]
        dsimp only [g]
        ring
      rw [integral_congr_ae hcongr_s, integral_add ((hf_int s hs).const_mul μp)
          ((hcos_int s hs).const_mul μm), integral_const_mul, integral_const_mul]
      rfl
    have hcongr_Ioc : ∫ s in Ioc 0 t, (∫ ω, g (mLim (s, ω)) * f_lim s ω ∂P) =
        ∫ s in (0 : ℝ)..t, (μp * J s + μm * K s) := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hslice s hs.1.le
    rw [hfubini, hcongr_Ioc] at hint_J_1
    linarith
  -- Step 4: Second integral equation for K using independent increments of M
  have hK_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → K t = Real.exp (-2 * (r : ℝ) * t) *
      (1 - ∫ s in (0 : ℝ)..t, Real.exp (2 * (r : ℝ) * s) * (μp * K s + μm * J s)) := by
    intro t ht
    let c_t : Ω → ℝ := fun ω ↦ Real.cos (Real.pi * (M t.toNNReal ω : ℝ))
    have hc_t_meas : Measurable c_t :=
      (measurable_of_countable fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ))).comp (hM.measurable _)
    have hc_t_bd (ω : Ω) : |c_t ω| ≤ 1 := Real.abs_cos_le_one _
    have hc_t_int : ∫ ω, c_t ω ∂P = Real.exp (-2 * (r : ℝ) * t) := by
      have hcos := hM.integral_cos_pi_mul t.toNNReal
      simpa only [c_t, Real.coe_toNNReal t ht] using hcos
    have hpath : ∀ᵐ ω ∂P,
        c_t ω * subspaceSwitchingFactor M b α β t ω - c_t ω =
          -∫ s in (0 : ℝ)..t, c_t ω * (g (mLim (s, ω)) * f_lim s ω) := by
      filter_upwards [hM.ae_monotone] with ω hmono
      have hm_real : Monotone (fun τ : ℝ ↦ M τ.toNNReal ω) :=
        fun x y hxy ↦ hmono (Real.toNNReal_mono hxy)
      have hleft := subspaceSwitchingFactor_eq_exp_neg_integral b α β (t := t) hmono
      have hpath_exp := pathwise_exp_integral_sub_one hm_real g hg_bdd ht
      rw [← hleft] at hpath_exp
      have hcongr_in : ∫ s in (0 : ℝ)..t, g (M s.toNNReal ω) *
          Real.exp (-∫ τ in (0 : ℝ)..s, g (M τ.toNNReal ω)) =
          ∫ s in (0 : ℝ)..t, g (mLim (s, ω)) * f_lim s ω := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hmLim_ae_eq ω hmono] with s hs _
        have hs_eq : Real.exp (-∫ τ in (0 : ℝ)..s, g (M τ.toNNReal ω)) = f_lim s ω := by
          dsimp only [f_lim, A_lim]
          congr 2
          exact intervalIntegral.integral_congr_ae
            ((hmLim_ae_eq ω hmono).mono fun τ hτ _ ↦ congrArg g hτ.symm)
        rw [hs, hs_eq]
      rw [hcongr_in] at hpath_exp
      calc c_t ω * subspaceSwitchingFactor M b α β t ω - c_t ω
          = c_t ω * (subspaceSwitchingFactor M b α β t ω - 1) := by ring
        _ = c_t ω * (-∫ s in (0 : ℝ)..t, g (mLim (s, ω)) * f_lim s ω) := by rw [hpath_exp]
        _ = -(c_t ω * ∫ s in (0 : ℝ)..t, g (mLim (s, ω)) * f_lim s ω) := by ring
        _ = -∫ s in (0 : ℝ)..t, c_t ω * (g (mLim (s, ω)) * f_lim s ω) := by
            rw [intervalIntegral.integral_const_mul]
    have hK_diff : K t - Real.exp (-2 * (r : ℝ) * t) =
        -∫ ω, (∫ s in Ioc 0 t, c_t ω * (g (mLim (s, ω)) * f_lim s ω)) ∂P := by
      have hsub : (∫ ω, c_t ω * subspaceSwitchingFactor M b α β t ω ∂P) - ∫ ω, c_t ω ∂P =
          ∫ ω, (c_t ω * subspaceSwitchingFactor M b α β t ω - c_t ω) ∂P :=
        (integral_sub (hcos_int t ht) (Integrable.of_bound hc_t_meas.aestronglyMeasurable 1
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hc_t_bd ω))).symm
      change (∫ ω, c_t ω * subspaceSwitchingFactor M b α β t ω ∂P) - Real.exp (-2 * (r : ℝ) * t) = _
      rw [← hc_t_int, hsub, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hpath] with ω hω
      have h_int_eq : (∫ s in (0 : ℝ)..t, c_t ω * (g (mLim (s, ω)) * f_lim s ω)) =
          ∫ s in Ioc 0 t, c_t ω * (g (mLim (s, ω)) * f_lim s ω) :=
        intervalIntegral.integral_of_le ht
      rw [hω, h_int_eq]
    let H_prod : ℝ × Ω → ℝ := fun p ↦ c_t p.2 * (g (mLim p) * f_lim p.1 p.2)
    have hH_meas : Measurable H_prod :=
      (hc_t_meas.comp measurable_snd).mul (hgm_meas.mul hf_prod_meas)
    have hH_int : Integrable H_prod ((volume.restrict (Ioc 0 t)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hH_meas.aestronglyMeasurable B ?_
      rw [Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × Ω ↦ ‖H_prod x‖ ≤ B)
        (measurableSet_le hH_meas.norm measurable_const)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine .of_forall fun ω ↦ ?_
      dsimp only [H_prod]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hf_lim_pos s ω)]
      have h1 : |c_t ω| * (|g (mLim (s, ω))| * f_lim s ω) ≤ 1 * (B * 1) :=
        mul_le_mul (hc_t_bd ω)
          (mul_le_mul (hg_bdd (mLim (s, ω))) (hf_lim_le_one hs.1.le ω)
            (hf_lim_pos s ω).le (abs_nonneg μp |>.trans (le_add_of_nonneg_right (abs_nonneg μm))))
          (mul_nonneg (abs_nonneg _) (hf_lim_pos s ω).le) zero_le_one
      linarith
    have hfubiniK : ∫ ω, (∫ s in Ioc 0 t, c_t ω * (g (mLim (s, ω)) * f_lim s ω)) ∂P =
        ∫ s in Ioc 0 t, (∫ ω, c_t ω * (g (mLim (s, ω)) * f_lim s ω) ∂P) :=
      (integral_integral_swap hH_int).symm
    have hsliceK : ∀ s ∈ Ioc 0 t,
        ∫ ω, c_t ω * (g (mLim (s, ω)) * f_lim s ω) ∂P =
          Real.exp (-2 * (r : ℝ) * (t - s)) * (μp * K s + μm * J s) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hst : s ≤ t := hs.2
      have hst_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_mono hst
      let inc (ω : Ω) : ℕ := M t.toNNReal ω - M s.toNNReal ω
      let c_inc (ω : Ω) : ℝ := Real.cos (Real.pi * (inc ω : ℝ))
      have hcos_split : ∀ᵐ ω ∂P,
          c_t ω = c_inc ω * Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) := by
        filter_upwards [hM.ae_monotone] with ω hmono
        have hle := hmono hst_nn
        have hadd : (M t.toNNReal ω : ℝ) = (inc ω : ℝ) + (M s.toNNReal ω : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hle).symm
        dsimp only [c_t, c_inc]
        rw [hadd, mul_add, Real.cos_add]
        have hsin : Real.sin (Real.pi * (M s.toNNReal ω : ℝ)) = 0 := by
          rw [mul_comm, Real.sin_nat_mul_pi]
        rw [hsin, mul_zero, sub_zero]
      let mLim_s : ℝ × Ω → ℕ := fun p ↦
        limUnder atTop (fun k : ℕ ↦ M (dyadicLeftTime k (min p.1 s)) p.2)
      let A_past (ω : Ω) : ℝ := ∫ τ in (0 : ℝ)..s, g (mLim_s (τ, ω))
      let f_past (ω : Ω) : ℝ := Real.exp (-A_past ω)
      let pastFactor (ω : Ω) : ℝ :=
        Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) * (g (M s.toNNReal ω) * f_past ω)
      obtain ⟨hind_inc, hpast_amb_meas⟩ :=
        indepFun_pastFactor_helper hM hs0 hst g
      have hf_past_ae : f_past =ᵐ[P] f_lim s := by
        filter_upwards [hM.ae_monotone] with ω hmono
        have hmLim_s_eq (τ : ℝ) (hτ : τ ≤ s) : mLim_s (τ, ω) = mLim (τ, ω) := by
          simp only [mLim_s, mLim, min_eq_left hτ]
        dsimp only [f_past, f_lim, A_past, A_lim]
        congr 2
        rw [intervalIntegral.integral_of_le hs0, intervalIntegral.integral_of_le hs0]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        rw [hmLim_s_eq τ hτ.2]
      have h_integrand_ae :
          (fun ω ↦ c_t ω * (g (mLim (s, ω)) * f_lim s ω)) =ᵐ[P]
            (fun ω ↦ c_inc ω * pastFactor ω) := by
        filter_upwards [hcos_split, hmLim_slice s, hf_past_ae] with ω hcos hm_s hfp
        rw [hcos, hm_s, ← hfp]
        dsimp only [pastFactor]
        ring
      have hc_inc_int : Integrable c_inc P :=
        Integrable.of_bound
          ((measurable_of_countable fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ))).comp
            ((hM.measurable _).sub (hM.measurable _))).aestronglyMeasurable 1
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      have hpast_int : Integrable pastFactor P := by
        have hpast_ae : pastFactor =ᵐ[P] (fun ω ↦
            Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
              (g (M s.toNNReal ω) * subspaceSwitchingFactor M b α β s ω)) := by
          filter_upwards [hf_past_ae, hf_ae_eq s] with ω hfp hfa
          dsimp only [pastFactor]
          rw [hfp, ← hfa]
        exact Integrable.of_bound hpast_amb_meas.aestronglyMeasurable B (hpast_ae.mono fun ω hω ↦ by
          rw [hω, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (subspaceSwitchingFactor_pos M b α β s ω)]
          have hB_nonneg : 0 ≤ B :=
            (abs_nonneg μp).trans (le_add_of_nonneg_right (abs_nonneg μm))
          have hcos_le := Real.abs_cos_le_one (Real.pi * (M s.toNNReal ω : ℝ))
          have hf_pos := (subspaceSwitchingFactor_pos M b α β s ω).le
          have hf_le := subspaceSwitchingFactor_le_one M b α β hs0 ω
          have hg_le := hg_bdd (M s.toNNReal ω)
          calc |Real.cos (Real.pi * (M s.toNNReal ω : ℝ))| *
                (|g (M s.toNNReal ω)| * subspaceSwitchingFactor M b α β s ω)
              ≤ 1 * (B * 1) :=
                  mul_le_mul hcos_le (mul_le_mul hg_le hf_le hf_pos hB_nonneg)
                    (mul_nonneg (abs_nonneg _) hf_pos) zero_le_one
            _ = B := by ring)
      have hc_inc_exp : ∫ ω, c_inc ω ∂P = Real.exp (-2 * (r : ℝ) * (t - s)) := by
        have hlaw := hM.hasLaw_sub hst_nn
        have hcos := integral_cos_pi_mul_of_hasLaw_poissonMeasure hlaw
        have hcoe : ((r * (t.toNNReal - s.toNNReal) : ℝ≥0) : ℝ) = (r : ℝ) * (t - s) := by
          rw [NNReal.coe_mul, NNReal.coe_sub hst_nn, Real.coe_toNNReal t ht,
            Real.coe_toNNReal s hs0]
        simpa only [c_inc, inc, hcoe, mul_assoc] using hcos
      have hpast_exp : ∫ ω, pastFactor ω ∂P = μp * K s + μm * J s := by
        have hcongr_p : pastFactor =ᵐ[P]
            (fun ω ↦ μp * (Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
                subspaceSwitchingFactor M b α β s ω) +
              μm * subspaceSwitchingFactor M b α β s ω) := by
          filter_upwards [hf_past_ae, hf_ae_eq s] with ω hfp hfa
          dsimp only [pastFactor, g]
          rw [hfp, ← hfa]
          have hcos_sq : Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
              Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) = 1 := by
            rw [mul_comm Real.pi, Real.cos_nat_mul_pi]
            have h1 : ((-1 : ℝ) ^ M s.toNNReal ω) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
            simpa only [sq] using h1
          calc Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
                ((μp + μm * Real.cos (Real.pi * (M s.toNNReal ω : ℝ))) *
                  subspaceSwitchingFactor M b α β s ω)
              = μp * (Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
                  subspaceSwitchingFactor M b α β s ω) +
                μm * (Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
                  Real.cos (Real.pi * (M s.toNNReal ω : ℝ))) *
                  subspaceSwitchingFactor M b α β s ω := by ring
            _ = μp * (Real.cos (Real.pi * (M s.toNNReal ω : ℝ)) *
                  subspaceSwitchingFactor M b α β s ω) +
                μm * subspaceSwitchingFactor M b α β s ω := by rw [hcos_sq, mul_one]
        rw [integral_congr_ae hcongr_p, integral_add ((hcos_int s hs0).const_mul μp)
            ((hf_int s hs0).const_mul μm), integral_const_mul, integral_const_mul]
        rfl
      have hmul_int := hind_inc.integral_mul_eq_mul_integral hc_inc_int.aestronglyMeasurable
        hpast_int.aestronglyMeasurable
      change ∫ ω, c_inc ω * pastFactor ω ∂P = _ at hmul_int
      rw [integral_congr_ae h_integrand_ae, hmul_int, hc_inc_exp, hpast_exp]
    have hcongr_IocK : ∫ s in Ioc 0 t, (∫ ω, c_t ω * (g (mLim (s, ω)) * f_lim s ω) ∂P) =
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * (r : ℝ) * (t - s)) * (μp * K s + μm * J s) := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc hsliceK
    rw [hfubiniK, hcongr_IocK] at hK_diff
    have hfactor (s : ℝ) :
        Real.exp (-2 * (r : ℝ) * (t - s)) * (μp * K s + μm * J s) =
          Real.exp (-2 * (r : ℝ) * t) *
            (Real.exp (2 * (r : ℝ) * s) * (μp * K s + μm * J s)) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    have hmul_out :
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * (r : ℝ) * (t - s)) * (μp * K s + μm * J s) =
          Real.exp (-2 * (r : ℝ) * t) *
            ∫ s in (0 : ℝ)..t, Real.exp (2 * (r : ℝ) * s) * (μp * K s + μm * J s) := by
      simp_rw [hfactor]
      exact intervalIntegral.integral_const_mul _ _
    rw [hmul_out] at hK_diff
    linarith
  have hJ_meas : Measurable J := by
    have heq : J = fun s ↦ ∫ ω, f_lim s ω ∂P := funext fun s ↦ integral_congr_ae (hf_ae_eq s)
    rw [heq]
    exact (hf_prod_meas.stronglyMeasurable.integral_prod_right (ν := P)).measurable
  have hK_meas : Measurable K := by
    have heq : K = fun s ↦ ∫ ω, Real.cos (Real.pi * (mLim (s, ω) : ℝ)) * f_lim s ω ∂P :=
      funext fun s ↦ integral_congr_ae (by
        filter_upwards [hmLim_slice s, hf_ae_eq s] with ω hm hf; rw [hm, hf])
    rw [heq]
    have hprod_m : Measurable (fun p : ℝ × Ω ↦
        Real.cos (Real.pi * (mLim p : ℝ)) * f_lim p.1 p.2) :=
      ((measurable_of_countable fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ))).comp hmLim_meas).mul
        hf_prod_meas
    exact (hprod_m.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hJ_bd {s : ℝ} (hs : 0 ≤ s) : |J s| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const 1)
      (.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (subspaceSwitchingFactor_pos M b α β s ω)]
    exact subspaceSwitchingFactor_le_one M b α β hs ω
  have hK_bd {s : ℝ} (hs : 0 ≤ s) : |K s| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const 1)
      (.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (subspaceSwitchingFactor_pos M b α β s ω)]
    exact (mul_le_mul (Real.abs_cos_le_one _) (subspaceSwitchingFactor_le_one M b α β hs ω)
      (subspaceSwitchingFactor_pos M b α β s ω).le zero_le_one).trans_eq (one_mul 1)
  have hlin_bd (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |μp * x + μm * y| ≤ B := by
    have h1 := abs_add_le (μp * x) (μm * y)
    have h2 : |μp * x| ≤ |μp| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μp) hx
    have h3 : |μm * y| ≤ |μm| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μm) hy
    dsimp only [B]; linarith
  have hJ_cont : ContinuousOn J (Ici 0) := by
    let φ : ℝ → ℝ := fun s ↦ μp * J (max s 0) + μm * K (max s 0)
    have hφ_m : Measurable φ :=
      (measurable_const.mul (hJ_meas.comp (measurable_id.max measurable_const))).add
        (measurable_const.mul (hK_meas.comp (measurable_id.max measurable_const)))
    have hφ_int (a b' : ℝ) : IntervalIntegrable φ volume a b' :=
      intervalIntegrable_of_bound_real hφ_m.aestronglyMeasurable B (fun s ↦ by
        simpa only [Real.norm_eq_abs, φ] using
          hlin_bd _ _ (hJ_bd (le_max_right s 0)) (hK_bd (le_max_right s 0))) a b'
    have hc : Continuous (fun t ↦ 1 - ∫ s in (0 : ℝ)..t, φ s) :=
      continuous_const.sub (intervalIntegral.continuous_primitive hφ_int 0)
    refine hc.continuousOn.congr fun t ht ↦ ?_
    rw [hJ_eq ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp only [φ, max_eq_left hs.1]
  have hK_cont : ContinuousOn K (Ici 0) := by
    let ψ : ℝ → ℝ := fun s ↦
      Real.exp (2 * (r : ℝ) * s) * (μp * K (max s 0) + μm * J (max s 0))
    have hψ_m : Measurable ψ :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        ((measurable_const.mul (hK_meas.comp (measurable_id.max measurable_const))).add
          (measurable_const.mul (hJ_meas.comp (measurable_id.max measurable_const))))
    have hψ_int (a b' : ℝ) : IntervalIntegrable ψ volume a b' := by
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict (uIoc a b')) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hψ_m.aestronglyMeasurable
        (Real.exp (2 * (r : ℝ) * max |a| |b'|) * B)
        ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun s hs ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hs_le : s ≤ max |a| |b'| := by
        have hmem : s ∈ uIcc a b' := uIoc_subset_uIcc hs
        rcases le_total a b' with hab | hba
        · rw [uIcc_of_le hab] at hmem
          exact hmem.2.trans ((le_abs_self b').trans (le_max_right _ _))
        · rw [uIcc_of_ge hba] at hmem
          exact hmem.2.trans ((le_abs_self a).trans (le_max_left _ _))
      exact mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le (by positivity)))
        (hlin_bd _ _ (hK_bd (le_max_right s 0)) (hJ_bd (le_max_right s 0)))
        (abs_nonneg _) (Real.exp_pos _).le
    have hc : Continuous (fun t ↦ Real.exp (-2 * (r : ℝ) * t) * (1 - ∫ s in (0 : ℝ)..t, ψ s)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (intervalIntegral.continuous_primitive hψ_int 0))
    refine hc.continuousOn.congr fun t ht ↦ ?_
    rw [hK_eq ht]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp only [ψ, max_eq_left hs.1]
  exact ⟨hJ_cont, hK_cont, fun t ht ↦ hf_int t ht, hJ_eq, hK_eq⟩

/-- Auxiliary cosine-weighted expectation
`K(t) = ∫ ω, cos(π M(t)) * subspaceSwitchingFactor M b α β t ω ∂P` closing the coupled linear
Volterra/ODE system for `subspaceSwitchingRealCharFun`. -/
def subspaceSwitchingAuxK (M : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (b α β : ℝ) (t : ℝ) : ℝ :=
  ∫ ω, Real.cos (Real.pi * (M t.toNNReal ω : ℝ)) * subspaceSwitchingFactor M b α β t ω ∂P

/-- Unfolding lemma for `subspaceSwitchingAuxK`. -/
theorem subspaceSwitchingAuxK_def (M : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (b α β : ℝ) :
    subspaceSwitchingAuxK M P b α β = fun t ↦
      ∫ ω, Real.cos (Real.pi * (M t.toNNReal ω : ℝ)) * subspaceSwitchingFactor M b α β t ω ∂P :=
  rfl

@[simp, grind =]
theorem subspaceSwitchingAuxK_apply (M : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (b α β : ℝ) (t : ℝ) :
    subspaceSwitchingAuxK M P b α β t =
      ∫ ω, Real.cos (Real.pi * (M t.toNNReal ω : ℝ)) * subspaceSwitchingFactor M b α β t ω ∂P :=
  rfl

/-- **Coupled Volterra integral system** for `(J, K)` on `[0, ∞)` when `M` is a homogeneous Poisson
process of rate `r`. -/
theorem subspaceSwitching_volterra_system (hM : IsHomogeneousPoissonProcess M r P) (b α β : ℝ) :
    let μp : ℝ := (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2
    let μm : ℝ := (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2
    ContinuousOn (subspaceSwitchingRealCharFun M P b α β) (Ici 0) ∧
      ContinuousOn (subspaceSwitchingAuxK M P b α β) (Ici 0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → subspaceSwitchingRealCharFun M P b α β t =
        1 - ∫ s in (0 : ℝ)..t,
          (μp * subspaceSwitchingRealCharFun M P b α β s +
            μm * subspaceSwitchingAuxK M P b α β s)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → subspaceSwitchingAuxK M P b α β t =
        Real.exp (-2 * (r : ℝ) * t) *
          (1 - ∫ s in (0 : ℝ)..t, Real.exp (2 * (r : ℝ) * s) *
            (μp * subspaceSwitchingAuxK M P b α β s +
              μm * subspaceSwitchingRealCharFun M P b α β s))) := by
  obtain ⟨hJc, hKc, _, hJeq, hKeq⟩ := volterra_system_subspaceSwitching hM b α β
  exact ⟨hJc, hKc, hJeq, hKeq⟩

/-- At `t = 0`, `subspaceSwitchingRealCharFun M P b α β 0 = 1` on any probability space. -/
theorem subspaceSwitchingRealCharFun_zero [IsProbabilityMeasure P]
    (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ) :
    subspaceSwitchingRealCharFun M P b α β 0 = 1 := by
  simp [subspaceSwitchingRealCharFun_apply, subspaceSwitchingFactor_apply]

/-- For every `t ≥ 0`, `subspaceSwitchingRealCharFun M P b α β t` is strictly positive when `M` is
a homogeneous Poisson process. -/
theorem subspaceSwitchingRealCharFun_pos (hM : IsHomogeneousPoissonProcess M r P)
    (b α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < subspaceSwitchingRealCharFun M P b α β t := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  obtain ⟨_, _, hf_int, _, _⟩ := volterra_system_subspaceSwitching hM b α β
  have hlow : Real.exp (-(1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2 * t) ≤
      subspaceSwitchingRealCharFun M P b α β t := by
    rw [subspaceSwitchingRealCharFun_apply]
    calc Real.exp (-(1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2 * t)
        = ∫ _, Real.exp (-(1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2 * t) ∂P := by simp
      _ ≤ ∫ ω, subspaceSwitchingFactor M b α β t ω ∂P :=
          integral_mono (integrable_const _) (hf_int ht)
            (exp_lower_le_subspaceSwitchingFactor M b α β ht)
  exact (Real.exp_pos _).trans_le hlow

/-- Coupled first-derivative law `J'(t) = -μp J(t) - μm K(t)` within `Ici 0`. -/
theorem hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici
    (hM : IsHomogeneousPoissonProcess M r P) (b α β : ℝ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let μp : ℝ := (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2
    let μm : ℝ := (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2
    HasDerivWithinAt (subspaceSwitchingRealCharFun M P b α β)
      (-(μp * subspaceSwitchingRealCharFun M P b α β t +
        μm * subspaceSwitchingAuxK M P b α β t)) (Ici 0) t := by
  intro μp μm
  obtain ⟨hJ_c, hK_c, hJ_eq, _⟩ := subspaceSwitching_volterra_system hM b α β
  let φ : ℝ → ℝ := fun s ↦
    μp * subspaceSwitchingRealCharFun M P b α β (max s 0) +
      μm * subspaceSwitchingAuxK M P b α β (max s 0)
  have hmax_maps : MapsTo (fun s : ℝ ↦ max s 0) univ (Ici 0) := fun s _ ↦ le_max_right s 0
  have hφ_cont : Continuous φ :=
    continuousOn_univ.mp <|
      (continuousOn_const.mul (hJ_c.comp (continuous_id.max continuous_const).continuousOn
        hmax_maps)).add
      (continuousOn_const.mul (hK_c.comp (continuous_id.max continuous_const).continuousOn
        hmax_maps))
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - ∫ s in (0 : ℝ)..u, φ s) (-φ t) t := by
    have h0 := (hasDerivAt_const t (1 : ℝ)).sub
      (hφ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    rw [zero_sub] at h0
    exact h0
  have hd_eq : -φ t = -(μp * subspaceSwitchingRealCharFun M P b α β t +
      μm * subspaceSwitchingAuxK M P b α β t) := by
    simp only [φ, max_eq_left (mem_Ici.mp ht)]
  rw [← hd_eq]
  have heq_on : ∀ u ∈ Ici (0 : ℝ), subspaceSwitchingRealCharFun M P b α β u =
      1 - ∫ s in (0 : ℝ)..u, φ s := fun u hu ↦ by
    rw [hJ_eq hu]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hu] at hs
    simp only [φ, max_eq_left hs.1]
    rfl
  exact hd.hasDerivWithinAt.congr (fun u hu ↦ heq_on u hu) (heq_on t ht)

/-- Coupled first-derivative law `K'(t) = -(2r + μp) K(t) - μm J(t)` within `Ici 0`. -/
theorem hasDerivWithinAt_subspaceSwitchingAuxK_Ici
    (hM : IsHomogeneousPoissonProcess M r P) (b α β : ℝ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let μp : ℝ := (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2
    let μm : ℝ := (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2
    HasDerivWithinAt (subspaceSwitchingAuxK M P b α β)
      (-(2 * (r : ℝ) + μp) * subspaceSwitchingAuxK M P b α β t -
        μm * subspaceSwitchingRealCharFun M P b α β t) (Ici 0) t := by
  intro μp μm
  obtain ⟨hJ_c, hK_c, _, hK_eq⟩ := subspaceSwitching_volterra_system hM b α β
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * (r : ℝ) * s) *
    (μp * subspaceSwitchingAuxK M P b α β (max s 0) +
      μm * subspaceSwitchingRealCharFun M P b α β (max s 0))
  have hmax_maps : MapsTo (fun s : ℝ ↦ max s 0) univ (Ici 0) := fun s _ ↦ le_max_right s 0
  have hψ_cont : Continuous ψ :=
    continuousOn_univ.mp <|
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul <|
        (continuousOn_const.mul (hK_c.comp (continuous_id.max continuous_const).continuousOn
          hmax_maps)).add
        (continuousOn_const.mul (hJ_c.comp (continuous_id.max continuous_const).continuousOn
          hmax_maps))
  let G : ℝ → ℝ := fun u ↦ 1 - ∫ s in (0 : ℝ)..u, ψ s
  have hG_d : HasDerivAt G (-ψ t) t := by
    have h0 := (hasDerivAt_const t (1 : ℝ)).sub
      (hψ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    rw [zero_sub] at h0
    exact h0
  have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * (r : ℝ) * u))
      (-2 * (r : ℝ) * Real.exp (-2 * (r : ℝ) * t)) t := by
    have h0 := ((hasDerivAt_id' t).const_mul (-2 * (r : ℝ))).exp
    simpa only [mul_one, mul_comm (Real.exp _)] using h0
  have hprod_d : HasDerivAt (fun u ↦ Real.exp (-2 * (r : ℝ) * u) * G u)
      (-2 * (r : ℝ) * Real.exp (-2 * (r : ℝ) * t) * G t +
        Real.exp (-2 * (r : ℝ) * t) * (-ψ t)) t :=
    hexp_d.mul hG_d
  have heq_on : ∀ ⦃u : ℝ⦄, u ∈ Ici (0 : ℝ) →
      subspaceSwitchingAuxK M P b α β u = Real.exp (-2 * (r : ℝ) * u) * G u := fun u hu ↦ by
    rw [hK_eq hu]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hu] at hs
    simp only [ψ, max_eq_left hs.1]
    rfl
  have hd_val : -2 * (r : ℝ) * Real.exp (-2 * (r : ℝ) * t) * G t +
      Real.exp (-2 * (r : ℝ) * t) * (-ψ t) =
      -(2 * (r : ℝ) + μp) * subspaceSwitchingAuxK M P b α β t -
        μm * subspaceSwitchingRealCharFun M P b α β t := by
    have hGt : Real.exp (-2 * (r : ℝ) * t) * G t = subspaceSwitchingAuxK M P b α β t :=
      (heq_on ht).symm
    have hψt : Real.exp (-2 * (r : ℝ) * t) * ψ t =
        μp * subspaceSwitchingAuxK M P b α β t +
          μm * subspaceSwitchingRealCharFun M P b α β t := by
      dsimp only [ψ]
      rw [max_eq_left (mem_Ici.mp ht), ← mul_assoc, ← Real.exp_add]
      have h0 : -2 * (r : ℝ) * t + 2 * (r : ℝ) * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    calc -2 * (r : ℝ) * Real.exp (-2 * (r : ℝ) * t) * G t +
            Real.exp (-2 * (r : ℝ) * t) * (-ψ t)
        = -2 * (r : ℝ) * (Real.exp (-2 * (r : ℝ) * t) * G t) -
            (Real.exp (-2 * (r : ℝ) * t) * ψ t) := by ring
      _ = -2 * (r : ℝ) * subspaceSwitchingAuxK M P b α β t -
            (μp * subspaceSwitchingAuxK M P b α β t +
              μm * subspaceSwitchingRealCharFun M P b α β t) := by rw [hGt, hψt]
      _ = -(2 * (r : ℝ) + μp) * subspaceSwitchingAuxK M P b α β t -
            μm * subspaceSwitchingRealCharFun M P b α β t := by ring
  rw [← hd_val]
  exact hprod_d.hasDerivWithinAt.congr (fun u hu ↦ heq_on hu) (heq_on ht)

/-- Initial right-derivative `derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0) 0 =
-(1 / 2) * α ^ 2 * b ^ 2` when `M` is a homogeneous Poisson process. -/
theorem derivWithin_subspaceSwitchingRealCharFun_zero
    (hM : IsHomogeneousPoissonProcess M r P) (b α β : ℝ) :
    derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0) 0 =
      -(1 / 2 : ℝ) * α ^ 2 * b ^ 2 := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hd := (hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β h0_mem).derivWithin
    (uniqueDiffOn_Ici 0 0 h0_mem)
  have hK0 : subspaceSwitchingAuxK M P b α β 0 = 1 := by
    obtain ⟨_, _, _, hK_eq⟩ := subspaceSwitching_volterra_system hM b α β
    simpa using hK_eq (le_refl (0 : ℝ))
  rw [hd, subspaceSwitchingRealCharFun_zero, hK0]
  ring

/-- `subspaceSwitchingRealCharFun M P b α β` is smooth (`C^∞`) on `Set.Ici 0`. -/
theorem contDiffOn_subspaceSwitchingRealCharFun
    (hM : IsHomogeneousPoissonProcess M r P) (b α β : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (subspaceSwitchingRealCharFun M P b α β) (Ici 0) := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  obtain ⟨hJ_c, hK_c, _, _⟩ := subspaceSwitching_volterra_system hM b α β
  have hboth : ∀ n : ℕ, ContDiffOn ℝ n (subspaceSwitchingRealCharFun M P b α β) (Ici 0) ∧
      ContDiffOn ℝ n (subspaceSwitchingAuxK M P b α β) (Ici 0) := by
    intro n
    induction n with
    | zero => exact ⟨contDiffOn_zero.mpr hJ_c, contDiffOn_zero.mpr hK_c⟩
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := rfl
      constructor
      · rw [hcast, contDiffOn_succ_iff_derivWithin hu]
        refine ⟨fun s hs ↦ (hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β
            hs).differentiableWithinAt, by simp, ?_⟩
        exact (((contDiffOn_const.mul ih.1).add (contDiffOn_const.mul ih.2)).neg).congr
          fun s hs ↦ (hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hs).derivWithin
            (hu s hs)
      · rw [hcast, contDiffOn_succ_iff_derivWithin hu]
        refine ⟨fun s hs ↦ (hasDerivWithinAt_subspaceSwitchingAuxK_Ici hM b α β
            hs).differentiableWithinAt, by simp, ?_⟩
        exact ((contDiffOn_const.mul ih.2).sub (contDiffOn_const.mul ih.1)).congr
          fun s hs ↦ (hasDerivWithinAt_subspaceSwitchingAuxK_Ici hM b α β hs).derivWithin
            (hu s hs)
  exact contDiffOn_infty.mpr fun n ↦ (hboth n).1

private lemma hasDerivWithinAt_derivWithin_subspaceSwitchingRealCharFun_Ici
    (hM : IsHomogeneousPoissonProcess M r P) (b α β : ℝ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0))
      (-(1 / 2 : ℝ) * (4 * (r : ℝ) + (α ^ 2 + β ^ 2) * b ^ 2) *
          derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0) t -
        (1 / 2 : ℝ) * ((r : ℝ) * α ^ 2 + (1 / 2 : ℝ) * α ^ 2 * β ^ 2 * b ^ 2 +
          (r : ℝ) * β ^ 2) * b ^ 2 * subspaceSwitchingRealCharFun M P b α β t)
      (Ici 0) t := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  let μp : ℝ := (1 / 4 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2
  let μm : ℝ := (1 / 4 : ℝ) * (α ^ 2 - β ^ 2) * b ^ 2
  have hdJ : ∀ s ∈ Ici (0 : ℝ), derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0) s =
      -(μp * subspaceSwitchingRealCharFun M P b α β s +
        μm * subspaceSwitchingAuxK M P b α β s) :=
    fun s hs ↦ (hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hs).derivWithin (hu s hs)
  have h1 := ((hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β ht).const_mul μp).add
    ((hasDerivWithinAt_subspaceSwitchingAuxK_Ici hM b α β ht).const_mul μm) |>.neg
  refine (h1.congr (fun s hs ↦ hdJ s hs) (hdJ t ht)).congr_deriv ?_
  rw [hdJ t ht]
  dsimp only [μp, μm]
  ring

/-- **Repaired Theorem 3 (`\label{th3}`, `\label{2022}`) on `Ici 0`**: when `M` is a homogeneous
Poisson process of rate `r`, `J(t) = subspaceSwitchingRealCharFun M P b α β t` satisfies the
second-order linear homogeneous ODE
`J''(t) + (1/2)(4r + (α² + β²) b²) J'(t) + (1/2)(r α² + (1/2) α² β² b² + r β²) b² J(t) = 0`
within `Ici 0` for all `t ≥ 0`. -/
theorem subspaceSwitchingRealCharFun_ode_Ici (hM : IsHomogeneousPoissonProcess M r P)
    (b α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0)) (Ici 0) t +
      (1 / 2 : ℝ) * (4 * (r : ℝ) + (α ^ 2 + β ^ 2) * b ^ 2) *
        derivWithin (subspaceSwitchingRealCharFun M P b α β) (Ici 0) t +
      (1 / 2 : ℝ) * ((r : ℝ) * α ^ 2 + (1 / 2 : ℝ) * α ^ 2 * β ^ 2 * b ^ 2 +
        (r : ℝ) * β ^ 2) * b ^ 2 * subspaceSwitchingRealCharFun M P b α β t = 0 := by
  rw [(hasDerivWithinAt_derivWithin_subspaceSwitchingRealCharFun_Ici hM b α β ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)]
  ring

/-- **Repaired Theorem 3 (`\label{th3}`, `\label{2022}`) on `(0, ∞)`** with two-sided `deriv`:
for all `t > 0`, `J(t) = subspaceSwitchingRealCharFun M P b α β t` satisfies
`J''(t) + (1/2)(4r + (α² + β²) b²) J'(t) + (1/2)(r α² + (1/2) α² β² b² + r β²) b² J(t) = 0`. -/
theorem subspaceSwitchingRealCharFun_ode_Ioi (hM : IsHomogeneousPoissonProcess M r P)
    (b α β : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (subspaceSwitchingRealCharFun M P b α β)) t +
      (1 / 2 : ℝ) * (4 * (r : ℝ) + (α ^ 2 + β ^ 2) * b ^ 2) *
        deriv (subspaceSwitchingRealCharFun M P b α β) t +
      (1 / 2 : ℝ) * ((r : ℝ) * α ^ 2 + (1 / 2 : ℝ) * α ^ 2 * β ^ 2 * b ^ 2 +
        (r : ℝ) * β ^ 2) * b ^ 2 * subspaceSwitchingRealCharFun M P b α β t = 0 := by
  let J := subspaceSwitchingRealCharFun M P b α β
  have hd1_eq : ∀ ⦃s : ℝ⦄, 0 < s → deriv J s = derivWithin J (Ici 0) s := fun s hs ↦ by
    rw [((hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hs.le).hasDerivAt
      (Ici_mem_nhds hs)).deriv,
      (hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM b α β hs.le).derivWithin
        (uniqueDiffOn_Ici 0 s hs.le)]
  have hfeq : deriv J =ᶠ[𝓝 t] derivWithin J (Ici 0) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hd1_eq hs
  have hd2 := ((hasDerivWithinAt_derivWithin_subspaceSwitchingRealCharFun_Ici hM b α β
    ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq hfeq
  rw [hd2.deriv, hd1_eq ht]
  ring

end FixedPoissonODE

/-- **Complex-valued Theorem 3 (`\label{th3}`, `\label{2022}`)**: when `(W, M)` is a filtered
Brownian motion independent of a right-continuous homogeneous Poisson process `M` (measurable with
respect to `ℱ 0`), the genuine joint characteristic function `t ↦ subspaceSwitchingCharFun hW M b α
β t.toNNReal` satisfies the repaired second-order ODE within `Ici 0`. -/
theorem subspaceSwitchingCharFun_ode_Ici {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hM_pois : @IsHomogeneousPoissonProcess Ω mΩ M r P)
    (hM₀ : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (b α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let Jc : ℝ → ℂ := fun s ↦ subspaceSwitchingCharFun hW M b α β s.toNNReal
    derivWithin (derivWithin Jc (Ici 0)) (Ici 0) t +
      ((1 / 2 : ℂ) * (4 * (r : ℂ) + ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) * (b : ℂ) ^ 2)) *
        derivWithin Jc (Ici 0) t +
      ((1 / 2 : ℂ) * ((r : ℂ) * (α : ℂ) ^ 2 +
        (1 / 2 : ℂ) * (α : ℂ) ^ 2 * (β : ℂ) ^ 2 * (b : ℂ) ^ 2 +
        (r : ℂ) * (β : ℂ) ^ 2) * (b : ℂ) ^ 2) * Jc t = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  intro Jc
  let Jr : ℝ → ℝ := subspaceSwitchingRealCharFun M P b α β
  have hJc_eq : ∀ s ∈ Ici (0 : ℝ), Jc s = (Jr s : ℂ) := fun s hs ↦ by
    dsimp only [Jc, Jr]
    rw [subspaceSwitchingCharFun_eq_real hW hc hM₀ b α β s.toNNReal, Real.coe_toNNReal s hs]
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hd1 : ∀ s ∈ Ici (0 : ℝ), derivWithin Jc (Ici 0) s = ((derivWithin Jr (Ici 0) s : ℝ) : ℂ) :=
    fun s hs ↦ by
      have hd_r := hasDerivWithinAt_subspaceSwitchingRealCharFun_Ici hM_pois b α β hs
      have hd_c : HasDerivWithinAt Jc ((derivWithin Jr (Ici 0) s : ℝ) : ℂ) (Ici 0) s := by
        rw [hd_r.derivWithin (hu s hs)]
        exact hd_r.ofReal_comp.congr (fun u hu' ↦ hJc_eq u hu') (hJc_eq s hs)
      exact hd_c.derivWithin (hu s hs)
  have hd2 : derivWithin (derivWithin Jc (Ici 0)) (Ici 0) t =
      ((derivWithin (derivWithin Jr (Ici 0)) (Ici 0) t : ℝ) : ℂ) := by
    have hd2_r := hasDerivWithinAt_derivWithin_subspaceSwitchingRealCharFun_Ici hM_pois b α β ht
    have hd2_c : HasDerivWithinAt (derivWithin Jc (Ici 0))
        ((derivWithin (derivWithin Jr (Ici 0)) (Ici 0) t : ℝ) : ℂ) (Ici 0) t := by
      rw [hd2_r.derivWithin (hu t ht)]
      exact hd2_r.ofReal_comp.congr (fun s hs ↦ hd1 s hs) (hd1 t ht)
    exact hd2_c.derivWithin (hu t ht)
  rw [hd2, hd1 t ht, hJc_eq t ht]
  have hode := subspaceSwitchingRealCharFun_ode_Ici hM_pois b α β ht
  have hode_c : ((derivWithin (derivWithin Jr (Ici 0)) (Ici 0) t +
      (1 / 2 : ℝ) * (4 * (r : ℝ) + (α ^ 2 + β ^ 2) * b ^ 2) *
        derivWithin Jr (Ici 0) t +
      (1 / 2 : ℝ) * ((r : ℝ) * α ^ 2 + (1 / 2 : ℝ) * α ^ 2 * β ^ 2 * b ^ 2 +
        (r : ℝ) * β ^ 2) * b ^ 2 * Jr t : ℝ) : ℂ) = 0 := by
    dsimp only [Jr]
    rw [hode, Complex.ofReal_zero]
  push_cast at hode_c
  linear_combination hode_c

/-- **Source Erratum 2 witness (`\label{2022}`, line 535)**: at strictly positive parameters
`r = 1, b = 1, α = 1, β = 2, t = 1` on a concrete Poisson probability space, the left-hand side of
Equation `(2022)` as literally printed in the paper (with the extra factor `β ^ 2` on the
zeroth-order term) is strictly positive and therefore nonzero. -/
theorem erratum2_subspaceSwitching_paper_ode_ne_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (M : ℝ≥0 → Ω → ℕ),
      @IsHomogeneousPoissonProcess Ω mΩ M 1 P ∧
      (let J := @subspaceSwitchingRealCharFun Ω mΩ M P 1 1 2
       derivWithin (derivWithin J (Ici 0)) (Ici 0) 1 +
         (1 / 2 : ℝ) * (4 * (1 : ℝ) + ((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) * (1 : ℝ) ^ 2) *
           derivWithin J (Ici 0) 1 +
         (1 / 2 : ℝ) * ((1 : ℝ) * (1 : ℝ) ^ 2 +
           (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 +
           (1 : ℝ) * (2 : ℝ) ^ 2) * (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * J 1 ≠ 0) := by
  obtain ⟨Ω, mΩ, P, _, M, _, hM, _⟩ := exists_homogeneousPoissonProcess_model 1
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨Ω, mΩ, P, M, hM, ?_⟩
  intro J
  have htrue := subspaceSwitchingRealCharFun_ode_Ici hM 1 1 2 (by norm_num : (0 : ℝ) ≤ 1)
  have hpos : 0 < J 1 := subspaceSwitchingRealCharFun_pos hM 1 1 2 (by norm_num : (0 : ℝ) ≤ 1)
  push_cast at htrue
  change derivWithin (derivWithin J (Ici 0)) (Ici 0) 1 +
    (1 / 2 : ℝ) * (4 * 1 + (1 ^ 2 + 2 ^ 2) * 1 ^ 2) * derivWithin J (Ici 0) 1 +
    (1 / 2 : ℝ) * (1 * 1 ^ 2 + (1 / 2 : ℝ) * 1 ^ 2 * 2 ^ 2 * 1 ^ 2 + 1 * 2 ^ 2) * 1 ^ 2 * J 1 = 0
    at htrue
  linarith

end SubspaceSwitchingODE

end Papers.arxiv_2402_02493

end
end

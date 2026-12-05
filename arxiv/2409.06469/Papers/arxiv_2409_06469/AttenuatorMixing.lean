module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.AttenuatorBasics

import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Strong Continuity, Attenuator Semigroup, and Exponential Mixing Bounds

This module proves the strong continuity of the bosonic quantum limited attenuator channel
`η ↦ Φ_η` on the closed unit disk `‖η‖ ≤ 1`, the explicit mixing error bound
`‖Φ_η(ρ) - P(ρ)‖₁ ≤ 4 ‖η‖ Tr((N + 1) ρ)` for positive trace-class operators, the construction of
the strongly continuous attenuator contraction semigroup `(e^{t K_att})_{t ≥ 0}`, and exponential
strong power convergence and strong mixing (with lack of uniform power convergence and uniform
mixing), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_06469.continuousOn_attenuatorChannel`: strong continuity of
  `η ↦ attenuatorChannel b η x` on the closed unit disk `Metric.closedBall (0 : ℂ) 1`.
- `Papers.arxiv_2409_06469.enorm_attenuatorChannel_sub_vacuumProj_le` and
  `Papers.arxiv_2409_06469.norm_attenuatorChannel_sub_vacuumProj_le`: quantitative mixing bounds
  `4 ‖η‖ Tr((N + 1) ρ)` in `ℝ≥0∞` and `ℝ` for positive trace-class operators `ρ`.
- `Papers.arxiv_2409_06469.attenuatorSemigroup`,
  `Papers.arxiv_2409_06469.isComplexLinear_attenuatorSemigroup`,
  `Papers.arxiv_2409_06469.isTraceClassCPTP_attenuatorSemigroup`: the strongly continuous
  complex-linear attenuator `C₀`-semigroup of CPTP channels `e^{t K_att} = Φ_{e^{-t}}`.
- `Papers.arxiv_2409_06469.isStronglyPowerConvergentTo_attenuatorChannel`,
  `Papers.arxiv_2409_06469.not_isUniformlyPowerConvergentTo_attenuatorChannel`,
  `Papers.arxiv_2409_06469.isStronglyMixingTo_attenuatorSemigroup`,
  `Papers.arxiv_2409_06469.not_isUniformlyMixingTo_attenuatorSemigroup`: strong (but not
  uniform) power convergence and strong mixing towards `vacuumProj b`.
- `Papers.arxiv_2409_06469.powerSpeed_attenuatorChannel_le` and
  `Papers.arxiv_2409_06469.mixingSpeed_attenuatorSemigroup_le`: exponential decay bounds on
  `powerSpeed` and `mixingSpeed` for positive trace-class operators with finite particle number.

## Source correspondence

- `Zeno_Intro_Mainresults.tex` (, `\eqref{eq:AttMixExMain}`):
  `attenuatorSemigroup`, `isStronglyPowerConvergentTo_attenuatorChannel`,
  `isStronglyMixingTo_attenuatorSemigroup`,
  `not_isUniformlyPowerConvergentTo_attenuatorChannel`,
  `not_isUniformlyMixingTo_attenuatorSemigroup`.
- `General_Bino_Formel_and_Application.tex` (,
  `\eqref{eq:AttMixingBound}`, `\eqref{eq:AttSemigroupDef}`, `\eqref{eq:AttStrongPowerConv1}`,
  `\eqref{eq:AttStrongMixing}`, `\eqref{eq:AttStrongMixingBound}`):
  `continuousOn_attenuatorChannel`, `enorm_attenuatorChannel_sub_vacuumProj_le`,
  `norm_attenuatorChannel_sub_vacuumProj_le`, `attenuatorSemigroup`,
  `powerSpeed_attenuatorChannel_le`, `mixingSpeed_attenuatorSemigroup_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Set TauCeti.Semigroups Topology
open PaperLib.OperatorIdeal
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2409_06469

universe u

section AttenuatorMixing

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Complete

variable [CompleteSpace H]

/-! ### Section 1: Strong continuity of the attenuator channel on the closed unit disk -/

omit [CompleteSpace H] in
private lemma continuousOn_attenuatorKraus_basis (b : HilbertBasis ℕ ℂ H) (l m : ℕ) :
    ContinuousOn (fun η : ℂ ↦ attenuatorKraus b η l (b m)) (Metric.closedBall (0 : ℂ) 1) := by
  by_cases hlm : l ≤ m
  · let g : ℂ → H := fun η ↦
      ((Real.sqrt ((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ (m - l)) • b (m - l)
    have hg_cont : Continuous g := by
      have hreal : Continuous fun η : ℂ ↦
          Real.sqrt ((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l) :=
        Real.continuous_sqrt.comp
          (continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).pow l))
      exact ((Complex.continuous_ofReal.comp hreal).mul (continuous_pow (m - l))).smul
        continuous_const
    refine hg_cont.continuousOn.congr fun η hη ↦ ?_
    have hη1 : ‖η‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hη
    rw [attenuatorKraus_basis b hη1 l m, ite_eq_left_iff.mpr fun h ↦ (h hlm).elim]
  · have hzero : (fun η : ℂ ↦ attenuatorKraus b η l (b m)) = fun _ ↦ 0 :=
      funext fun η ↦ attenuatorKraus_basis_eq_zero_of_lt b η (Nat.lt_of_not_ge hlm)
    rw [hzero]
    exact continuousOn_const

omit [CompleteSpace H] in
private lemma continuousOn_traceClassRankOne {α : Type*} [TopologicalSpace α]
    [CompleteSpace H] {s : Set α} {u v : α → H} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun a ↦ traceClassRankOne (u a) (v a)) s := by
  intro a ha
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hεu : 0 < ε / (2 * (‖v a‖ + 1)) := by positivity
  have hεv : 0 < ε / (2 * (‖u a‖ + 1)) := by positivity
  have hu_ev : ∀ᶠ y in 𝓝[s] a, dist (u y) (u a) < ε / (2 * (‖v a‖ + 1)) :=
    Metric.tendsto_nhds.1 (hu a ha) _ hεu
  have hv_ev : ∀ᶠ y in 𝓝[s] a, dist (v y) (v a) < min 1 (ε / (2 * (‖u a‖ + 1))) :=
    Metric.tendsto_nhds.1 (hv a ha) _ (lt_min zero_lt_one hεv)
  refine (hu_ev.and hv_ev).mono fun y ⟨hdu, hdv⟩ ↦ ?_
  rw [dist_eq_norm] at hdu hdv ⊢
  have hvy_le : ‖v y‖ ≤ ‖v a‖ + 1 := by
    calc ‖v y‖ = ‖v a + (v y - v a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v a‖ + ‖v y - v a‖ := norm_add_le _ _
      _ ≤ ‖v a‖ + 1 := add_le_add le_rfl (le_of_lt (lt_of_lt_of_le hdv (min_le_left _ _)))
  have h1 : ‖u y - u a‖ * ‖v y‖ < ε / 2 := by
    calc ‖u y - u a‖ * ‖v y‖ ≤ ‖u y - u a‖ * (‖v a‖ + 1) :=
          mul_le_mul_of_nonneg_left hvy_le (norm_nonneg _)
      _ < (ε / (2 * (‖v a‖ + 1))) * (‖v a‖ + 1) :=
          mul_lt_mul_of_pos_right hdu (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : ‖u a‖ * ‖v y - v a‖ < ε / 2 := by
    calc ‖u a‖ * ‖v y - v a‖ ≤ (‖u a‖ + 1) * ‖v y - v a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖u a‖ + 1) * (ε / (2 * (‖u a‖ + 1))) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hdv (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp
  exact lt_of_le_of_lt (norm_traceClassRankOne_sub_le (u y) (v y) (u a) (v a)) (by linarith)

private lemma unitaryConjCLM_attenuatorKraus_basis_eq (b : HilbertBasis ℕ ℂ H) (η : ℂ) (l m n : ℕ) :
    unitaryConjCLM (attenuatorKraus b η l) (traceClassRankOne (b m) (b n)) =
      traceClassRankOne (attenuatorKraus b η l (b m)) (attenuatorKraus b η l (b n)) := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext v
  simp [toContinuousLinearMap_unitaryConjCLM,
    toContinuousLinearMap_traceClassRankOne, rankOne_apply,
    ContinuousLinearMap.adjoint_inner_right]

private lemma attenuatorChannel_basis_rankOne (b : HilbertBasis ℕ ℂ H) (η : ℂ) (m n : ℕ) :
    attenuatorChannel b η (traceClassRankOne (b m) (b n)) =
      ∑ l ∈ Finset.range (min m n + 1),
        traceClassRankOne (attenuatorKraus b η l (b m)) (attenuatorKraus b η l (b n)) := by
  have hhas := hasSum_attenuatorKraus b η (traceClassRankOne (b m) (b n))
  simp_rw [unitaryConjCLM_attenuatorKraus_basis_eq] at hhas
  have hzero : ∀ l ∉ Finset.range (min m n + 1),
      traceClassRankOne (attenuatorKraus b η l (b m))
        (attenuatorKraus b η l (b n)) = 0 := by
    intro l hl
    rw [Finset.mem_range, not_lt] at hl
    have hlt : m < l ∨ n < l := by omega
    apply TauCeti.OperatorGauge.Carrier.ext; ext v
    rcases hlt with hm | hn
    · simp [toContinuousLinearMap_traceClassRankOne,
        attenuatorKraus_basis_eq_zero_of_lt b η hm]
    · simp [toContinuousLinearMap_traceClassRankOne,
        attenuatorKraus_basis_eq_zero_of_lt b η hn]
  exact hhas.tsum_eq.symm.trans (tsum_eq_sum hzero)

/-- Strong continuity of `η ↦ Φ_η(x)` on the closed unit disk `‖η‖ ≤ 1` for every trace-class
operator `x : TraceClassEnd H` (Lemma 5.5, first part). -/
theorem continuousOn_attenuatorChannel (b : HilbertBasis ℕ ℂ H) (x : TraceClassEnd H) :
    ContinuousOn (fun η : ℂ ↦ attenuatorChannel b η x) (Metric.closedBall (0 : ℂ) 1) := by
  let S : Submodule ℂ (TraceClassEnd H) := Submodule.span ℂ
    {y : TraceClassEnd H | ∃ m n : ℕ, y = traceClassRankOne (b m) (b n)}
  have hspan : ∀ y ∈ S,
      ContinuousOn (fun η : ℂ ↦ attenuatorChannel b η y) (Metric.closedBall (0 : ℂ) 1) := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦
        ContinuousOn (fun η : ℂ ↦ attenuatorChannel b η y) (Metric.closedBall (0 : ℂ) 1))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, n, rfl⟩
      simp_rw [attenuatorChannel_basis_rankOne]
      have hsum_cont : ∀ s : Finset ℕ, ContinuousOn (fun η : ℂ ↦
          ∑ l ∈ s, traceClassRankOne (attenuatorKraus b η l (b m))
            (attenuatorKraus b η l (b n))) (Metric.closedBall (0 : ℂ) 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert l s hls ih =>
            simp_rw [Finset.sum_insert hls]
            exact (continuousOn_traceClassRankOne (continuousOn_attenuatorKraus_basis b l m)
              (continuousOn_attenuatorKraus_basis b l n)).add ih
      exact hsum_cont _
    · simpa only [map_zero] using continuousOn_const
    · intro u v _ _ hu hv
      simp_rw [map_add]
      exact hu.add hv
    · intro c u _ hu
      simp_rw [map_smul]
      exact hu.const_smul c
  rw [Metric.continuousOn_iff]
  intro η₀ hη₀ ε hε
  obtain ⟨y, hyS, hy_dist⟩ := Metric.mem_closure_iff.1
    ((dense_span_traceClassRankOne_basis b).closure_eq ▸ Set.mem_univ x) (ε / 3) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨δ, hδ, hηy⟩ := (Metric.continuousOn_iff.1 (hspan y hyS) η₀ hη₀) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun η hη hdist ↦ ?_⟩
  have h1 : ‖attenuatorChannel b η x - attenuatorChannel b η y‖ < ε / 3 := by
    rw [← map_sub]
    calc ‖attenuatorChannel b η (x - y)‖
        ≤ 1 * ‖x - y‖ := le_trans ((attenuatorChannel b η).le_opNorm _)
            (mul_le_mul_of_nonneg_right (norm_attenuatorChannel_le_one b η) (norm_nonneg _))
      _ = ‖x - y‖ := one_mul _
      _ < ε / 3 := hy_dist
  have h2 : ‖attenuatorChannel b η y - attenuatorChannel b η₀ y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hηy η hη hdist
  have h3 : ‖attenuatorChannel b η₀ y - attenuatorChannel b η₀ x‖ < ε / 3 := by
    rw [norm_sub_rev, ← map_sub]
    calc ‖attenuatorChannel b η₀ (x - y)‖
        ≤ 1 * ‖x - y‖ := le_trans ((attenuatorChannel b η₀).le_opNorm _)
            (mul_le_mul_of_nonneg_right (norm_attenuatorChannel_le_one b η₀) (norm_nonneg _))
      _ = ‖x - y‖ := one_mul _
      _ < ε / 3 := hy_dist
  rw [dist_eq_norm]
  calc ‖attenuatorChannel b η x - attenuatorChannel b η₀ x‖
      = ‖(attenuatorChannel b η x - attenuatorChannel b η y) +
          ((attenuatorChannel b η y - attenuatorChannel b η₀ y) +
            (attenuatorChannel b η₀ y - attenuatorChannel b η₀ x))‖ := by
          congr 1; abel
    _ ≤ ‖attenuatorChannel b η x - attenuatorChannel b η y‖ +
          (‖attenuatorChannel b η y - attenuatorChannel b η₀ y‖ +
            ‖attenuatorChannel b η₀ y - attenuatorChannel b η₀ x‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

/-! ### Section 2: Quantitative mixing bound for positive trace-class operators -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma one_sub_pow_le_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ l : ℕ, 1 - x ^ l ≤ (l : ℝ) * (1 - x)
  | 0 => by simp
  | l + 1 => by
      have ih := one_sub_pow_le_mul x hx0 hx1 l
      have hpow : x ^ l ≤ 1 := pow_le_one₀ hx0 hx1
      have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
      have hmul : x ^ l * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hpow h1x
      push_cast
      calc 1 - x ^ (l + 1) = (1 - x ^ l) + x ^ l * (1 - x) := by ring
        _ ≤ (l : ℝ) * (1 - x) + 1 * (1 - x) := add_le_add ih hmul
        _ = ((l : ℝ) + 1) * (1 - x) := by ring

private lemma norm_toCLM_le_traceNorm (x : TraceClassEnd H) :
    ‖x.toContinuousLinearMap‖ ≤ ‖x‖ := by
  have hfin : x.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using x.mem_finiteSubmodule
  have h1 : (‖x.toContinuousLinearMap‖ₑ).toReal ≤ x.toContinuousLinearMap.nuclearENorm.toReal :=
    ENNReal.toReal_mono hfin x.toContinuousLinearMap.enorm_le_nuclearENorm
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  simpa using h1

private lemma isSelfAdjoint_rankOne_self (u : H) : IsSelfAdjoint (rankOne ℂ u u) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma attenuator_vacuum_entry_sub_enorm (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    0 ≤ 1 - (⟪b 0, (attenuatorChannel b η ρ).toContinuousLinearMap (b 0)⟫_ℂ).re ∧
      ENNReal.ofReal (1 - (⟪b 0, (attenuatorChannel b η ρ).toContinuousLinearMap (b 0)⟫_ℂ).re) ≤
        ENNReal.ofReal (‖η‖ ^ 2) * particleNumber b ρ := by
  have hρ_pos : IsTraceClassPositive ρ := (isDensityState_iff.1 hρ).1
  have hρ_tr : TauCeti.traceClassTraceCLM ℂ H ρ = 1 := (isDensityState_iff.1 hρ).2
  let σ : TraceClassEnd H := attenuatorChannel b η ρ
  have hσ_ds : IsDensityState σ :=
    (isTraceClassCPTP_attenuatorChannel b hη).map_isDensityState hρ
  have hσ_pos : IsTraceClassPositive σ := (isDensityState_iff.1 hσ_ds).1
  have hσ_nonneg : ∀ ψ : H, 0 ≤ (⟪ψ, σ.toContinuousLinearMap ψ⟫_ℂ).re := fun ψ ↦ by
    have hp := ((isPositive_iff_complex _).1 (isTraceClassPositive_iff.1 hσ_pos) ψ).2
    rw [← inner_conj_symm, Complex.conj_re]; exact hp
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  have hφ_tsum : ⟪b 0, σ.toContinuousLinearMap (b 0)⟫_ℂ =
      ∑' l : ℕ, (((1 - ‖η‖ ^ 2) ^ l : ℝ) : ℂ) * ⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ := by
    let φ : TraceClassEnd H →L[ℂ] ℂ :=
      (innerSL ℂ (b 0)).comp ((ContinuousLinearMap.apply ℂ H (b 0)).comp
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _))
    have hφ (y : TraceClassEnd H) : φ y = ⟪b 0, y.toContinuousLinearMap (b 0)⟫_ℂ := by
      simp [φ]
    rw [← hφ, ← (φ.hasSum (hasSum_attenuatorKraus b η ρ)).tsum_eq]
    refine tsum_congr fun l ↦ ?_
    rw [hφ, toContinuousLinearMap_unitaryConjCLM, comp_apply, comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_attenuatorKraus_basis b hη l 0,
      Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
      inner_smul_left, map_smul, inner_smul_right]
    have hstar : starRingEnd ℂ (Real.sqrt ((1 - ‖η‖ ^ 2) ^ l) : ℂ) *
        (Real.sqrt ((1 - ‖η‖ ^ 2) ^ l) : ℂ) = (((1 - ‖η‖ ^ 2) ^ l : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (pow_nonneg h1η l)]
    rw [← mul_assoc, hstar]
  have hdiag_hasSum : HasSum (fun l : ℕ ↦ ⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ) 1 := by
    have h := ρ.toContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      ρ.mem_finiteSubmodule b
    rw [← TauCeti.traceClassTraceCLM_apply, hρ_tr] at h
    rw [← h]
    exact (ρ.toContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
      ρ.mem_finiteSubmodule b).of_norm.hasSum
  have hdiag_re : HasSum (fun l : ℕ ↦ (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re) 1 := by
    simpa using Complex.reCLM.hasSum hdiag_hasSum
  have hdiag_nonneg (l : ℕ) : 0 ≤ (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re := by
    have hp := ((isPositive_iff_complex _).1 (isTraceClassPositive_iff.1 hρ_pos) (b l)).2
    rw [← inner_conj_symm, Complex.conj_re]; exact hp
  have hσ_hasSum : HasSum (fun l : ℕ ↦ (1 - ‖η‖ ^ 2) ^ l *
      (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re) (⟪b 0, σ.toContinuousLinearMap (b 0)⟫_ℂ).re := by
    have hsum_c : Summable fun l : ℕ ↦ (((1 - ‖η‖ ^ 2) ^ l : ℝ) : ℂ) *
        ⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ := by
      refine .of_norm_bounded hdiag_re.summable fun l ↦ ?_
      have hre_inner : ⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ =
          ((⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re : ℂ) := by
        have hpos := ((isPositive_iff_complex _).1
          (isTraceClassPositive_iff.1 hρ_pos) (b l)).1
        rw [← inner_conj_symm, Complex.conj_re]
        calc starRingEnd ℂ ⟪ρ.toContinuousLinearMap (b l), b l⟫_ℂ
            = starRingEnd ℂ ((⟪ρ.toContinuousLinearMap (b l), b l⟫_ℂ).re : ℂ) := by
                congr 1; exact hpos.symm
          _ = ((⟪ρ.toContinuousLinearMap (b l), b l⟫_ℂ).re : ℂ) := Complex.conj_ofReal _
      have hnorm_in : ‖⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ‖ =
          (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re := by
        conv_lhs => rw [hre_inner]
        rw [Complex.norm_real, Real.norm_of_nonneg (hdiag_nonneg l)]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h1η l), hnorm_in]
      exact mul_le_of_le_one_left (hdiag_nonneg l) (pow_le_one₀ h1η (by nlinarith [norm_nonneg η]))
    have hre := Complex.reCLM.hasSum (hφ_tsum ▸ hsum_c.hasSum)
    refine hre.congr_fun fun l ↦ ?_
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hdiff_hasSum : HasSum (fun l : ℕ ↦ (1 - (1 - ‖η‖ ^ 2) ^ l) *
      (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re)
      (1 - (⟪b 0, σ.toContinuousLinearMap (b 0)⟫_ℂ).re) := by
    refine (hdiag_re.sub hσ_hasSum).congr_fun fun l ↦ by ring
  have hterm_nn (l : ℕ) : 0 ≤ (1 - (1 - ‖η‖ ^ 2) ^ l) *
      (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ h1η (by nlinarith [norm_nonneg η]))) (hdiag_nonneg l)
  refine ⟨tsum_nonneg hterm_nn |>.trans_eq hdiff_hasSum.tsum_eq, ?_⟩
  rw [← hdiff_hasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hterm_nn hdiff_hasSum.summable,
    particleNumber_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l ↦ ?_
  have hpow_le : 1 - (1 - ‖η‖ ^ 2) ^ l ≤ (l : ℝ) * ‖η‖ ^ 2 := by
    simpa [sub_sub_cancel] using
      one_sub_pow_le_mul (1 - ‖η‖ ^ 2) h1η (by nlinarith [norm_nonneg η]) l
  have hreal_le : (1 - (1 - ‖η‖ ^ 2) ^ l) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re ≤
      ‖η‖ ^ 2 * ((l : ℝ) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re) := by
    calc (1 - (1 - ‖η‖ ^ 2) ^ l) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re
        ≤ ((l : ℝ) * ‖η‖ ^ 2) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re :=
          mul_le_mul_of_nonneg_right hpow_le (hdiag_nonneg l)
      _ = ‖η‖ ^ 2 * ((l : ℝ) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re) := by ring
  calc ENNReal.ofReal ((1 - (1 - ‖η‖ ^ 2) ^ l) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re)
      ≤ ENNReal.ofReal (‖η‖ ^ 2 * ((l : ℝ) * (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re)) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (‖η‖ ^ 2) * (ENNReal.ofReal (l : ℝ) *
          ENNReal.ofReal (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (‖η‖ ^ 2) * ((l : ℝ≥0∞) *
          ENNReal.ofReal (⟪b l, ρ.toContinuousLinearMap (b l)⟫_ℂ).re) := by
        rw [ENNReal.ofReal_natCast]

private lemma enorm_attenuatorChannel_sub_vacuumProj_le_of_isDensityState (b : HilbertBasis ℕ ℂ H)
    {η : ℂ} (hη : ‖η‖ ≤ 1) {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    ENNReal.ofReal ‖attenuatorChannel b η ρ - vacuumProj b ρ‖ ≤
      ENNReal.ofReal (4 * ‖η‖) * particleNumberPlusOne b ρ := by
  by_cases hη0 : η = 0
  · subst hη0
    simp
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 hη0
  have hρ_pos : IsTraceClassPositive ρ := (isDensityState_iff.1 hρ).1
  have hρ_tr : TauCeti.traceClassTraceCLM ℂ H ρ = 1 := (isDensityState_iff.1 hρ).2
  let σ : TraceClassEnd H := attenuatorChannel b η ρ
  have hσ_ds : IsDensityState σ :=
    (isTraceClassCPTP_attenuatorChannel b hη).map_isDensityState hρ
  have hσ_pos : IsTraceClassPositive σ := (isDensityState_iff.1 hσ_ds).1
  have hσ_tr : TauCeti.traceClassTraceCLM ℂ H σ = 1 := (isDensityState_iff.1 hσ_ds).2
  have hσ_clm_pos : σ.toContinuousLinearMap.IsPositive :=
    isTraceClassPositive_iff.1 hσ_pos
  have hσ_sa : IsSelfAdjoint σ.toContinuousLinearMap := hσ_clm_pos.isSelfAdjoint
  have hσ_sym : (σ.toContinuousLinearMap : H →ₗ[ℂ] H).IsSymmetric := hσ_clm_pos.isSymmetric
  have hσ_nonneg (ψ : H) : 0 ≤ (⟪ψ, σ.toContinuousLinearMap ψ⟫_ℂ).re := by
    have hp := ((isPositive_iff_complex _).1 hσ_clm_pos ψ).2
    rw [← inner_conj_symm, Complex.conj_re]; exact hp
  let P₀ : H →L[ℂ] H := rankOne ℂ (b 0) (b 0)
  let Q₀ : H →L[ℂ] H := 1 - P₀
  have hP₀_sa : IsSelfAdjoint P₀ := isSelfAdjoint_rankOne_self (b 0)
  have hQ₀_sa : IsSelfAdjoint Q₀ := by
    change ContinuousLinearMap.adjoint (1 - P₀) = 1 - P₀
    rw [map_sub, ContinuousLinearMap.adjoint_one, hP₀_sa.adjoint_eq]
  have hP₀_idem : P₀ ∘L P₀ = P₀ := by
    ext z; simp [P₀, rankOne_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
  have hQ₀_idem : Q₀ ∘L Q₀ = Q₀ := by
    ext z
    simp only [Q₀, comp_apply, _root_.sub_apply, _root_.one_apply_eq_self, map_sub]
    have hP2 : P₀ (P₀ z) = P₀ z := DFunLike.congr_fun hP₀_idem z
    rw [hP2]; abel
  have hP₀_b0 : P₀ (b 0) = b 0 := by
    simp [P₀, rankOne_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
  have hQ₀_b0 : Q₀ (b 0) = 0 := by simp [Q₀, hP₀_b0]
  have hvac_eq : vacuumProj b ρ = vacuumState b := by rw [vacuumProj_apply, hρ_tr, one_smul]
  let Δ : TraceClassEnd H := σ - vacuumState b
  have hPQ : P₀ + Q₀ = 1 := by simp [Q₀]
  have hdecomp : Δ = sandwichCLM P₀ P₀ Δ + sandwichCLM Q₀ Q₀ Δ +
      sandwichCLM P₀ Q₀ Δ + sandwichCLM Q₀ P₀ Δ := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext z
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      toContinuousLinearMap_sandwichCLM, _root_.add_apply, comp_apply]
    have h1 : P₀ (Δ.toContinuousLinearMap (P₀ z)) + Q₀ (Δ.toContinuousLinearMap (P₀ z)) =
        Δ.toContinuousLinearMap (P₀ z) := by rw [← _root_.add_apply, hPQ]; rfl
    have h2 : P₀ (Δ.toContinuousLinearMap (Q₀ z)) + Q₀ (Δ.toContinuousLinearMap (Q₀ z)) =
        Δ.toContinuousLinearMap (Q₀ z) := by rw [← _root_.add_apply, hPQ]; rfl
    have h3 : P₀ z + Q₀ z = z := by rw [← _root_.add_apply, hPQ]; rfl
    calc Δ.toContinuousLinearMap z = Δ.toContinuousLinearMap (P₀ z + Q₀ z) := by rw [h3]
      _ = Δ.toContinuousLinearMap (P₀ z) + Δ.toContinuousLinearMap (Q₀ z) := map_add _ _ _
      _ = _ := by
          conv_lhs => rw [← h1, ← h2]
          abel
  let a : ℝ := (⟪b 0, σ.toContinuousLinearMap (b 0)⟫_ℂ).re
  have ha_re : (a : ℂ) = ⟪b 0, σ.toContinuousLinearMap (b 0)⟫_ℂ := by
    have h := ((isPositive_iff_complex _).1 hσ_clm_pos (b 0)).1
    dsimp only [a]
    rw [← inner_conj_symm, Complex.conj_re]
    calc ((⟪σ.toContinuousLinearMap (b 0), b 0⟫_ℂ).re : ℂ)
        = starRingEnd ℂ ((⟪σ.toContinuousLinearMap (b 0), b 0⟫_ℂ).re : ℂ) :=
            (Complex.conj_ofReal _).symm
      _ = starRingEnd ℂ ⟪σ.toContinuousLinearMap (b 0), b 0⟫_ℂ := by congr 1
  obtain ⟨h1a_nn, h1a_enorm⟩ := attenuator_vacuum_entry_sub_enorm b hη hρ
  change 0 ≤ 1 - a at h1a_nn
  change ENNReal.ofReal (1 - a) ≤ ENNReal.ofReal (‖η‖ ^ 2) * particleNumber b ρ at h1a_enorm
  have ha_nn : 0 ≤ a := hσ_nonneg (b 0)
  have ha_le1 : a ≤ 1 := by linarith
  -- Block 1: P₀ Δ P₀
  have hblk1 : ‖sandwichCLM P₀ P₀ Δ‖ ≤ 1 - a := by
    have heq : sandwichCLM P₀ P₀ Δ = ((a - 1 : ℝ) : ℂ) • vacuumState b := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext z
      rw [toContinuousLinearMap_sandwichCLM,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, vacuumState_def,
        toContinuousLinearMap_traceClassRankOne, comp_apply, comp_apply,
        _root_.smul_apply]
      have hP0z : P₀ z = ⟪b 0, z⟫_ℂ • b 0 := rfl
      have hΔb0 : Δ.toContinuousLinearMap (b 0) =
          σ.toContinuousLinearMap (b 0) - b 0 := by
        simp [Δ, vacuumState_def, toContinuousLinearMap_traceClassRankOne, rankOne_apply,
          b.orthonormal.1 0]
      have hPΔ : P₀ (Δ.toContinuousLinearMap (b 0)) = ((a - 1 : ℝ) : ℂ) • b 0 := by
        rw [hΔb0]
        change ⟪b 0, σ.toContinuousLinearMap (b 0) - b 0⟫_ℂ • b 0 = _
        rw [inner_sub_right, ← ha_re, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 0]
        simp [Complex.ofReal_sub]
      rw [hP0z, map_smul, map_smul, hPΔ, smul_smul, smul_smul, mul_comm]
    rw [heq, norm_smul, norm_vacuumState, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg h1a_nn]
  -- Block 2: Q₀ Δ Q₀ = unitaryConjCLM Q₀ σ
  have hQ₀_blk : sandwichCLM Q₀ Q₀ Δ = unitaryConjCLM Q₀ σ := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext z
    rw [toContinuousLinearMap_sandwichCLM, toContinuousLinearMap_unitaryConjCLM,
      hQ₀_sa.adjoint_eq, comp_apply, comp_apply, comp_apply, comp_apply]
    simp only [Δ, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, _root_.sub_apply,
      map_sub]
    have hvac0 : Q₀ ((vacuumState b).toContinuousLinearMap (Q₀ z)) = 0 := by
      simp [vacuumState_def, toContinuousLinearMap_traceClassRankOne, rankOne_apply, hQ₀_b0]
    rw [hvac0, sub_zero]
  have hblk2_pos : IsTraceClassPositive (unitaryConjCLM Q₀ σ) :=
    (isTraceClassCP_unitaryConjCLM Q₀).map_isTraceClassPositive hσ_pos
  have hblk2_norm : ‖sandwichCLM Q₀ Q₀ Δ‖ = 1 - a := by
    rw [hQ₀_blk, hblk2_pos.norm_eq_re_traceClassTraceCLM, unitaryConjCLM_def,
      hQ₀_sa.adjoint_eq, traceClassTraceCLM_sandwichCLM, hQ₀_idem,
      show mulLeftCLM Q₀ σ = σ - mulLeftCLM P₀ σ by
        apply TauCeti.OperatorGauge.Carrier.ext; ext z
        simp [Q₀, toContinuousLinearMap_mulLeftCLM],
      map_sub, hσ_tr]
    have htr_P₀ : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM P₀ σ) = (a : ℂ) := by
      have heq_rk : mulLeftCLM P₀ σ =
          traceClassRankOne (b 0) (σ.toContinuousLinearMap (b 0)) := by
        apply TauCeti.OperatorGauge.Carrier.ext; ext z
        simp only [toContinuousLinearMap_mulLeftCLM,
          toContinuousLinearMap_traceClassRankOne, comp_apply, P₀, rankOne_apply]
        congr 1
        exact (hσ_sym (b 0) z).symm
      rw [heq_rk, traceClassTraceCLM_traceClassRankOne]
      exact (hσ_sym (b 0) (b 0)).trans ha_re.symm
    rw [htr_P₀]; simp
  -- Cross blocks 3 & 4
  let v : H := Q₀ (σ.toContinuousLinearMap (b 0))
  have hv_orth : ⟪b 0, v⟫_ℂ = 0 := by
    calc ⟪b 0, v⟫_ℂ = ⟪Q₀ (b 0), σ.toContinuousLinearMap (b 0)⟫_ℂ :=
          (hQ₀_sa.isSymmetric (b 0) _).symm
      _ = 0 := by rw [hQ₀_b0, inner_zero_left]
  have hPQ_blk : sandwichCLM P₀ Q₀ Δ = traceClassRankOne (b 0) v := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext z
    rw [toContinuousLinearMap_sandwichCLM, toContinuousLinearMap_traceClassRankOne,
      comp_apply, comp_apply]
    simp only [Δ, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, _root_.sub_apply]
    have hvac_in : ⟪b 0, Q₀ z⟫_ℂ = 0 := by
      calc ⟪b 0, Q₀ z⟫_ℂ = ⟪Q₀ (b 0), z⟫_ℂ := (hQ₀_sa.isSymmetric (b 0) z).symm
        _ = 0 := by rw [hQ₀_b0, inner_zero_left]
    have hvac0 : (vacuumState b).toContinuousLinearMap (Q₀ z) = 0 := by
      simp [vacuumState_def, toContinuousLinearMap_traceClassRankOne, rankOne_apply,
        hvac_in]
    rw [hvac0, sub_zero, rankOne_apply]
    change ⟪b 0, σ.toContinuousLinearMap (Q₀ z)⟫_ℂ • b 0 = ⟪v, z⟫_ℂ • b 0
    congr 1
    calc ⟪b 0, σ.toContinuousLinearMap (Q₀ z)⟫_ℂ
        = ⟪σ.toContinuousLinearMap (b 0), Q₀ z⟫_ℂ := (hσ_sym (b 0) (Q₀ z)).symm
      _ = ⟪v, z⟫_ℂ := (hQ₀_sa.isSymmetric (σ.toContinuousLinearMap (b 0)) z).symm
  have hQP_blk : sandwichCLM Q₀ P₀ Δ = traceClassRankOne v (b 0) := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext z
    rw [toContinuousLinearMap_sandwichCLM, toContinuousLinearMap_traceClassRankOne,
      comp_apply, comp_apply]
    simp only [Δ, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, _root_.sub_apply]
    have hvac0 : Q₀ ((vacuumState b).toContinuousLinearMap (P₀ z)) = 0 := by
      simp [vacuumState_def, toContinuousLinearMap_traceClassRankOne, rankOne_apply, hQ₀_b0]
    rw [map_sub, hvac0, sub_zero, rankOne_apply]
    change Q₀ (σ.toContinuousLinearMap (⟪b 0, z⟫_ℂ • b 0)) = ⟪b 0, z⟫_ℂ • v
    rw [map_smul, map_smul]
  have hblk3 : ‖sandwichCLM P₀ Q₀ Δ‖ = ‖v‖ := by
    rw [hPQ_blk, norm_traceClassRankOne, b.orthonormal.1 0, one_mul]
  have hblk4 : ‖sandwichCLM Q₀ P₀ Δ‖ = ‖v‖ := by
    rw [hQP_blk, norm_traceClassRankOne, b.orthonormal.1 0, mul_one]
  -- Bound ‖v‖^2 ≤ 1 - a by testing positivity of σ on (‖v‖^2 : ℂ) • b 0 - v
  have hv_sq_le : ‖v‖ ^ 2 ≤ 1 - a := by
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0, zero_pow two_ne_zero]; exact h1a_nn
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hv_σb0 : ⟪v, σ.toContinuousLinearMap (b 0)⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hdecomp_b0 :
            σ.toContinuousLinearMap (b 0) = P₀ (σ.toContinuousLinearMap (b 0)) + v := by
          change _ = P₀ _ + Q₀ _
          rw [← _root_.add_apply, hPQ]; rfl
        rw [hdecomp_b0, inner_add_right]
        dsimp only [P₀]
        rw [rankOne_apply, inner_smul_right, ← inner_conj_symm v (b 0), hv_orth,
          (starRingEnd ℂ).map_zero, mul_zero, zero_add, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hb0_σv : ⟪b 0, σ.toContinuousLinearMap v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        calc ⟪b 0, σ.toContinuousLinearMap v⟫_ℂ
            = ⟪σ.toContinuousLinearMap (b 0), v⟫_ℂ := (hσ_sym (b 0) v).symm
          _ = starRingEnd ℂ ⟪v, σ.toContinuousLinearMap (b 0)⟫_ℂ := (inner_conj_symm _ _).symm
          _ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [hv_σb0, Complex.conj_ofReal]
      have hv_σv_le : (⟪v, σ.toContinuousLinearMap v⟫_ℂ).re ≤ (1 - a) * ‖v‖ ^ 2 := by
        have hvQ : Q₀ v = v := DFunLike.congr_fun hQ₀_idem (σ.toContinuousLinearMap (b 0))
        have heq_v : ⟪v, σ.toContinuousLinearMap v⟫_ℂ =
            ⟪v, (unitaryConjCLM Q₀ σ).toContinuousLinearMap v⟫_ℂ := by
          rw [toContinuousLinearMap_unitaryConjCLM, hQ₀_sa.adjoint_eq, comp_apply,
            comp_apply, hvQ]
          calc ⟪v, σ.toContinuousLinearMap v⟫_ℂ
              = ⟪Q₀ v, σ.toContinuousLinearMap v⟫_ℂ := by rw [hvQ]
            _ = ⟪v, Q₀ (σ.toContinuousLinearMap v)⟫_ℂ :=
                hQ₀_sa.isSymmetric v (σ.toContinuousLinearMap v)
        rw [heq_v]
        have hre_le : (⟪v, (unitaryConjCLM Q₀ σ).toContinuousLinearMap v⟫_ℂ).re ≤
            ‖⟪v, (unitaryConjCLM Q₀ σ).toContinuousLinearMap v⟫_ℂ‖ :=
          Complex.re_le_norm _
        have hcs : ‖⟪v, (unitaryConjCLM Q₀ σ).toContinuousLinearMap v⟫_ℂ‖ ≤
            ‖(unitaryConjCLM Q₀ σ).toContinuousLinearMap‖ * ‖v‖ ^ 2 := by
          calc ‖⟪v, (unitaryConjCLM Q₀ σ).toContinuousLinearMap v⟫_ℂ‖
              ≤ ‖v‖ * ‖(unitaryConjCLM Q₀ σ).toContinuousLinearMap v‖ :=
                norm_inner_le_norm _ _
            _ ≤ ‖v‖ * (‖(unitaryConjCLM Q₀ σ).toContinuousLinearMap‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left
                  ((unitaryConjCLM Q₀ σ).toContinuousLinearMap.le_opNorm v) (norm_nonneg v)
            _ = ‖(unitaryConjCLM Q₀ σ).toContinuousLinearMap‖ * ‖v‖ ^ 2 := by ring
        have htr_le : ‖(unitaryConjCLM Q₀ σ).toContinuousLinearMap‖ ≤ 1 - a := by
          rw [← hblk2_norm, hQ₀_blk]; exact norm_toCLM_le_traceNorm _
        exact hre_le.trans (hcs.trans (mul_le_mul_of_nonneg_right htr_le (sq_nonneg _)))
      let t : ℝ := ‖v‖ ^ 2
      let w : H := (t : ℂ) • b 0 - v
      have hnonneg : 0 ≤ (⟪w, σ.toContinuousLinearMap w⟫_ℂ).re := hσ_nonneg w
      have hquad : (⟪w, σ.toContinuousLinearMap w⟫_ℂ).re =
          t ^ 2 * a - 2 * t * ‖v‖ ^ 2 + (⟪v, σ.toContinuousLinearMap v⟫_ℂ).re := by
        have hce : ⟪w, σ.toContinuousLinearMap w⟫_ℂ =
            ((t : ℂ) ^ 2 * (a : ℂ) - 2 * (t : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) +
              ⟪v, σ.toContinuousLinearMap v⟫_ℂ := by
          dsimp only [w]
          rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, ← ha_re, hb0_σv, hv_σb0]
          ring
        rw [hce, Complex.add_re, Complex.sub_re, ← Complex.ofReal_pow,
          Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num
      rw [hquad] at hnonneg
      have hineq : 0 ≤ ‖v‖ ^ 2 * ((1 - a) - (2 - a) * ‖v‖ ^ 2) := by
        dsimp only [t] at hnonneg; linarith
      have hfac : 0 ≤ (1 - a) - (2 - a) * ‖v‖ ^ 2 :=
        nonneg_of_mul_nonneg_right hineq (sq_pos_of_pos hv_pos)
      have h2a : 1 ≤ 2 - a := by linarith
      have hmul_le : ‖v‖ ^ 2 ≤ (2 - a) * ‖v‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg ‖v‖) h2a
      linarith
  have hΔ_le : ‖Δ‖ ≤ 2 * (1 - a) + 2 * ‖v‖ := by
    have htri := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hblk1 (le_of_eq hblk2_norm))) (le_of_eq hblk3))) (le_of_eq hblk4))
    rw [← hdecomp] at htri
    linarith
  rw [hvac_eq]
  change ENNReal.ofReal ‖Δ‖ ≤ ENNReal.ofReal (4 * ‖η‖) * particleNumberPlusOne b ρ
  rw [particleNumberPlusOne_eq_add_norm b hρ_pos, hρ.norm_eq_one, ENNReal.ofReal_one]
  by_cases htop : particleNumber b ρ = ⊤
  · rw [htop, top_add, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (by positivity))]
    exact le_top
  · let p : ℝ := (particleNumber b ρ).toReal
    have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
    have hpart_eq : particleNumber b ρ = ENNReal.ofReal p := (ENNReal.ofReal_toReal htop).symm
    have h1a_real : 1 - a ≤ ‖η‖ ^ 2 * p := by
      have h1 := h1a_enorm
      rw [hpart_eq, ← ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hp_nn)] at h1
      exact h1
    have hv_real : ‖v‖ ≤ ‖η‖ * Real.sqrt p := by
      have hsq : ‖v‖ ^ 2 ≤ (‖η‖ * Real.sqrt p) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_nn]; exact hv_sq_le.trans h1a_real
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg η) (Real.sqrt_nonneg p))).2
    have hη_sq_le : ‖η‖ ^ 2 ≤ ‖η‖ :=
      calc ‖η‖ ^ 2 = ‖η‖ * ‖η‖ := sq ‖η‖
        _ ≤ ‖η‖ * 1 := mul_le_mul_of_nonneg_left hη (norm_nonneg η)
        _ = ‖η‖ := mul_one ‖η‖
    have hsqrt_le : Real.sqrt p ≤ p + 1 := by
      have hsq : Real.sqrt p ^ 2 ≤ (p + 1) ^ 2 := by
        rw [Real.sq_sqrt hp_nn]
        have hp2 : 0 ≤ p ^ 2 + p := by positivity
        linarith [show (p + 1) ^ 2 = p ^ 2 + 2 * p + 1 by ring]
      exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
    have hreal_bound : ‖Δ‖ ≤ 4 * ‖η‖ * (p + 1) := by
      calc ‖Δ‖ ≤ 2 * (1 - a) + 2 * ‖v‖ := hΔ_le
        _ ≤ 2 * (‖η‖ ^ 2 * p) + 2 * (‖η‖ * Real.sqrt p) := by gcongr
        _ ≤ 2 * (‖η‖ * p) + 2 * (‖η‖ * (p + 1)) := by gcongr
        _ = 4 * ‖η‖ * p + 2 * ‖η‖ := by ring
        _ ≤ 4 * ‖η‖ * (p + 1) := by
            have h2η : 0 ≤ 2 * ‖η‖ := by positivity
            linarith
    calc ENNReal.ofReal ‖Δ‖ ≤ ENNReal.ofReal (4 * ‖η‖ * (p + 1)) :=
          ENNReal.ofReal_le_ofReal hreal_bound
      _ = ENNReal.ofReal (4 * ‖η‖) * (ENNReal.ofReal p + 1) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hp_nn zero_le_one,
            ENNReal.ofReal_one]
      _ = ENNReal.ofReal (4 * ‖η‖) * (particleNumber b ρ + 1) := by rw [hpart_eq]

/-- Quantitative `ℝ≥0∞` mixing bound `‖Φ_η(ρ) - P(ρ)‖₁ ≤ 4 ‖η‖ Tr((N + 1) ρ)` for every
positive trace-class operator `ρ` and `‖η‖ ≤ 1` (`\eqref{eq:AttMixingBound}`). -/
theorem enorm_attenuatorChannel_sub_vacuumProj_le (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    ENNReal.ofReal ‖attenuatorChannel b η ρ - vacuumProj b ρ‖ ≤
      ENNReal.ofReal (4 * ‖η‖) * particleNumberPlusOne b ρ := by
  by_cases hρ0 : ρ = 0
  · subst hρ0; simp
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  let ρ₁ : TraceClassEnd H := ((‖ρ‖⁻¹ : ℝ) : ℂ) • ρ
  have hρ₁_pos : IsTraceClassPositive ρ₁ := by
    have heq : ρ₁ = (‖ρ‖⁻¹ : ℝ) • ρ := Complex.coe_smul ‖ρ‖⁻¹ ρ
    rw [heq]; exact hρ.smul_of_nonneg (inv_nonneg.2 hnorm_pos.le)
  have hρ₁_tr : TauCeti.traceClassTraceCLM ℂ H ρ₁ = 1 := by
    rw [map_smul, hρ.traceClassTraceCLM_eq_ofReal_norm, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hnorm_pos.ne', Complex.ofReal_one]
  have hbound := enorm_attenuatorChannel_sub_vacuumProj_le_of_isDensityState b hη
    (isDensityState_iff.2 ⟨hρ₁_pos, hρ₁_tr⟩)
  have hρ_eq : ρ = (‖ρ‖ : ℂ) • ρ₁ := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one,
      one_smul]
  have hnorm_diff : ‖attenuatorChannel b η ρ - vacuumProj b ρ‖ =
      ‖ρ‖ * ‖attenuatorChannel b η ρ₁ - vacuumProj b ρ₁‖ := by
    conv_lhs =>
      rw [hρ_eq, (attenuatorChannel b η).map_smul, (vacuumProj b).map_smul, ← smul_sub]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
  have hpart_hom : particleNumberPlusOne b ρ = ENNReal.ofReal ‖ρ‖ * particleNumberPlusOne b ρ₁ := by
    rw [particleNumberPlusOne_def, particleNumberPlusOne_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hin : (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re =
        ‖ρ‖ * (⟪b n, ρ₁.toContinuousLinearMap (b n)⟫_ℂ).re := by
      conv_lhs => rw [hρ_eq]
      simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, Complex.mul_re]
    rw [hin, ENNReal.ofReal_mul hnorm_pos.le]
    ring
  rw [hnorm_diff, hpart_hom, ENNReal.ofReal_mul hnorm_pos.le, mul_left_comm]
  gcongr

/-- Quantitative `ℝ` mixing bound `‖Φ_η(ρ) - P(ρ)‖₁ ≤ 4 ‖η‖ (Tr((N + 1) ρ)).toReal` for every
positive trace-class operator `ρ` with finite average particle number (`Tr(N ρ) ≠ ⊤`) and
`‖η‖ ≤ 1` (`\eqref{eq:AttMixingBound}`). -/
theorem norm_attenuatorChannel_sub_vacuumProj_le (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ)
    (hfin : particleNumber b ρ ≠ ⊤) :
    ‖attenuatorChannel b η ρ - vacuumProj b ρ‖ ≤
      4 * ‖η‖ * (particleNumberPlusOne b ρ).toReal := by
  have hplus_ne_top : particleNumberPlusOne b ρ ≠ ⊤ := by
    rw [particleNumberPlusOne_eq_add_norm b hρ]
    exact ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  have he := enorm_attenuatorChannel_sub_vacuumProj_le b hη hρ
  rw [← ENNReal.ofReal_toReal hplus_ne_top, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at he
  exact he

/-! ### Section 3: Attenuator semigroup, strong mixing, and exponential speeds -/

/-- The attenuator channel power identity `Φ_η^n = Φ_{η^n}` for `‖η‖ ≤ 1`. -/
theorem attenuatorChannel_pow (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) :
    ∀ n : ℕ, (attenuatorChannel b η) ^ n = attenuatorChannel b (η ^ n)
  | 0 => by simp [ContinuousLinearMap.one_def]
  | n + 1 => by
      have hηn : ‖η ^ n‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg η) hη
      rw [pow_succ, ContinuousLinearMap.mul_def, attenuatorChannel_pow b hη n,
        ← attenuatorChannel_mul b hηn hη, pow_succ]

/-- The single-mode bosonic attenuator `C₀`-semigroup `(e^{t K_att})_{t ≥ 0}` acting on
`TraceClassEnd H` by `t ↦ Φ_{e^{-t}}` (`\eqref{eq:AttSemigroupDef}`). -/
def attenuatorSemigroup (b : HilbertBasis ℕ ℂ H) : ContractionSemigroup (TraceClassEnd H) :=
  { toFun := fun t : ℝ≥0 ↦ (attenuatorChannel b (Real.exp (-(t : ℝ)) : ℂ)).restrictScalars ℝ
    map_zero' := by ext x; simp
    map_add' := fun s t ↦ by
      have hs : ‖(Real.exp (-(s : ℝ)) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        linarith [NNReal.coe_nonneg s]
      have ht : ‖(Real.exp (-(t : ℝ)) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        linarith [NNReal.coe_nonneg t]
      ext x
      simp only [NNReal.coe_add, neg_add, Real.exp_add, Complex.ofReal_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
      rw [attenuatorChannel_mul b hs ht, ContinuousLinearMap.comp_apply]
    continuousAt_zero' := fun x ↦ by
      have hmap : MapsTo (fun t : ℝ≥0 ↦ (Real.exp (-(t : ℝ)) : ℂ)) Set.univ
          (Metric.closedBall (0 : ℂ) 1) := fun t _ ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        linarith [NNReal.coe_nonneg t]
      have hcont_t : Continuous fun t : ℝ≥0 ↦ (Real.exp (-(t : ℝ)) : ℂ) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_subtype_val.neg)
      exact ((continuousOn_attenuatorChannel b x).comp_continuous hcont_t
        fun t ↦ hmap (Set.mem_univ t)).continuousAt
    contracting := fun t ↦ by
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact norm_attenuatorChannel_le_one b _ }

/-- Complex-linearity of the attenuator `C₀`-semigroup `attenuatorSemigroup b`. -/
theorem isComplexLinear_attenuatorSemigroup (b : HilbertBasis ℕ ℂ H) :
    (attenuatorSemigroup b).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c x
  change (attenuatorChannel b (Real.exp (-(t : ℝ)) : ℂ)) (c • x) =
    c • (attenuatorChannel b (Real.exp (-(t : ℝ)) : ℂ)) x
  exact map_smul _ c x

@[simp]
theorem attenuatorSemigroup_complexLinearOperator (b : HilbertBasis ℕ ℂ H) (t : ℝ≥0) :
    (attenuatorSemigroup b).complexLinearOperator (isComplexLinear_attenuatorSemigroup b) t =
      attenuatorChannel b (Real.exp (-(t : ℝ)) : ℂ) := by
  ext x
  rw [StronglyContinuousSemigroup.complexLinearOperator_apply]
  rfl

@[simp]
theorem attenuatorSemigroup_realOperator (b : HilbertBasis ℕ ℂ H) {t : ℝ} (ht : 0 ≤ t) (x :
    TraceClassEnd H) :
    (attenuatorSemigroup b).realOperator t x = attenuatorChannel b (Real.exp (-t) : ℂ) x := by
  rw [StronglyContinuousSemigroup.realOperator_def,
    ← StronglyContinuousSemigroup.complexLinearOperator_apply _
      (isComplexLinear_attenuatorSemigroup b),
    attenuatorSemigroup_complexLinearOperator, Real.coe_toNNReal t ht]

/-- Every time slice `e^{t K_att}` (`t ≥ 0`) of the attenuator semigroup is CPTP. -/
theorem isTraceClassCPTP_attenuatorSemigroup (b : HilbertBasis ℕ ℂ H) (t : ℝ≥0) :
    IsTraceClassCPTP
      ((attenuatorSemigroup b).complexLinearOperator
        (isComplexLinear_attenuatorSemigroup b) t) := by
  rw [attenuatorSemigroup_complexLinearOperator]
  exact isTraceClassCPTP_attenuatorChannel b (by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    linarith [NNReal.coe_nonneg t])

/-- Strong power convergence `(Φ_η)^n(x) → P(x)` for `‖η‖ < 1` (`\eqref{eq:AttStrongPowerConv1}`).
-/
theorem isStronglyPowerConvergentTo_attenuatorChannel (b : HilbertBasis ℕ ℂ H) {η : ℂ}
    (hη : ‖η‖ < 1) :
    IsStronglyPowerConvergentTo (attenuatorChannel b η) (vacuumProj b) := by
  rw [isStronglyPowerConvergentTo_iff]; intro x
  have hpow_tend : Tendsto (fun n : ℕ ↦ η ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hη
  have hpow_mem : ∀ n : ℕ, η ^ n ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg η) hη.le
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hcont := (continuousOn_attenuatorChannel b x 0 h0_mem).tendsto
  have hcomp := hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hpow_tend (Eventually.of_forall hpow_mem))
  rw [attenuatorChannel_zero] at hcomp
  exact hcomp.congr fun n ↦ by rw [Function.comp_apply, ← attenuatorChannel_pow b hη.le n]

/-- Failure of uniform power convergence: `‖(Φ_η)^n - P‖ = 2` for all `η ≠ 0`, `‖η‖ < 1`, and
`n : ℕ`. -/
theorem not_isUniformlyPowerConvergentTo_attenuatorChannel (b : HilbertBasis ℕ ℂ H) {η : ℂ}
    (hη0 : η ≠ 0) (hη1 : ‖η‖ < 1) :
    (∀ n : ℕ, ‖(attenuatorChannel b η) ^ n - vacuumProj b‖ = 2) ∧
      ¬ IsUniformlyPowerConvergentTo (attenuatorChannel b η) (vacuumProj b) := by
  have hnorm : ∀ n : ℕ, ‖(attenuatorChannel b η) ^ n - vacuumProj b‖ = 2 := fun n ↦ by
    rw [attenuatorChannel_pow b hη1.le n, ← attenuatorChannel_zero b]
    exact norm_attenuatorChannel_sub_eq_two b
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg η) hη1.le) (by simp) (pow_ne_zero n hη0)
  refine ⟨hnorm, fun hunif ↦ ?_⟩
  rw [isUniformlyPowerConvergentTo_iff, tendsto_iff_norm_sub_tendsto_zero] at hunif
  have hconst : Tendsto (fun n : ℕ ↦ ‖(attenuatorChannel b η) ^ n - vacuumProj b‖) atTop (𝓝 2) :=
    tendsto_const_nhds.congr fun n ↦ (hnorm n).symm
  linarith [tendsto_nhds_unique hconst hunif]

/-- Strong mixing `lim_{γ → ∞} e^{γ K_att}(x) = P(x)` (`\eqref{eq:AttStrongMixing}`). -/
theorem isStronglyMixingTo_attenuatorSemigroup (b : HilbertBasis ℕ ℂ H) :
    IsStronglyMixingTo (attenuatorSemigroup b) (vacuumProj b) := by
  rw [isStronglyMixingTo_iff]; intro x
  have hexp_tend : Tendsto (fun γ : ℝ ↦ (Real.exp (-γ) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hcont := (continuousOn_attenuatorChannel b x 0 h0_mem).tendsto
  have hmem : ∀ᶠ γ : ℝ in atTop, (Real.exp (-γ) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    eventually_atTop.mpr ⟨0, fun γ hγ ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      linarith⟩
  have hcomp := hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hexp_tend hmem)
  rw [attenuatorChannel_zero] at hcomp
  refine hcomp.congr' (eventually_atTop.mpr ⟨0, fun γ hγ ↦ ?_⟩)
  dsimp only
  rw [Function.comp_apply, attenuatorSemigroup_realOperator b hγ]

/-- Failure of uniform mixing: `‖e^{γ K_att} - P‖ = 2` for all `γ : ℝ≥0`. -/
theorem not_isUniformlyMixingTo_attenuatorSemigroup (b : HilbertBasis ℕ ℂ H) :
    (∀ γ : ℝ≥0,
      ‖(attenuatorSemigroup b).complexLinearOperator (isComplexLinear_attenuatorSemigroup b) γ -
        vacuumProj b‖ = 2) ∧
      ¬ IsUniformlyMixingTo (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
        (vacuumProj b) := by
  have hnorm : ∀ γ : ℝ≥0,
      ‖(attenuatorSemigroup b).complexLinearOperator (isComplexLinear_attenuatorSemigroup b) γ -
        vacuumProj b‖ = 2 := fun γ ↦ by
    rw [attenuatorSemigroup_complexLinearOperator, ← attenuatorChannel_zero b]
    exact norm_attenuatorChannel_sub_eq_two b
      (by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        linarith [NNReal.coe_nonneg γ])
      (by simp) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  refine ⟨hnorm, fun hunif ↦ ?_⟩
  rw [isUniformlyMixingTo_iff, tendsto_iff_norm_sub_tendsto_zero] at hunif
  have hconst : Tendsto (fun γ : ℝ≥0 ↦
      ‖(attenuatorSemigroup b).complexLinearOperator (isComplexLinear_attenuatorSemigroup b) γ -
        vacuumProj b‖) atTop (𝓝 2) := tendsto_const_nhds.congr fun γ ↦ (hnorm γ).symm
  linarith [tendsto_nhds_unique hconst hunif]

/-- Exponential speed bound `powerSpeed (Φ_η) P n ρ ≤ 4 ‖η‖^n Tr((N + 1) ρ)` for positive
trace-class operators `ρ` with finite particle number (`\eqref{eq:AttStrongMixingBound}`). -/
theorem powerSpeed_attenuatorChannel_le (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (n : ℕ) {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ)
    (hfin : particleNumber b ρ ≠ ⊤) :
    powerSpeed (attenuatorChannel b η) (vacuumProj b) n ρ ≤
      4 * ‖η‖ ^ n * (particleNumberPlusOne b ρ).toReal := by
  rw [powerSpeed_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨n', hn'⟩, rfl⟩
  dsimp only
  rw [_root_.sub_apply, attenuatorChannel_pow b hη n']
  have hηn' : ‖η ^ n'‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg η) hη
  have hpow_le : ‖η ^ n'‖ ≤ ‖η‖ ^ n := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg η) hη hn'
  calc ‖attenuatorChannel b (η ^ n') ρ - vacuumProj b ρ‖
      ≤ 4 * ‖η ^ n'‖ * (particleNumberPlusOne b ρ).toReal :=
        norm_attenuatorChannel_sub_vacuumProj_le b hηn' hρ hfin
    _ ≤ 4 * ‖η‖ ^ n * (particleNumberPlusOne b ρ).toReal := by
        gcongr

/-- Exponential mixing speed bound
`mixingSpeed (attenuatorSemigroup b) P γ ρ ≤ 4 e^{-γ} Tr((N+1) ρ)` for `0 ≤ γ` and positive
trace-class `ρ` with finite particle number (`\eqref{eq:AttStrongMixingBound}`). -/
theorem mixingSpeed_attenuatorSemigroup_le (b : HilbertBasis ℕ ℂ H) {γ : ℝ} (hγ : 0 ≤ γ)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ)
    (hfin : particleNumber b ρ ≠ ⊤) :
    mixingSpeed (attenuatorSemigroup b) (vacuumProj b) γ ρ ≤
      4 * Real.exp (-γ) * (particleNumberPlusOne b ρ).toReal := by
  rw [mixingSpeed_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨τ, hτ⟩, rfl⟩
  have hτ0 : 0 ≤ τ := le_trans hγ hτ
  dsimp only
  rw [attenuatorSemigroup_realOperator b hτ0]
  have hητ : ‖(Real.exp (-τ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    linarith
  have hexp_le : ‖(Real.exp (-τ) : ℂ)‖ ≤ Real.exp (-γ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (by linarith)
  calc ‖attenuatorChannel b (Real.exp (-τ) : ℂ) ρ - vacuumProj b ρ‖
      ≤ 4 * ‖(Real.exp (-τ) : ℂ)‖ * (particleNumberPlusOne b ρ).toReal :=
        norm_attenuatorChannel_sub_vacuumProj_le b hητ hρ hfin
    _ ≤ 4 * Real.exp (-γ) * (particleNumberPlusOne b ρ).toReal := by
        gcongr

end Complete

end AttenuatorMixing

end Papers.arxiv_2409_06469

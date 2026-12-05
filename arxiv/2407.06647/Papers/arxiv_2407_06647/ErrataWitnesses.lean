module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cicolani, Elisa Continelli, Cristina
   Pignotti, "First and second-order Cucker-Smale models with non-universal interaction, time
   delay and communication failures", arXiv:2407.06647, https://arxiv.org/abs/2407.06647, DOI:
   https://doi.org/10.1007/s10884-025-10452-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06647.FirstOrderConsensus
public import Papers.arxiv_2407_06647.SecondOrderFlocking

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Witnessed Counterexamples and Repaired Estimates for Source Discrepancies

Formal counterexamples on genuine Carathéodory solutions satisfying every standing and local
assumption of the paper, together with the sharp repaired statements, for three proof-step
discrepancies in the source manuscript.

## Main declarations

- **First-order `\eqref{Rinequalityonoff}` witness and repair**:
  `CuckerSmaleNonUniversal.foErratumPsi`, `CuckerSmaleNonUniversal.foErratumPsi_def`,
  `CuckerSmaleNonUniversal.foErratumTraj`, `CuckerSmaleNonUniversal.foErratumTraj_zero`,
  `CuckerSmaleNonUniversal.foErratumTraj_one`, `CuckerSmaleNonUniversal.foErratumTraj_two`,
  `CuckerSmaleNonUniversal.foErratum_sol`,
  `CuckerSmaleNonUniversal.fo_Rinequality_erratum_witness`,
  `CuckerSmaleNonUniversal.fo_Rinequality_repaired`.
- **Second-order `\tilde\Gamma_{n+1} < \Gamma_{n+1}` witness and repair**:
  `CuckerSmaleNonUniversal.so_gammaTilde_erratum_witness`,
  `CuckerSmaleNonUniversal.so_gammaTilde_repaired`.
- **Second-order `\mathcal{E}(n L) = F_n` equality witness and repair**:
  `CuckerSmaleNonUniversal.so_energy_equality_erratum_witness`,
  `CuckerSmaleNonUniversal.so_energy_inequality_repaired`.

## Source correspondence

- C. Cicolani, E. Continelli, C. Pignotti, *First and second-order Cucker-Smale models with
  non-universal interaction, time delay and communication failures* (2024): proof of
  Proposition `\ref{lemma 3onoff}` (`\eqref{Rinequalityonoff}`, `x_R(\gamma(T+\tau)-\tau)`) and
  proof of Theorem `\ref{uf}` (`\tilde\Gamma_{n+1} < \Gamma_{n+1}`,
  `\mathcal{E}(n(\gamma(T+\tau)+\tau))(1 - \Gamma_{n+1}) = (1 - \Gamma_{n+1}) F_n`).

## Formalization Notes

Documents and proves the three compiled proof-step discrepancies itemized above via concrete
Carathéodory solutions on `soWitnessDigraph`.
-/

@[expose] public section

namespace CuckerSmaleNonUniversal

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### First-order lower-bound inequality `\eqref{Rinequalityonoff}` -/

section FirstOrderErratum

/-- Constant unit first-order influence function `ψ ≡ 1` (`K = 1`). -/
def foErratumPsi : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `foErratumPsi`. -/
lemma foErratumPsi_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    foErratumPsi p = 1 := rfl

/-- Shifted antisymmetric 3-agent opinion trajectory solving the first-order delayed alignment
system on `soWitnessDigraph` with `m₀^{e₀} > 98` and `M̃₀^{e₀} = 101`. -/
noncomputable def foErratumTraj : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => (100 + soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1
  | 1, _ => (100 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1
  | 2, t => (100 - soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1

/-- Opinion of agent `0` in `foErratumTraj`. -/
lemma foErratumTraj_zero (t : ℝ) :
    foErratumTraj 0 t = (100 + soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1 := rfl

/-- Opinion of agent `1` in `foErratumTraj`. -/
lemma foErratumTraj_one (t : ℝ) :
    foErratumTraj 1 t = (100 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := rfl

/-- Opinion of agent `2` in `foErratumTraj`. -/
lemma foErratumTraj_two (t : ℝ) :
    foErratumTraj 2 t = (100 - soWitnessProfile t) • EuclideanSpace.single (0 : Fin 2) 1 := rfl

private noncomputable def witnessFOTrajDeriv : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => (-((1 + Real.cos (8 * Real.pi * t)) / 4) * soWitnessProfile t) •
      EuclideanSpace.single (0 : Fin 2) 1
  | 1, _ => 0
  | 2, t => (((1 + Real.cos (8 * Real.pi * t)) / 4) * soWitnessProfile t) •
      EuclideanSpace.single (0 : Fin 2) 1

private lemma foErratumProfile_continuous : Continuous soWitnessProfile := by
  have heq : soWitnessProfile =
      fun t ↦ Real.exp (-t / 4 - Real.sin (8 * Real.pi * t) / (32 * Real.pi)) :=
    funext soWitnessProfile_def
  rw [heq]
  exact Real.continuous_exp.comp ((continuous_neg.div_const 4).sub
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _))

private lemma foErratumProfile_hasDerivAt (t : ℝ) :
    HasDerivAt soWitnessProfile
      (-((1 + Real.cos (8 * Real.pi * t)) / 4) * soWitnessProfile t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u / 4) (-1 / 4) t := (hasDerivAt_id t).neg.div_const 4
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (8 * Real.pi * u) / (32 * Real.pi))
      (Real.cos (8 * Real.pi * t) * (8 * Real.pi) / (32 * Real.pi)) t := by
    simpa using ((hasDerivAt_id t).const_mul (8 * Real.pi)).sin.div_const (32 * Real.pi)
  have hexp : HasDerivAt
      (fun u ↦ Real.exp (-u / 4 - Real.sin (8 * Real.pi * u) / (32 * Real.pi)))
      (Real.exp (-t / 4 - Real.sin (8 * Real.pi * t) / (32 * Real.pi)) *
        (-1 / 4 - Real.cos (8 * Real.pi * t) * (8 * Real.pi) / (32 * Real.pi))) t :=
    (h1.sub h2).exp
  have heq : (fun u ↦ Real.exp (-u / 4 - Real.sin (8 * Real.pi * u) / (32 * Real.pi))) =
      soWitnessProfile := funext fun u ↦ (soWitnessProfile_def u).symm
  rw [heq, ← soWitnessProfile_def] at hexp
  refine hexp.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma foErratumTraj_continuous (i : Fin 3) : Continuous (foErratumTraj i) := by
  fin_cases i
  · exact (continuous_const.add foErratumProfile_continuous).smul continuous_const
  · exact continuous_const
  · exact (continuous_const.sub foErratumProfile_continuous).smul continuous_const

private lemma witnessFOTrajDeriv_continuous (i : Fin 3) : Continuous (witnessFOTrajDeriv i) := by
  have hcos : Continuous fun t : ℝ ↦ (1 + Real.cos (8 * Real.pi * t)) / 4 :=
    (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const
      4
  fin_cases i
  · exact (hcos.neg.mul foErratumProfile_continuous).smul continuous_const
  · exact continuous_const
  · exact (hcos.mul foErratumProfile_continuous).smul continuous_const

private lemma foErratumTraj_hasDerivAt (i : Fin 3) (t : ℝ) :
    HasDerivAt (foErratumTraj i) (witnessFOTrajDeriv i t) t := by
  have hprof := foErratumProfile_hasDerivAt t
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · have heq : foErratumTraj 0 =
        fun u ↦ (100 + soWitnessProfile u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    rw [heq]
    refine (((hasDerivAt_const t (100 : ℝ)).add hprof).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_deriv ?_
    simp [witnessFOTrajDeriv]
  · exact hasDerivAt_const t ((100 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  · have heq : foErratumTraj 2 =
        fun u ↦ (100 - soWitnessProfile u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    rw [heq]
    refine (((hasDerivAt_const t (100 : ℝ)).sub hprof).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_deriv ?_
    simp [witnessFOTrajDeriv]

private lemma foErratumTraj_rhs_eq (i : Fin 3) (t : ℝ) :
    hegselmannKrauseRHS soWitnessDigraph soWitnessAlpha foErratumPsi soWitnessTau
      foErratumTraj i t = witnessFOTrajDeriv i t := by
  have h01 : soWitnessDigraph.Adj 0 1 := by simp [soWitnessDigraph_def]
  have h02 : ¬ soWitnessDigraph.Adj 0 2 := by simp [soWitnessDigraph_def]
  have h10 : soWitnessDigraph.Adj 1 0 := by simp [soWitnessDigraph_def]
  have h12 : soWitnessDigraph.Adj 1 2 := by simp [soWitnessDigraph_def]
  have h20 : ¬ soWitnessDigraph.Adj 2 0 := by simp [soWitnessDigraph_def]
  have h21 : soWitnessDigraph.Adj 2 1 := by simp [soWitnessDigraph_def]
  have hcard : ((Fintype.card (Fin 3) : ℝ) - 1) = 2 := by norm_num
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · rw [hegselmannKrauseRHS_def, alignmentRHS_def, Fin.sum_univ_three]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      chiIndicator_of_adj h01, one_mul, chiIndicator_of_not_adj h02, zero_mul, zero_smul, zero_add,
      add_zero, commRateFO_def, foErratumPsi_def, hcard, foErratumTraj_one, foErratumTraj_zero,
      ← sub_smul, soWitnessAlpha_def, witnessFOTrajDeriv, smul_smul]
    congr 1; ring
  · rw [hegselmannKrauseRHS_def, alignmentRHS_def, Fin.sum_univ_three]
    simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, chiIndicator_of_adj h10,
      one_mul, chiIndicator_of_adj h12, not_true_eq_false, ↓reduceIte, add_zero, commRateFO_def,
      foErratumPsi_def, hcard, soWitnessTau_def, soWitnessAlpha_def, foErratumTraj_zero,
      foErratumTraj_one, foErratumTraj_two, ← sub_smul, smul_smul, witnessFOTrajDeriv]
    rw [← add_smul]
    convert zero_smul ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) using 2
    ring
  · rw [hegselmannKrauseRHS_def, alignmentRHS_def, Fin.sum_univ_three]
    simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, chiIndicator_of_not_adj h20,
      zero_mul, zero_smul, ↓reduceIte, chiIndicator_of_adj h21, one_mul, not_true_eq_false,
      zero_add, add_zero, commRateFO_def, foErratumPsi_def, hcard, foErratumTraj_one,
      foErratumTraj_two, ← sub_smul, soWitnessAlpha_def, witnessFOTrajDeriv, smul_smul]
    congr 1; ring

/-- Verification that `foErratumTraj` is a genuine Carathéodory solution to the first-order
Hegselmann–Krause system on `soWitnessDigraph`. -/
theorem foErratum_sol :
    IsFirstOrderSolution soWitnessDigraph soWitnessAlpha foErratumPsi soWitnessTau (1 / 8)
      foErratumTraj foErratumTraj := by
  rw [isFirstOrderSolution_iff]
  refine ⟨fun i ↦ (foErratumTraj_continuous i).continuousOn, fun i b _ ↦ ?_,
    fun _ _ _ ↦ rfl, fun i ↦ Filter.Eventually.of_forall fun t _ ↦ ?_⟩
  · exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (foErratumTraj_continuous i).continuousOn Set.countable_empty
      (fun t _ ↦ foErratumTraj_hasDerivAt i t)
      ((witnessFOTrajDeriv_continuous i).intervalIntegrable 0 b)
  · rw [foErratumTraj_rhs_eq]; exact foErratumTraj_hasDerivAt i t

private lemma fin_three_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma soWitnessProfile_lt_two_on_Icc {s : ℝ} (hs : s ∈ Set.Icc (-(1 / 8 : ℝ)) 0) :
    soWitnessProfile s < 2 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin : -Real.sin (8 * Real.pi * s) / (32 * Real.pi) ≤ 1 / (64 : ℝ) := by
    have h1 : -Real.sin (8 * Real.pi * s) ≤ 1 := by linarith [Real.neg_one_le_sin (8 * Real.pi * s)]
    have hden : (64 : ℝ) ≤ 32 * Real.pi := by linarith
    have h2 : (-Real.sin (8 * Real.pi * s)) / (32 * Real.pi) ≤ 1 / (32 * Real.pi) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (1 : ℝ) / (32 * Real.pi) ≤ 1 / 64 := one_div_le_one_div_of_le (by positivity) hden
    linarith [h2, h3]
  have hexp_arg : -s / 4 - Real.sin (8 * Real.pi * s) / (32 * Real.pi) ≤ 1 / 3 := by
    have hs1 : -s / 4 ≤ 1 / 32 := by linarith [hs.1]
    have hdiv : -s / 4 - Real.sin (8 * Real.pi * s) / (32 * Real.pi) =
        -s / 4 + (-Real.sin (8 * Real.pi * s)) / (32 * Real.pi) := by ring
    linarith [hs1, hsin, hdiv]
  have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_pow : (Real.exp (1 / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
    have hmul : (Real.exp (1 / 3)) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hmul]
    linarith
  have hlt : Real.exp (1 / 3) < 2 :=
    lt_of_pow_lt_pow_left₀ 3 (by positivity) hexp_pow
  rw [soWitnessProfile_def]
  exact (Real.exp_le_exp.mpr hexp_arg).trans_lt hlt

/-- Compiling counterexample to the multiplicative lower bound
`m_0^v (1 + e^{-K L} (\tilde{M}_0^v - m_0^v)) \le \langle x_R(t), v \rangle` and delayed-time
maximizer evaluation `x_R(\gamma(T+\tau)-\tau)`: on `soWitnessDigraph`, `foErratumTraj` is a
genuine Carathéodory solution satisfying all standing first-order hypotheses (including
`\tilde{\alpha} K = 1/8 \le 1`), `R = 0` uniquely attains `\tilde{M}_0^{e_0} = 101` at `t = 0`,
no agent attains `\tilde{M}_0^{e_0}` at `t = L - \tau`, and the multiplicative bound strictly
exceeds `\langle x_0(t), e_0 \rangle` for every `t \in [0, L]`. -/
theorem fo_Rinequality_erratum_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let L : ℝ := timePeriod soWitnessDigraph (1 / 4) (1 / 8)
    let K : ℝ := influenceSup foErratumPsi
    soWitnessDigraph.IsLoopless ∧ soWitnessDigraph.IsStronglyConnected ∧
      ¬ soWitnessDigraph.Adj 0 2 ∧
      PersistenceExcitation soWitnessDigraph soWitnessAlpha (1 / 4) (1 / 8) ∧
      (1 / 8 : ℝ) * K ≤ 1 ∧
      IsFirstOrderSolution soWitnessDigraph soWitnessAlpha foErratumPsi soWitnessTau (1 / 8)
        foErratumTraj foErratumTraj ∧
      foInnerMaxAt soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0 = 101 ∧
      (∀ R : Fin 3,
        ⟪foErratumTraj R 0, e₀⟫_ℝ =
          foInnerMaxAt soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0 → R = 0) ∧
      (∀ j : Fin 3,
        ⟪foErratumTraj j (L - 1 / 8), e₀⟫_ℝ <
          foInnerMaxAt soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0) ∧
      (∀ R : Fin 3,
        ⟪foErratumTraj R 0, e₀⟫_ℝ =
          foInnerMaxAt soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0 →
        ∀ t ∈ Set.Icc (0 : ℝ) L,
          ⟪foErratumTraj R t, e₀⟫_ℝ <
            foInnerMin soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0 *
              (1 + Real.exp (-K * L) *
                (foInnerMaxAt soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0 -
                  foInnerMin soWitnessDigraph foErratumTraj e₀ (1 / 4) (1 / 8) 0))) := by
  dsimp only
  obtain ⟨hL, hD, hdiam, hnonuniv, hPE, _, _, _, _, _, _⟩ := so_pathFinThree_flocking_witness
  have hK : influenceSup foErratumPsi = 1 := by
    rw [influenceSup_def, show Set.range foErratumPsi = {1} by
      ext y; simp [foErratumPsi_def, eq_comm]]
    simp
  have hL_eq : timePeriod soWitnessDigraph (1 / 4) (1 / 8) = 7 / 8 := by
    rw [timePeriod_def, hdiam]; norm_num
  have he₀_norm :
      ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
  have hprof0 : soWitnessProfile 0 = 1 := by
    rw [soWitnessProfile_def]; norm_num
  have hinner0 : ⟪foErratumTraj 0 0, EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ = 101 := by
    rw [foErratumTraj_zero, hprof0, real_inner_smul_left, he₀_norm]; norm_num
  have hinner1 : ∀ t : ℝ, ⟪foErratumTraj 1 t, EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ = 100 :=
    fun t ↦ by rw [foErratumTraj_one, real_inner_smul_left, he₀_norm]; norm_num
  have hinner2 : ∀ t : ℝ,
      ⟪foErratumTraj 2 t, EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ = 100 - soWitnessProfile t :=
    fun t ↦ by rw [foErratumTraj_two, real_inner_smul_left, he₀_norm, mul_one]
  have hinner0_t : ∀ t : ℝ,
      ⟪foErratumTraj 0 t, EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ = 100 + soWitnessProfile t :=
    fun t ↦ by rw [foErratumTraj_zero, real_inner_smul_left, he₀_norm, mul_one]
  have hmaxAt :
      foInnerMaxAt soWitnessDigraph foErratumTraj (EuclideanSpace.single (0 : Fin 2) 1)
        (1 / 4) (1 / 8) 0 = 101 := by
    rw [foInnerMaxAt_zero]
    refine le_antisymm (agentInnerMaxAt_le fun j ↦ ?_) ?_
    · rcases fin_three_eq j with rfl | rfl | rfl
      · exact hinner0.le
      · rw [hinner1]; norm_num
      · rw [hinner2, hprof0]; norm_num
    · rw [← hinner0]
      exact le_agentInnerMaxAt foErratumTraj (EuclideanSpace.single (0 : Fin 2) 1) 0 0
  have huniq : ∀ R : Fin 3,
      ⟪foErratumTraj R 0, EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ = 101 → R = 0 := by
    intro R hR
    rcases fin_three_eq R with rfl | rfl | rfl
    · rfl
    · rw [hinner1] at hR; norm_num at hR
    · rw [hinner2, hprof0] at hR; norm_num at hR
  have hshift : ∀ j : Fin 3,
      ⟪foErratumTraj j (timePeriod soWitnessDigraph (1 / 4) (1 / 8) - 1 / 8),
        EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ < 101 := by
    have hdiff_eq : timePeriod soWitnessDigraph (1 / 4) (1 / 8) - 1 / 8 = 3 / 4 := by
      rw [hL_eq]; norm_num
    rw [hdiff_eq]
    have hprof_lt : soWitnessProfile (3 / 4) < 1 := by
      rw [soWitnessProfile_def, show 8 * Real.pi * (3 / 4 : ℝ) = 6 * Real.pi by ring]
      have hsin : Real.sin (6 * Real.pi) = 0 := by
        simpa using Real.sin_nat_mul_pi 6
      rw [hsin, zero_div, sub_zero]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    intro j
    rcases fin_three_eq j with rfl | rfl | rfl
    · rw [hinner0_t]; linarith
    · rw [hinner1]; norm_num
    · rw [hinner2]; have : 0 < soWitnessProfile (3 / 4) := Real.exp_pos _; linarith
  have hm0_ge : 98 ≤
      foInnerMin soWitnessDigraph foErratumTraj (EuclideanSpace.single (0 : Fin 2) 1)
        (1 / 4) (1 / 8) 0 := by
    rw [foInnerMin_zero]
    refine le_agentInnerMin (by norm_num) fun j s hs ↦ ?_
    have hs_lt := soWitnessProfile_lt_two_on_Icc hs
    have hs_pos : 0 < soWitnessProfile s := Real.exp_pos _
    rcases fin_three_eq j with rfl | rfl | rfl
    · rw [hinner0_t]; linarith
    · rw [hinner1]; norm_num
    · rw [hinner2]; linarith
  have hm0_le :
      foInnerMin soWitnessDigraph foErratumTraj (EuclideanSpace.single (0 : Fin 2) 1)
        (1 / 4) (1 / 8) 0 ≤ 99 := by
    rw [foInnerMin_zero]
    have hle := agentInnerMin_le
      (fun j ↦ (foErratumTraj_continuous j).continuousOn (s := Set.Icc (-(1 / 8 : ℝ)) 0))
      (EuclideanSpace.single (0 : Fin 2) 1) 2 (t := 0) ⟨by norm_num, le_rfl⟩
    rw [hinner2, hprof0] at hle
    linarith
  have hM0_le :
      foInnerMax soWitnessDigraph foErratumTraj (EuclideanSpace.single (0 : Fin 2) 1)
        (1 / 4) (1 / 8) 0 ≤ 102 := by
    rw [foInnerMax_zero]
    refine agentInnerMax_le (by norm_num) fun j s hs ↦ ?_
    have hs_lt := soWitnessProfile_lt_two_on_Icc hs
    have hs_pos : 0 < soWitnessProfile s := Real.exp_pos _
    rcases fin_three_eq j with rfl | rfl | rfl
    · rw [hinner0_t]; linarith
    · rw [hinner1]; norm_num
    · rw [hinner2]; linarith
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ⟪foErratumTraj 0 t, EuclideanSpace.single (0 : Fin 2) 1⟫_ℝ ≤ 102 := fun t ht ↦ by
    have hα_bdd : ∀ i j : Fin 3, ∀ s : ℝ, 0 ≤ s → soWitnessAlpha i j s ∈ Set.Icc 0 1 :=
      fun _ _ s _ ↦ by
        rw [soWitnessAlpha_def]
        exact ⟨by linarith [Real.neg_one_le_cos (8 * Real.pi * s)],
          by linarith [Real.cos_le_one (8 * Real.pi * s)]⟩
    have hτ_bdd : ∀ i j : Fin 3, ∀ s : ℝ, 0 ≤ s → soWitnessTau i j s ∈ Set.Icc 0 (1 / 8 : ℝ) :=
      fun _ _ _ _ ↦ by rw [soWitnessTau_def]; norm_num
    have hfo := (fo_inner_bounds_zero (by decide) (by norm_num) hα_bdd hτ_bdd
      (fun _ ↦ zero_le_one) ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩ foErratum_sol (1 / 4)
      (EuclideanSpace.single (0 : Fin 2) 1) t (by linarith) 0).2
    exact hfo.trans hM0_le
  have hexp_gt : (1 / 3 : ℝ) < Real.exp (-influenceSup foErratumPsi *
      timePeriod soWitnessDigraph (1 / 4) (1 / 8)) := by
    rw [hK, hL_eq]
    have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-1 * (7 / 8 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
    have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      linarith
    exact h2.trans_le h1
  refine ⟨hL, hD, hnonuniv, hPE, by rw [hK]; norm_num, foErratum_sol, hmaxAt,
    fun R hR ↦ huniq R (hmaxAt ▸ hR), fun j ↦ hmaxAt ▸ hshift j, fun R hR t ht ↦ ?_⟩
  rw [hmaxAt] at hR
  obtain rfl := huniq R hR
  rw [hmaxAt]
  have h1 := hbound t ht.1
  have hdiff_ge : (2 : ℝ) ≤ 101 -
      foInnerMin soWitnessDigraph foErratumTraj (EuclideanSpace.single (0 : Fin 2) 1)
        (1 / 4) (1 / 8) 0 := by linarith
  have hprod1 : (2 / 3 : ℝ) <
      Real.exp (-influenceSup foErratumPsi * timePeriod soWitnessDigraph (1 / 4) (1 / 8)) *
        (101 - foInnerMin soWitnessDigraph foErratumTraj
          (EuclideanSpace.single (0 : Fin 2) 1) (1 / 4) (1 / 8) 0) := by
    nlinarith [hexp_gt, hdiff_ge]
  nlinarith [hm0_ge, hprod1, h1]

/-- Sharp additive lower bound along the initial period: for any first-order Carathéodory
solution under bounded delays and bounded nonnegative continuous influence, if
`\langle x_R(0), w \rangle = \tilde{M}_0^w`, then for every `t \in [0, \gamma(T+\tau)+\tau]`,
`m_0^w + e^{-K (\gamma(T+\tau)+\tau)} (\tilde{M}_0^w - m_0^w) \le \langle x_R(t), w \rangle`. -/
theorem fo_Rinequality_repaired {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α : V → V → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : V → V → ℝ → ℝ} {T τMax : ℝ} {x₀ x : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hT : 0 ≤ T) (hτMax : 0 < τMax)
    (hα : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hψ_nonneg : ∀ p, 0 ≤ ψ p) (hψ_bdd : BddAbove (Set.range ψ))
    (hsol : IsFirstOrderSolution D α ψ τ τMax x₀ x)
    (w : EuclideanSpace ℝ (Fin d)) {R : V}
    (hR : ⟪x R 0, w⟫_ℝ = foInnerMaxAt D x w T τMax 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (timePeriod D T τMax)) :
    foInnerMin D x w T τMax 0 +
        Real.exp (-influenceSup ψ * timePeriod D T τMax) *
          (foInnerMaxAt D x w T τMax 0 - foInnerMin D x w T τMax 0) ≤
      ⟪x R t, w⟫_ℝ := by
  obtain ⟨hx_cont, hx_ac, _, hx_ode⟩ := isFirstOrderSolution_iff.mp hsol
  let K : ℝ := influenceSup ψ
  let m₀ : ℝ := foInnerMin D x w T τMax 0
  let g : ℝ → ℝ := fun s ↦ -⟪x R s, w⟫_ℝ
  have hK_nn : 0 ≤ K := (hψ_nonneg (0, 0)).trans (le_influenceSup hψ_bdd (0, 0))
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
    linarith
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    have heq : g = (innerSL ℝ (-w)) ∘ x R := by
      ext s
      simp [g, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ (-w)).lipschitzWith.comp_absolutelyContinuousOnInterval (hx_ac R t ht.1)
  have hg_deriv : ∀ᵐ s, s ∈ Set.Ioc 0 t →
      HasDerivAt g (-⟪hegselmannKrauseRHS D α ψ τ x R s, w⟫_ℝ) s := by
    filter_upwards [hx_ode R] with s hs hmem
    have hsub := (innerSL ℝ (-w)).hasFDerivAt.comp_hasDerivAt s (hs hmem.1)
    convert hsub using 1
    · ext u; simp [g, real_inner_comm]
    · simp [real_inner_comm]
  have hineq : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      -⟪hegselmannKrauseRHS D α ψ τ x R s, w⟫_ℝ + K * g s ≤ K * (-m₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hself := fo_inner_bounds_zero hN hτMax.le hα hτ hψ_nonneg hψ_bdd hsol T w s
      (by linarith) R
    have hRHS : -⟪hegselmannKrauseRHS D α ψ τ x R s, w⟫_ℝ =
        ∑ j : V, @ite ℝ (j ≠ R) (Classical.dec _)
          (chiIndicator D R j * α R j s * commRateFO ψ τ x R j s *
            (⟪x R s, w⟫_ℝ - ⟪x j (s - τ R j s), w⟫_ℝ)) 0 := by
      rw [hegselmannKrauseRHS_def, alignmentRHS_def, ← inner_neg_right, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjR : j = R
      · simp [hjR]
      · simp only [hjR, ne_eq, not_false_eq_true, ↓reduceIte, real_inner_smul_left,
          inner_neg_right, inner_sub_left]
        ring
    have hterm : ∀ j : V,
        @ite ℝ (j ≠ R) (Classical.dec _)
          (chiIndicator D R j * α R j s * commRateFO ψ τ x R j s *
            (⟪x R s, w⟫_ℝ - ⟪x j (s - τ R j s), w⟫_ℝ)) 0 ≤
        @ite ℝ (j ≠ R) (Classical.dec _) (chiIndicator D R j) 0 *
          (K / ((Fintype.card V : ℝ) - 1) * (⟪x R s, w⟫_ℝ - m₀)) := fun j ↦ by
      by_cases hjR : j = R
      · simp [hjR]
      · simp only [hjR, ne_eq, not_false_eq_true, ↓reduceIte]
        have hdel := (fo_inner_bounds_zero hN hτMax.le hα hτ hψ_nonneg hψ_bdd hsol T w
          (s - τ R j s) (by linarith [(hτ R j s hs0).2]) j).1
        have hcoef_nn : 0 ≤ chiIndicator D R j * α R j s * commRateFO ψ τ x R j s :=
          mul_nonneg (mul_nonneg (chiIndicator_nonneg D R j) (hα R j s hs0).1)
            (commRateFO_nonneg hN hψ_nonneg τ x R j s)
        have hcoef_le : chiIndicator D R j * α R j s * commRateFO ψ τ x R j s ≤
            chiIndicator D R j * (K / ((Fintype.card V : ℝ) - 1)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul (hα R j s hs0).2 (commRateFO_le hN (le_influenceSup hψ_bdd) τ x R j s)
              (commRateFO_nonneg hN hψ_nonneg τ x R j s) zero_le_one).trans_eq (one_mul _))
            (chiIndicator_nonneg D R j)
        have h1 := mul_le_mul_of_nonneg_left (show ⟪x R s, w⟫_ℝ - ⟪x j (s - τ R j s), w⟫_ℝ ≤
          ⟪x R s, w⟫_ℝ - m₀ by linarith) hcoef_nn
        have h2 := mul_le_mul_of_nonneg_right hcoef_le
          (show 0 ≤ ⟪x R s, w⟫_ℝ - m₀ by linarith [hself.1])
        linarith
    have hsum : -⟪hegselmannKrauseRHS D α ψ τ x R s, w⟫_ℝ ≤
        (∑ j : V, @ite ℝ (j ≠ R) (Classical.dec _) (chiIndicator D R j) 0) *
          (K / ((Fintype.card V : ℝ) - 1) * (⟪x R s, w⟫_ℝ - m₀)) := by
      rw [hRHS]
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.sum_mul _ _ _).symm
    have hdeg := mul_le_mul_of_nonneg_right (sum_chiIndicator_ne_le_card_sub_one D R)
      (mul_nonneg (div_nonneg hK_nn hden.le) (show 0 ≤ ⟪x R s, w⟫_ℝ - m₀ by linarith [hself.1]))
    have hsimp : ((Fintype.card V : ℝ) - 1) *
        (K / ((Fintype.card V : ℝ) - 1) * (⟪x R s, w⟫_ℝ - m₀)) = K * (⟪x R s, w⟫_ℝ - m₀) := by
      field_simp [hden.ne']
    have hle_K := hsum.trans (hdeg.trans_eq hsimp)
    dsimp only [g]
    linarith
  have hgr := exp_gronwall_le_of_ac (rhs := fun _ ↦ K * (-m₀)) (c := K) ht.1 hg_ac
    intervalIntegrable_const hg_deriv hineq
  have hint_const : ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) * (K * (-m₀)) =
      (-m₀) * (1 - Real.exp (-K * t)) := by
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun u ↦ (-m₀) * Real.exp (-K * (t - u)))
        (Real.exp (-K * (t - s)) * (K * (-m₀))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -K * (t - u)) K s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-K)
      convert h1.exp.const_mul (-m₀) using 1
      ring
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-K * (t - s)) * (K * (-m₀))) volume 0 t :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  rw [hint_const, sub_zero] at hgr
  have hm_le : m₀ ≤ foInnerMaxAt D x w T τMax 0 :=
    (foInnerMin_le_foInnerMinAt hN hT hτMax.le hx_cont w 0).trans
      (foInnerMinAt_le_foInnerMaxAt hN D x w T τMax 0)
  have hexp_le : Real.exp (-K * timePeriod D T τMax) ≤ Real.exp (-K * t) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2, hK_nn])
  have hmul_le := mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hm_le)
  dsimp only [g] at hgr
  rw [hR] at hgr
  linarith

end FirstOrderErratum

/-! ### Second-order shrinkage and energy proof-step discrepancies -/

section SecondOrderErratum

/-- Compiling counterexample showing `\tilde\Gamma_{n+1} < \Gamma_{n+1}` can reverse when the
period length is below `1`: for `(soWitnessDigraph, soWitnessAlpha, soWitnessPsi, soWitnessTau,
soWitnessPos, soWitnessVel)` (satisfying all standing second-order hypotheses),
`L = \gamma(T+\tau)+\tau = 7/8 < 1`, so `\Gamma_{n+1} < \tilde\Gamma_{n+1}` for every
`n \in \mathbb{N}`. -/
theorem so_gammaTilde_erratum_witness :
    let L : ℝ := timePeriod soWitnessDigraph (1 / 4) (1 / 8)
    L = 7 / 8 ∧ 0 < L ∧ L < 1 ∧
      ∀ n : ℕ,
        soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
            (1 / 8) (n + 1) <
          soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
            (1 / 8) (n + 1) / L := by
  obtain ⟨_, hD, hdiam, _, hPE, _, _, _, _, _, _⟩ := so_pathFinThree_flocking_witness
  have hL_eq : timePeriod soWitnessDigraph (1 / 4) (1 / 8) = 7 / 8 := by
    rw [timePeriod_def, hdiam]; norm_num
  have hN : 2 ≤ Fintype.card (Fin 3) := by decide
  have hτMax : (0 : ℝ) < 1 / 8 := by norm_num
  have hψ_cont : Continuous soWitnessPsi := continuous_const
  have hψ_pos : ∀ r : ℝ, 0 < soWitnessPsi r := fun _ ↦ zero_lt_one
  have hψ_bdd : BddAbove (Set.range soWitnessPsi) := ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩
  have hα_meas : ∀ i j : Fin 3,
      AEStronglyMeasurable (soWitnessAlpha i j) (volume.restrict (Set.Ici 0)) := fun _ _ ↦
    (Continuous.div_const (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) 2).aestronglyMeasurable
  have hα_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → soWitnessAlpha i j t ∈ Set.Icc 0 1 :=
    fun _ _ t _ ↦ by
      rw [soWitnessAlpha_def]
      exact ⟨by linarith [Real.neg_one_le_cos (8 * Real.pi * t)],
        by linarith [Real.cos_le_one (8 * Real.pi * t)]⟩
  refine ⟨hL_eq, by rw [hL_eq]; norm_num, by rw [hL_eq]; norm_num, fun n ↦ ?_⟩
  have hΓ := (soShrinkage_mem_Ioo soWitnessPos soWitnessVel hN hD hτMax hψ_cont hψ_pos hψ_bdd
    hPE hα_meas hα_bdd (n + 1)).1
  rw [hL_eq]
  exact (lt_div_iff₀ (by norm_num)).mpr (by linarith)

/-- Sharp product property replacing `\tilde\Gamma_{n+1} < \Gamma_{n+1}`: unconditionally without
`1 < L`, `\tilde\Gamma_{n+1} L = \Gamma_{n+1} \in (0, 1)`. -/
theorem so_gammaTilde_repaired {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ} (x v : V → ℝ → EuclideanSpace ℝ (Fin d))
    {T τMax αTilde : ℝ} (hN : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) (hτMax : 0 < τMax)
    (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1) (n : ℕ) :
    let L : ℝ := timePeriod D T τMax
    let gammaTilde : ℝ := soShrinkage D ψtilde x v T τMax αTilde (n + 1) / L
    0 < gammaTilde * L ∧ gammaTilde * L < 1 := by
  have hL_pos := timePeriod_pos D hPE.1.le hτMax
  have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd (n + 1)
  dsimp only
  rwa [div_mul_cancel₀ _ hL_pos.ne']

/-- Compiling counterexample to
`\mathcal{E}(n L)(1 - \tilde\Gamma_{n+1} L) = (1 - \Gamma_{n+1}) F_n` at `n = 1`: along
`(soWitnessPos, soWitnessVel)`, `F_1 < \mathcal{E}(L) = F_0`, so equality fails strictly. -/
theorem so_energy_equality_erratum_witness :
    let L : ℝ := timePeriod soWitnessDigraph (1 / 4) (1 / 8)
    soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 1 <
        soEnergyE soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
          (1 / 8) ((1 : ℕ) * L) ∧
      (1 - soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
          (1 / 8) 2) * soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 1 ≠
        soEnergyE soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
          (1 / 8) ((1 : ℕ) * L) *
          (1 - (soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
            (1 / 8) 2 / L) * L) := by
  obtain ⟨hL, hD, _, _, hPE, _, hF0_pos, _, hsol, _, _⟩ := so_pathFinThree_flocking_witness
  have hN : 2 ≤ Fintype.card (Fin 3) := by decide
  have hτMax : (0 : ℝ) < 1 / 8 := by norm_num
  have hψ_cont : Continuous soWitnessPsi := continuous_const
  have hψ_pos : ∀ r : ℝ, 0 < soWitnessPsi r := fun _ ↦ zero_lt_one
  have hψ_bdd : BddAbove (Set.range soWitnessPsi) := ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩
  have hα_meas : ∀ i j : Fin 3,
      AEStronglyMeasurable (soWitnessAlpha i j) (volume.restrict (Set.Ici 0)) := fun _ _ ↦
    (Continuous.div_const (continuous_const.add (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))) 2).aestronglyMeasurable
  have hα_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → soWitnessAlpha i j t ∈ Set.Icc 0 1 :=
    fun _ _ t _ ↦ by
      rw [soWitnessAlpha_def]
      exact ⟨by linarith [Real.neg_one_le_cos (8 * Real.pi * t)],
        by linarith [Real.cos_le_one (8 * Real.pi * t)]⟩
  have hτ_bdd : ∀ i j : Fin 3, ∀ t : ℝ, 0 ≤ t → soWitnessTau i j t ∈ Set.Icc 0 (1 / 8 : ℝ) :=
    fun _ _ _ _ ↦ by rw [soWitnessTau_def]; norm_num
  have hE1 : soEnergyE soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4) (1 / 8)
      (1 / 8) ((1 : ℕ) * timePeriod soWitnessDigraph (1 / 4) (1 / 8)) =
      soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 := by
    rw [soEnergyE_nat_mul soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel
      hPE.1.le hτMax (1 / 8) le_rfl, soEnergyNode_one]
  have hΓ1 := soShrinkage_mem_Ioo soWitnessPos soWitnessVel hN hD hτMax hψ_cont hψ_pos hψ_bdd
    hPE hα_meas hα_bdd 1
  have hΓ2 := soShrinkage_mem_Ioo soWitnessPos soWitnessVel hN hD hτMax hψ_cont hψ_pos hψ_bdd
    hPE hα_meas hα_bdd 2
  have hshrink := soVelPeriodDiam_succ_le_shrink hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ_bdd hsol 0
  have hF1_lt : soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 1 <
      soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 := by
    have : (1 - soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4)
        (1 / 8) (1 / 8) 1) * soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 <
        soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 := by
      nlinarith [hΓ1.1, hF0_pos]
    exact hshrink.trans_lt this
  have hL_pos := timePeriod_pos soWitnessDigraph hPE.1.le hτMax
  refine ⟨hE1 ▸ hF1_lt, ?_⟩
  rw [hE1, div_mul_cancel₀ _ hL_pos.ne']
  have hne : (1 - soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4)
      (1 / 8) (1 / 8) 2) * soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 1 <
      soVelPeriodDiam soWitnessDigraph (1 / 4) (1 / 8) soWitnessVel 0 *
        (1 - soShrinkage soWitnessDigraph soWitnessPsi soWitnessPos soWitnessVel (1 / 4)
          (1 / 8) (1 / 8) 2) := by
    nlinarith [hF1_lt, hΓ2.2]
  exact hne.ne

/-- Sharp inequality replacing `\mathcal{E}(n L)(1 - \tilde\Gamma_{n+1} L) =
(1 - \Gamma_{n+1}) F_n`: for every `n \ge 1`,
`F_{n+1} \le (1 - \Gamma_{n+1}) F_n \le \mathcal{E}(n L)(1 - \tilde\Gamma_{n+1} L)`. -/
theorem so_energy_inequality_repaired {V : Type*} {d : ℕ} [Fintype V] {D : Digraph V}
    {α : V → V → ℝ → ℝ} {ψtilde : ℝ → ℝ} {τ : V → V → ℝ → ℝ} {T τMax αTilde : ℝ}
    {x₀ v₀ x v : V → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ Fintype.card V) (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hτMax : 0 < τMax) (hψ_cont : Continuous ψtilde) (hψ_pos : ∀ r : ℝ, 0 < ψtilde r)
    (hψ_bdd : BddAbove (Set.range ψtilde)) (hPE : PersistenceExcitation D α T αTilde)
    (hα_meas : ∀ i j : V, AEStronglyMeasurable (α i j) (volume.restrict (Set.Ici 0)))
    (hα_bdd : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → α i j t ∈ Set.Icc 0 1)
    (hτ : ∀ i j : V, ∀ t : ℝ, 0 ≤ t → τ i j t ∈ Set.Icc 0 τMax)
    (hsol : IsSecondOrderSolution D α ψtilde τ τMax x₀ v₀ x v)
    {n : ℕ} (hn : 1 ≤ n) :
    soVelPeriodDiam D T τMax v (n + 1) ≤
        (1 - soShrinkage D ψtilde x v T τMax αTilde (n + 1)) * soVelPeriodDiam D T τMax v n ∧
      (1 - soShrinkage D ψtilde x v T τMax αTilde (n + 1)) * soVelPeriodDiam D T τMax v n ≤
        soEnergyE D ψtilde x v T τMax αTilde ((n : ℝ) * timePeriod D T τMax) *
          (1 - (soShrinkage D ψtilde x v T τMax αTilde (n + 1) / timePeriod D T τMax) *
            timePeriod D T τMax) := by
  have hL_pos := timePeriod_pos D hPE.1.le hτMax
  have hΓ := soShrinkage_mem_Ioo x v hN hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas hα_bdd (n + 1)
  have hshrink := soVelPeriodDiam_succ_le_shrink hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol n
  have hnode := soVelPeriodDiam_le_soEnergyNode hN hL hD hτMax hψ_cont hψ_pos hψ_bdd hPE hα_meas
    hα_bdd hτ hsol n
  rw [soEnergyE_nat_mul D ψtilde x v hPE.1.le hτMax αTilde hn, div_mul_cancel₀ _ hL_pos.ne']
  exact ⟨hshrink, by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnode (sub_nonneg.mpr hΓ.2.le)⟩

end SecondOrderErratum

end CuckerSmaleNonUniversal

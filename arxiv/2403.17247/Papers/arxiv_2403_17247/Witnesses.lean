module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17247.Defs
public import Papers.arxiv_2403_17247.UpdateCount
public import Papers.arxiv_2403_17247.MarkovProperties
public import Papers.arxiv_2403_17247.MomentBounds
public import Papers.arxiv_2403_17247.BiasBoundSteps
public import Papers.arxiv_2403_17247.BiasBound
public import Papers.arxiv_2403_17247.Convergence
public import Papers.arxiv_2403_17247.LinearSpeedup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Joint Intended-Domain Witnesses and Errata Counterexamples (`\label{sec:sim}`, Theorem 1)

1. Constructs a non-degenerate 3-agent linear stochastic approximation / temporal-difference (TD)
   learning system on `EuclideanSpace ℝ (Fin 2)` (`\label{sec:sim}`) over the product probability
   space `Ω = Fin 3 → ℕ → Bool` equipped with independent uniform Bernoulli observation chains,
   non-zero initialization $\boldsymbol{\theta}_0 = \mathbf{e}_0 \ne \boldsymbol{\theta}^* = 0$,
   and an unbounded straggler schedule ($\tau_{0,k} = \tau_{1,k} = 0$,
   $\tau_{2,T-1} = T \to \infty$ with $\tau_{\mathrm{avg}}(T) = 1/3$), instantiating
   `dasa_convergence` and `dasa_linear_speedup` end-to-end.
2. Constructs two compiling counterexamples on genuine 2-agent symmetric Bernoulli Markov chains
   satisfying all standing assumptions (`IsStrongMonotoneDrift`, `IsLipschitzNoisyOperator`,
   `IsDasaMarkovObservations`), witnessing why random quorum selection $\mathcal{I}_k(\omega)$
   in Lemma 2 (`mainv2.tex:466-470`) and random gating/quorum conditioning in Lemma 5
   (`mainv2.tex:666-688`) cannot be pulled outside expectations without accounting for
   $\omega$-measurability.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2403_17247

/-! ### Two-Dimensional Linear SA / TD-Learning Operator (`\label{sec:sim}`) -/

/-- Two-dimensional linear stochastic approximation / TD-learning noisy operator
$\mathbf{g}(\boldsymbol{\theta}, o) = -\boldsymbol{\theta} + \alpha^2 s(o)\mathbf{e}_0$ on
`EuclideanSpace ℝ (Fin 2)` with binary observation $o \in \mathrm{Bool}$ and step size
$\alpha \in (0, 1]$ (`\label{sec:sim}`). -/
noncomputable def tdLinearOperator (α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (o : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  -θ + (α ^ 2 * (if o then (1 : ℝ) else (-1 : ℝ))) • EuclideanSpace.single (0 : Fin 2) 1

/-- Mean drift $\bar{\mathbf{g}}(\boldsymbol{\theta}) = -\boldsymbol{\theta}$ of
`tdLinearOperator` under symmetric Bernoulli observations. -/
noncomputable def tdLinearMeanDrift (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -θ

/-- Borel measurable space on `EuclideanSpace ℝ (Fin 2)`. -/
local instance instMeasurableSpaceTdEuclidean2 : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel _

local instance instBorelSpaceTdEuclidean2 : BorelSpace (EuclideanSpace ℝ (Fin 2)) :=
  ⟨rfl⟩

private lemma norm_td_basis0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp

private lemma tdLinearOperator_measurable (α : ℝ) :
    Measurable (Function.uncurry (tdLinearOperator α)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ -p.1) :=
    continuous_neg.measurable.comp measurable_fst
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
      (α ^ 2 * (if p.2 then (1 : ℝ) else (-1 : ℝ))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have hcoeff : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
        α ^ 2 * (if p.2 then (1 : ℝ) else (-1 : ℝ))) :=
      (measurable_of_countable (fun b : Bool ↦ α ^ 2 * (if b then (1 : ℝ) else (-1 : ℝ)))).comp
        measurable_snd
    exact hcoeff.smul_const _
  exact h1.add h2

/-- Strong monotonicity ($\mu = 1 > 0$) of `tdLinearMeanDrift` around $\boldsymbol{\theta}^* = 0$.
-/
theorem tdLinearMeanDrift_strongMonotone :
    IsStrongMonotoneDrift tdLinearMeanDrift 0 1 := by
  refine IsStrongMonotoneDrift.mk' (by simp [tdLinearMeanDrift]) zero_lt_one fun θ ↦ ?_
  simp only [tdLinearMeanDrift, sub_zero, neg_zero, inner_neg_right,
    real_inner_self_eq_norm_sq]
  linarith

/-- Lipschitz continuity ($L = 1$) and linear noise growth ($\sigma = 1$) of
`tdLinearOperator α` for $0 \le \alpha \le 1$. -/
theorem tdLinearOperator_lipschitzNoisy {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsLipschitzNoisyOperator (tdLinearOperator α) 1 1 := by
  refine IsLipschitzNoisyOperator.mk' zero_lt_one (le_refl 1) ?_ ?_
  · intro θ₁ θ₂ o
    have hsub : tdLinearOperator α θ₁ o - tdLinearOperator α θ₂ o = -(θ₁ - θ₂) := by
      dsimp [tdLinearOperator]
      abel
    rw [hsub, norm_neg, one_mul]
  · intro θ o
    dsimp [tdLinearOperator]
    have hαsq : α ^ 2 ≤ 1 := by nlinarith
    have hunit :
        ‖(α ^ 2 * (if o then (1 : ℝ) else (-1 : ℝ))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
      rw [norm_smul, norm_td_basis0, Real.norm_eq_abs, mul_one, abs_mul, abs_sq]
      have hsign : |if o then (1 : ℝ) else (-1 : ℝ)| = 1 := by split_ifs <;> norm_num
      rw [hsign, mul_one]
      exact hαsq
    calc
      ‖-θ + (α ^ 2 * (if o then (1 : ℝ) else (-1 : ℝ))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
          ≤ ‖-θ‖ +
              ‖(α ^ 2 * (if o then (1 : ℝ) else (-1 : ℝ))) •
                EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
            norm_add_le _ _
      _ ≤ 1 * (‖θ‖ + 1) := by rw [norm_neg]; linarith

/-! ### Multi-Agent Bernoulli Markov Chain Construction (`Fin N → ℕ → Bool`) -/

/-- Symmetric Bernoulli(1/2) stationary law on `Bool`. -/
noncomputable def tdStateMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureTdState : IsProbabilityMeasure tdStateMeasure :=
  ⟨by simp [tdStateMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Constant transition kernel on `Bool` with stationary distribution `tdStateMeasure`. -/
noncomputable def tdStateKernel : Kernel Bool Bool :=
  Kernel.const Bool tdStateMeasure

instance instIsMarkovKernelTdState : IsMarkovKernel tdStateKernel :=
  ⟨fun _ ↦ instIsProbabilityMeasureTdState⟩

/-- Canonical Markov-chain path law for a single agent with initial distribution `tdStateMeasure`
and transition kernel `tdStateKernel`. -/
noncomputable def tdAgentPathMeasure : Measure (ℕ → Bool) :=
  TauCeti.Probability.markovChainLaw tdStateMeasure tdStateKernel

instance instIsProbabilityMeasureTdAgentPath : IsProbabilityMeasure tdAgentPathMeasure := by
  unfold tdAgentPathMeasure
  infer_instance

/-- Product sample space $\Omega_N = \mathrm{Fin}\,N \to \mathbb{N} \to \mathrm{Bool}$ for $N$
independent observation chains. -/
abbrev tdSampleSpaceN (N : ℕ) := Fin N → ℕ → Bool

/-- Product probability measure $P_N = \bigotimes_{i=0}^{N-1} \mathbb{P}_{\mathrm{chain}}$ on
`tdSampleSpaceN N`. -/
noncomputable def tdProbMeasureN (N : ℕ) : Measure (tdSampleSpaceN N) :=
  Measure.pi (fun _ : Fin N ↦ tdAgentPathMeasure)

instance instIsProbabilityMeasureTdProbN (N : ℕ) : IsProbabilityMeasure (tdProbMeasureN N) := by
  unfold tdProbMeasureN
  infer_instance

/-- Observation process $o_{i, t}(\omega) = \omega(i, \max(t, 0))$ on `tdSampleSpaceN N`. -/
def tdObsN {N : ℕ} (i : Fin N) (t : ℤ) (ω : tdSampleSpaceN N) : Bool :=
  ω i t.toNat

private lemma tdObsN_coord_stronglyMeasurable {N : ℕ} (i : Fin N) (n : ℕ) :
    StronglyMeasurable (fun ω : tdSampleSpaceN N ↦ ω i n) := by
  have hm : Measurable (fun ω : tdSampleSpaceN N ↦ ω i n) :=
    Measurable.comp (measurable_pi_apply n) (measurable_pi_apply i)
  exact hm.stronglyMeasurable

/-- Natural history filtration $\mathcal{F}_{i, n} = \sigma(o_{i,0}, \dots, o_{i,n})$ of agent
$i \in \mathrm{Fin}\,N$. -/
noncomputable def tdFiltrationN {N : ℕ} (i : Fin N) :
    Filtration ℕ (inferInstance : MeasurableSpace (tdSampleSpaceN N)) :=
  Filtration.natural (fun n (ω : tdSampleSpaceN N) ↦ ω i n) (tdObsN_coord_stronglyMeasurable i)

private lemma tdStateKernel_pow {m : ℕ} (hm : 1 ≤ m) (x : Bool) :
    (tdStateKernel ^ m) x = tdStateMeasure := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing x with
  | zero => simp [tdStateKernel]
  | succ d ih =>
    rw [Nat.add_comm 1 (d + 1), pow_add, pow_one]
    change (((tdStateKernel ^ (d + 1)) ∘ₖ tdStateKernel) x) = tdStateMeasure
    rw [Kernel.comp_apply]
    have heq : ⇑(tdStateKernel ^ (d + 1)) = fun _ : Bool ↦ tdStateMeasure :=
      funext fun y ↦ by rw [Nat.add_comm d 1]; exact ih y (by omega)
    rw [heq, Measure.bind_const, measure_univ, one_smul]

/-- Each agent's observation sequence is a homogeneous Markov chain with transition kernel
`tdStateKernel` relative to `tdFiltrationN i`. -/
theorem tdObsN_isMarkovChain {N : ℕ} (i : Fin N) :
    TauCeti.Probability.IsMarkovChain (tdFiltrationN i)
      (fun n ω ↦ tdObsN i (n : ℤ) ω) tdStateKernel (tdProbMeasureN N) := by
  have hmp : MeasurePreserving (fun ω : tdSampleSpaceN N ↦ ω i)
      (tdProbMeasureN N) tdAgentPathMeasure :=
    measurePreserving_eval (fun _ : Fin N ↦ tdAgentPathMeasure) i
  have hlaw : HasLaw (fun ω n ↦ ω i n) tdAgentPathMeasure (tdProbMeasureN N) :=
    ⟨(measurable_pi_apply i : Measurable (fun ω : tdSampleSpaceN N ↦ ω i)).aemeasurable,
      hmp.map_eq⟩
  have hmc := ((TauCeti.Probability.hasLaw_markovChainLaw_iff_isMarkovChain_natural
    (κ := tdStateKernel) tdStateMeasure (tdObsN_coord_stronglyMeasurable i)).mp hlaw).2
  have heq : (fun (n : ℕ) (ω : tdSampleSpaceN N) ↦ ω i n) =
      (fun (n : ℕ) (ω : tdSampleSpaceN N) ↦ tdObsN i (n : ℤ) ω) :=
    funext fun n ↦ funext fun ω ↦ by simp [tdObsN]
  exact heq ▸ hmc

/-- The $N$ agents' observation filtrations are mutually independent under `tdProbMeasureN N`. -/
theorem tdFiltrationN_iIndep (N : ℕ) :
    ProbabilityTheory.iIndep (fun i : Fin N ↦ ⨆ n : ℕ, tdFiltrationN i n) (tdProbMeasureN N) := by
  have hind_paths : ProbabilityTheory.iIndepFun
      (fun i (ω : tdSampleSpaceN N) ↦ ω i) (tdProbMeasureN N) :=
    iIndepFun_pi (X := fun _ : Fin N ↦ (id : (ℕ → Bool) → (ℕ → Bool)))
      (fun _ ↦ aemeasurable_id)
  refine ProbabilityTheory.iIndep_of_iIndep_of_le hind_paths.iIndep fun i ↦ iSup_le fun n ↦ ?_
  have hle_nat : tdFiltrationN i n ≤
      MeasurableSpace.comap (fun ω : tdSampleSpaceN N ↦ ω i) inferInstance := by
    dsimp [tdFiltrationN]
    rw [Filtration.natural_eq_comap_prefix]
    intro s hs
    rcases hs with ⟨U, hU, rfl⟩
    refine ⟨(fun w : ℕ → Bool ↦ fun j : Fin (n + 1) ↦ w j.1) ⁻¹' U, ?_, rfl⟩
    exact hU.preimage (Measurable.of_eval fun j : Fin (n + 1) ↦ measurable_pi_apply j.1)
  exact hle_nat

/-- `tdObsN` has operator mixing time $\tau_{\mathrm{mix}} = 1$ with respect to
`tdLinearOperator α` and `tdLinearMeanDrift` for every $N$ and every $\alpha \in \mathbb{R}$. -/
theorem tdObsN_hasOperatorMixingTime (N : ℕ) (α : ℝ) :
    HasOperatorMixingTime (tdProbMeasureN N) (tdLinearOperator α) tdLinearMeanDrift
      tdObsN (fun i t ↦ tdFiltrationN i t.toNat) α 1 1 := by
  refine HasOperatorMixingTime.mk' (E := EuclideanSpace ℝ (Fin 2))
    (fun i t ↦ (tdFiltrationN i).le t.toNat) ?_ ?_ ?_
  · intro θ i t
    have hm : AEStronglyMeasurable (fun ω ↦ tdLinearOperator α θ (tdObsN i t ω))
        (tdProbMeasureN N) := by
      have ho : Measurable (tdObsN i t) :=
        (measurable_pi_apply t.toNat).comp (measurable_pi_apply i)
      exact ((tdLinearOperator_measurable α).comp (measurable_const.prodMk ho)).aestronglyMeasurable
    refine ⟨hm, .of_bounded (C := ‖θ‖ + α ^ 2) (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp [tdLinearOperator]
    calc
      ‖-θ + (α ^ 2 * (if tdObsN i t ω then (1 : ℝ) else (-1 : ℝ))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
          ≤ ‖-θ‖ + ‖(α ^ 2 * (if tdObsN i t ω then (1 : ℝ) else (-1 : ℝ))) •
              EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
      _ = ‖θ‖ + α ^ 2 := by
          rw [norm_neg, norm_smul, norm_td_basis0, Real.norm_eq_abs, mul_one, abs_mul, abs_sq]
          split_ifs <;> norm_num
  · intro θ i t tBar htBar ht
    have hk : 1 ≤ t.toNat - tBar.toNat := by
      have : (1 : ℤ) ≤ t - tBar := ht
      omega
    have ht_eq : t.toNat = tBar.toNat + (t.toNat - tBar.toNat) := by omega
    have hcoord : ∀ j : Fin 2, ∀ᵐ ω ∂tdProbMeasureN N,
        ((tdProbMeasureN N)[fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω') |
          tdFiltrationN i tBar.toNat] ω) j = (tdLinearMeanDrift θ) j := by
      intro j
      let f : Bool → ℝ := fun b ↦ (tdLinearOperator α θ b) j
      have hf_meas : Measurable f := measurable_of_countable f
      have hf_bdd : ∃ C : ℝ, ∀ b : Bool, ‖f b‖ ≤ C := by
        refine ⟨‖θ‖ + α ^ 2, fun b ↦ ?_⟩
        have h1 : ‖(tdLinearOperator α θ b) j‖ ≤ ‖tdLinearOperator α θ b‖ :=
          PiLp.norm_apply_le _ j
        have h2 : ‖tdLinearOperator α θ b‖ ≤ ‖θ‖ + α ^ 2 := by
          dsimp [tdLinearOperator]
          calc
            ‖-θ + (α ^ 2 * (if b then (1 : ℝ) else (-1 : ℝ))) •
                EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
                ≤ ‖-θ‖ + ‖(α ^ 2 * (if b then (1 : ℝ) else (-1 : ℝ))) •
                    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
            _ = ‖θ‖ + α ^ 2 := by
                rw [norm_neg, norm_smul, norm_td_basis0, Real.norm_eq_abs, mul_one,
                  abs_mul, abs_sq]
                split_ifs <;> norm_num
        linarith
      have hmc := (tdObsN_isMarkovChain i).condExp_add
        tBar.toNat (t.toNat - tBar.toNat) hf_meas hf_bdd
      have hint_vec : Integrable (fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω'))
          (tdProbMeasureN N) := by
        have hm : AEStronglyMeasurable
            (fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω')) (tdProbMeasureN N) := by
          have ho : Measurable (tdObsN i t) :=
            (measurable_pi_apply t.toNat).comp (measurable_pi_apply i)
          exact ((tdLinearOperator_measurable α).comp
            (measurable_const.prodMk ho)).aestronglyMeasurable
        refine ⟨hm, .of_bounded (C := ‖θ‖ + α ^ 2) (Eventually.of_forall fun ω' ↦ ?_)⟩
        dsimp [tdLinearOperator]
        calc
          ‖-θ + (α ^ 2 * (if tdObsN i t ω' then (1 : ℝ) else (-1 : ℝ))) •
              EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
              ≤ ‖-θ‖ + ‖(α ^ 2 * (if tdObsN i t ω' then (1 : ℝ) else (-1 : ℝ))) •
                  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
          _ = ‖θ‖ + α ^ 2 := by
              rw [norm_neg, norm_smul, norm_td_basis0, Real.norm_eq_abs, mul_one,
                abs_mul, abs_sq]
              split_ifs <;> norm_num
      have hproj := ContinuousLinearMap.comp_condExp_comm (m := tdFiltrationN i tBar.toNat)
        hint_vec (EuclideanSpace.proj (𝕜 := ℝ) j)
      have hmean : ∫ y, f y ∂tdStateMeasure = (tdLinearMeanDrift θ) j := by
        have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
        have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
        dsimp [f, tdStateMeasure, tdLinearOperator, tdLinearMeanDrift]
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        fin_cases j <;> simp <;> ring
      filter_upwards [hproj, hmc] with ω hp hm
      have hp' : ((tdProbMeasureN N)[fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω') |
          tdFiltrationN i tBar.toNat] ω) j =
          (tdProbMeasureN N)[fun ω' ↦ f (tdObsN i t ω') | tdFiltrationN i tBar.toNat] ω := hp
      have hm' : (tdProbMeasureN N)[fun ω' ↦ f (tdObsN i (t.toNat : ℤ) ω') |
          tdFiltrationN i tBar.toNat] ω =
          ∫ y, f y ∂(tdStateKernel ^ (t.toNat - tBar.toNat))
            (tdObsN i (tBar.toNat : ℤ) ω) := by
        rw [← ht_eq] at hm
        exact hm
      have hobs_t : (fun ω' ↦ f (tdObsN i t ω')) = (fun ω' ↦ f (tdObsN i (t.toNat : ℤ) ω')) := by
        ext ω'; dsimp [tdObsN]
      rw [hp', hobs_t, hm', tdStateKernel_pow hk, hmean]
    have hall : ∀ᵐ ω ∂tdProbMeasureN N, ∀ j : Fin 2,
        ((tdProbMeasureN N)[fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω') |
          tdFiltrationN i tBar.toNat] ω) j = (tdLinearMeanDrift θ) j :=
      ae_all_iff.mpr hcoord
    filter_upwards [hall] with ω hω
    have heq_vec : (tdProbMeasureN N)[fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω') |
        tdFiltrationN i tBar.toNat] ω = tdLinearMeanDrift θ := by
      ext j
      exact hω j
    rw [heq_vec, sub_self, norm_zero]
    positivity
  · intro θ i t ht
    have ht0 : t.toNat = 0 := by omega
    have ho : StronglyMeasurable[tdFiltrationN i 0] (tdObsN i t) := by
      have hle : MeasurableSpace.comap (fun ω : tdSampleSpaceN N ↦ ω i 0) inferInstance ≤
          tdFiltrationN i 0 :=
        le_iSup₂ (f := fun (j : ℕ) (_ : j ≤ 0) ↦
          MeasurableSpace.comap (fun ω : tdSampleSpaceN N ↦ ω i j) inferInstance) 0 le_rfl
      have h0 : Measurable[tdFiltrationN i 0] (fun ω : tdSampleSpaceN N ↦ ω i 0) :=
        (comap_measurable (fun ω : tdSampleSpaceN N ↦ ω i 0)).mono hle le_rfl
      have heq : tdObsN i t = fun ω : tdSampleSpaceN N ↦ ω i 0 := by
        ext ω; dsimp [tdObsN]; rw [ht0]
      rw [heq]
      exact h0.stronglyMeasurable
    have hm : StronglyMeasurable[tdFiltrationN i 0]
        (fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω')) :=
      (tdLinearOperator_measurable α).stronglyMeasurable.comp_measurable
        (measurable_const.prodMk ho.measurable)
    have hint_t : Integrable (fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω'))
        (tdProbMeasureN N) := by
      have hm_amb : AEStronglyMeasurable
          (fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω')) (tdProbMeasureN N) :=
        hm.aestronglyMeasurable.mono ((tdFiltrationN i).le 0)
      refine ⟨hm_amb, .of_bounded (C := ‖θ‖ + α ^ 2) (Eventually.of_forall fun ω' ↦ ?_)⟩
      dsimp [tdLinearOperator]
      calc
        ‖-θ + (α ^ 2 * (if tdObsN i t ω' then (1 : ℝ) else (-1 : ℝ))) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
            ≤ ‖-θ‖ + ‖(α ^ 2 * (if tdObsN i t ω' then (1 : ℝ) else (-1 : ℝ))) •
                EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖θ‖ + α ^ 2 := by
            rw [norm_neg, norm_smul, norm_td_basis0, Real.norm_eq_abs, mul_one, abs_mul, abs_sq]
            split_ifs <;> norm_num
    have hce : (tdProbMeasureN N)[fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω') |
        tdFiltrationN i 0] =
        fun ω' ↦ tdLinearOperator α θ (tdObsN i t ω') :=
      condExp_of_stronglyMeasurable ((tdFiltrationN i).le 0) hm hint_t
    refine Eventually.of_forall fun ω ↦ ?_
    rw [show (0 : ℤ).toNat = 0 from rfl, hce]
    dsimp [tdLinearOperator, tdLinearMeanDrift]
    have hdiff : -θ + (α ^ 2 * (if tdObsN i t ω then (1 : ℝ) else (-1 : ℝ))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (-θ) =
        (α ^ 2 * (if tdObsN i t ω then (1 : ℝ) else (-1 : ℝ))) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by abel
    rw [hdiff, norm_smul, norm_td_basis0, Real.norm_eq_abs, mul_one, abs_mul, abs_sq]
    have hunit : |if tdObsN i t ω then (1 : ℝ) else (-1 : ℝ)| = 1 := by
      split_ifs <;> norm_num
    rw [hunit, mul_one]
    nlinarith [norm_nonneg θ, sq_nonneg α]

/-- Full `IsDasaMarkovObservations` certificate for the $N$-agent linear SA / TD-learning
system. -/
theorem tdObsN_isDasaMarkovObservations (N : ℕ) (α : ℝ) :
    IsDasaMarkovObservations (tdProbMeasureN N) (tdLinearOperator α) tdLinearMeanDrift
      tdObsN tdFiltrationN (fun _ ↦ tdStateKernel) α 1 1 :=
  IsDasaMarkovObservations.mk' tdObsN_isMarkovChain (fun _ _ _ ↦ rfl)
    (tdFiltrationN_iIndep N) (tdObsN_hasOperatorMixingTime N α)

/-! ### Three-Agent Unbounded-Straggler End-to-End Witness (`\label{sec:sim}`, Theorem 1) -/

/-- Three-agent delay schedule with two responsive agents ($\tau_{0,k} = \tau_{1,k} = 0$) and one
unboundedly delayed straggler ($\tau_{2, T} = T \to \infty$), achieving
$\tau_{\mathrm{avg}}(T) = 1/3$ for every $T \ge 1$. -/
def td3StragglerDelay (T : ℕ) (i : Fin 3) (k : ℕ) : ℕ :=
  if i = 2 ∧ k = T then T else 0

/-- Under `td3StragglerDelay T` ($T \ge 1$), the straggler delay reaches $\tau_{2, T} = T \to
\infty$, while the time-averaged delay stays bounded: $\tau_{\mathrm{avg}}(T) = 1/3$. -/
theorem td3StragglerDelay_avgDelay {T : ℕ} (hT : 1 ≤ T) :
    td3StragglerDelay T 2 T = T ∧ avgDelay (td3StragglerDelay T) T = 1 / 3 := by
  refine ⟨by dsimp [td3StragglerDelay]; simp, ?_⟩
  rw [avgDelay_def]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ k ∈ Finset.Icc 1 T, ∑ i : Fin 3, (td3StragglerDelay T i k : ℝ) = (T : ℝ) := by
    have hinner : ∀ k : ℕ, ∑ i : Fin 3, (td3StragglerDelay T i k : ℝ) =
        if k = T then (T : ℝ) else 0 := by
      intro k
      rw [Fin.sum_univ_three]
      simp [td3StragglerDelay]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_Icc]
    simp [hT]
  rw [hsum]
  push_cast
  field_simp

private lemma td3_dasaOrder_eq_id {d : Fin 3 → ℝ} (hd0 : d 0 = 0) (hd1 : d 1 = 0)
    (hd2 : 0 ≤ d 2) :
    dasaOrder d = Equiv.refl (Fin 3) := by
  have hlex := dasaOrder_lex_monotone d
  have hord0 : dasaOrder d 0 = 0 := by
    have hp : (dasaOrder d).symm 0 = 0 := by
      by_contra hne
      have hpos : (0 : Fin 3) < (dasaOrder d).symm 0 := Fin.pos_of_ne_zero hne
      have hstrict := hlex (le_of_lt hpos)
      dsimp only at hstrict
      rw [Equiv.apply_symm_apply] at hstrict
      rcases Prod.Lex.toLex_le_toLex.mp hstrict with hlt | ⟨_, hidx⟩
      · generalize hx : dasaOrder d 0 = x at hlt
        fin_cases x <;> simp_all
        linarith
      · have hne0 : dasaOrder d 0 ≠ 0 := fun h0 ↦ hne ((dasaOrder d).injective (by simp [h0]))
        exact not_le_of_gt (Fin.pos_of_ne_zero hne0) hidx
    exact ((Equiv.symm_apply_eq _).mp hp).symm
  have hord1 : dasaOrder d 1 = 1 := by
    have hne0 : dasaOrder d 1 ≠ 0 := by
      rw [← hord0]; exact (dasaOrder d).injective.ne (by decide)
    have hne2 : dasaOrder d 1 ≠ 2 := by
      intro h2
      have hlast : dasaOrder d 2 = 1 := by
        have h2_ne0 : dasaOrder d 2 ≠ 0 := by
          rw [← hord0]; exact (dasaOrder d).injective.ne (by decide)
        have h2_ne2 : dasaOrder d 2 ≠ 2 := by
          intro h2'
          exact (dasaOrder d).injective.ne (by decide : (1 : Fin 3) ≠ 2) (h2.trans h2'.symm)
        ext
        have hlt := (dasaOrder d 2).isLt
        have hv0 : (dasaOrder d 2).val ≠ 0 := Fin.val_ne_of_ne h2_ne0
        have hv2 : (dasaOrder d 2).val ≠ 2 := Fin.val_ne_of_ne h2_ne2
        omega
      have hstrict := hlex (by decide : (1 : Fin 3) ≤ 2)
      dsimp only at hstrict
      rw [h2, hlast] at hstrict
      rcases Prod.Lex.toLex_le_toLex.mp hstrict with hlt | ⟨_, hidx⟩
      · linarith
      · exact not_le_of_gt (by decide : (1 : Fin 3) < 2) hidx
    ext
    have hlt := (dasaOrder d 1).isLt
    have hv0 : (dasaOrder d 1).val ≠ 0 := Fin.val_ne_of_ne hne0
    have hv2 : (dasaOrder d 1).val ≠ 2 := Fin.val_ne_of_ne hne2
    omega
  have hord2 : dasaOrder d 2 = 2 := by
    have h2_ne0 : dasaOrder d 2 ≠ 0 := by
      rw [← hord0]; exact (dasaOrder d).injective.ne (by decide)
    have h2_ne1 : dasaOrder d 2 ≠ 1 := by
      rw [← hord1]; exact (dasaOrder d).injective.ne (by decide)
    ext
    have hlt := (dasaOrder d 2).isLt
    have hv0 : (dasaOrder d 2).val ≠ 0 := Fin.val_ne_of_ne h2_ne0
    have hv1 : (dasaOrder d 2).val ≠ 1 := Fin.val_ne_of_ne h2_ne1
    omega
  exact Equiv.ext fun i ↦ by fin_cases i <;> simp [hord0, hord1, hord2]

private lemma td3_activeSet_eq_pair {d : Fin 3 → ℝ} (hd0 : d 0 = 0) (hd1 : d 1 = 0)
    (hd2 : 0 ≤ d 2) :
    dasaActiveSet 3 d = ({0, 1} : Finset (Fin 3)) := by
  have hq : dasaQuota 3 = 2 := by rw [dasaQuota_def]
  rw [dasaActiveSet_def, td3_dasaOrder_eq_id hd0 hd1 hd2]
  ext i
  fin_cases i <;> simp [hq]

private lemma td3_indicator_eq_one {α : ℝ} (hα : 0 ≤ α) {d : Fin 3 → ℝ}
    (hd0 : d 0 = 0) (hd1 : d 1 = 0) (hd2 : 0 ≤ d 2) :
    dasaIndicator (by omega : 1 ≤ 3) (dasaThreshold α 3) d = 1 := by
  rw [dasaIndicator_eq_one_iff, dasaMedianIdx_def, td3_dasaOrder_eq_id hd0 hd1 hd2]
  have hq : dasaQuota 3 = 2 := by rw [dasaQuota_def]
  have hidx : (⟨dasaQuota 3 - 1, by
      have := dasaQuota_pos (by omega : 1 ≤ 3)
      have := dasaQuota_le (by omega : 1 ≤ 3)
      omega⟩ : Fin 3) = 1 := by
    ext; simp [hq]
  rw [hidx, Equiv.refl_apply, hd1]
  exact dasaThreshold_nonneg hα 3

/-- Joint intended-domain non-vacuity witness (`\label{sec:sim}`, Lemma 1 `\label{th:lemmaAtleast}`,
Theorem 1 `\label{th:main}`, and linear speedup eq. 359): instantiates `dasa_convergence` and
`dasa_linear_speedup` end-to-end on the 3-agent Markovian linear SA / TD-learning system with
non-zero initialization $\boldsymbol{\theta}_0 = \mathbf{e}_0 \ne \boldsymbol{\theta}^* = 0$
and unbounded straggler delay $\tau_{2, T} = T \to \infty$ ($\tau_{\mathrm{avg}}(T) = 1/3$). -/
theorem td3_unbounded_straggler_witness (T : ℕ) (hT : 1 ≤ T)
    (hT_large : 32 / 3 * Real.log (3 * (T : ℝ)) * 960 ≤ (T : ℝ)) :
    let α := 8 * (avgDelay (td3StragglerDelay T) T + 1) *
      Real.log ((3 : ℝ) * (T : ℝ)) / (1 * (T : ℝ))
    let θInit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    IsStrongMonotoneDrift tdLinearMeanDrift 0 1 ∧
      IsLipschitzNoisyOperator (tdLinearOperator α) 1 1 ∧
      IsDasaMarkovObservations (tdProbMeasureN 3) (tdLinearOperator α) tdLinearMeanDrift
        tdObsN tdFiltrationN (fun _ ↦ tdStateKernel) α 1 1 ∧
      td3StragglerDelay T 2 T = T ∧
      avgDelay (td3StragglerDelay T) T = 1 / 3 ∧
      ‖θInit - 0‖ = 1 ∧
      ∫ ω, iterError
        (dasaIterate (by omega : 1 ≤ 3) (tdLinearOperator α) α
          (fun i j ↦ tdObsN i j ω) (td3StragglerDelay T) θInit) 0 T ^ 2 ∂tdProbMeasureN 3 ≤
        1 ^ 2 / ((3 : ℝ) * (T : ℝ)) +
          (2302 + 9208 * (avgDelay (td3StragglerDelay T) T + 1) *
            Real.log ((3 : ℝ) * (T : ℝ))) *
            α * (1 : ℝ) *
            (48 * 1 ^ 2 * 1 ^ 2 / (3 : ℝ) +
              24 * 1 ^ 2 * 1 ^ 2 * (3 * α ^ 2 + α ^ 2 / (3 : ℝ))) / 1 := by
  intro α θInit
  obtain ⟨hstrag, havg⟩ := td3StragglerDelay_avgDelay hT
  have hNT : 2 ≤ 3 * T := by omega
  have hT_cond : 8 * (avgDelay (td3StragglerDelay T) T + 1) *
      Real.log ((3 : ℝ) * (T : ℝ)) *
      max (3 : ℝ) (max (960 * (1 : ℝ) * 1 ^ 2 / 1)
        (max (100 * 1 ^ 2 * (1 : ℝ)) 1)) ≤ 1 * (T : ℝ) := by
    rw [havg]
    have hmax : max (3 : ℝ) (max (960 * (1 : ℝ) * 1 ^ 2 / 1)
        (max (100 * 1 ^ 2 * (1 : ℝ)) 1)) = 960 := by norm_num
    rw [hmax]
    linarith
  have hα_pos : 0 < α := by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hNT_ge2 : (2 : ℝ) ≤ (3 : ℝ) * (T : ℝ) := by exact_mod_cast hNT
    have hlog : 0 < Real.log ((3 : ℝ) * (T : ℝ)) := Real.log_pos (by linarith)
    dsimp [α]
    rw [havg]
    positivity
  have hα_le1 : α ≤ 1 := by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    dsimp [α]
    rw [havg, one_mul, div_le_one hT_pos]
    linarith
  have hlip := tdLinearOperator_lipschitzNoisy (le_of_lt hα_pos) hα_le1
  have hd_props : ∀ (ω : tdSampleSpaceN 3) (k : ℕ),
      let d := stalenessVec (dasaIterate (by omega : 1 ≤ 3) (tdLinearOperator α) α
        (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit) (td3StragglerDelay T) k
      d 0 = 0 ∧ d 1 = 0 ∧ 0 ≤ d 2 := by
    intro ω k d
    refine ⟨?_, ?_, ?_⟩
    · dsimp [d]; rw [stalenessVec_apply]; simp [td3StragglerDelay]
    · dsimp [d]; rw [stalenessVec_apply]; simp [td3StragglerDelay]
    · dsimp [d]; rw [stalenessVec_apply]; exact norm_nonneg _
  have hact_all : ∀ (ω : tdSampleSpaceN 3) (k : ℕ),
      dasaIndicator (by omega : 1 ≤ 3) (dasaThreshold α 3)
        (stalenessVec (dasaIterate (by omega : 1 ≤ 3) (tdLinearOperator α) α
          (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit)
          (td3StragglerDelay T) k) = 1 := by
    intro ω k
    obtain ⟨hd0, hd1, hd2⟩ := hd_props ω k
    exact td3_indicator_eq_one (le_of_lt hα_pos) hd0 hd1 hd2
  have hS_all : ∀ (ω : tdSampleSpaceN 3) (k : ℕ),
      dasaActiveSet 3
        (stalenessVec (dasaIterate (by omega : 1 ≤ 3) (tdLinearOperator α) α
          (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit)
          (td3StragglerDelay T) k) = ({0, 1} : Finset (Fin 3)) := by
    intro ω k
    obtain ⟨hd0, hd1, hd2⟩ := hd_props ω k
    exact td3_activeSet_eq_pair hd0 hd1 hd2
  have hcum_eq : ∀ (ω : tdSampleSpaceN 3) (k : ℕ),
      dasaCumUpdates (by omega : 1 ≤ 3) (tdLinearOperator α) α
        (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit k = k := by
    intro ω k
    rw [dasaCumUpdates_def]
    have hall : ∀ j : Fin k,
        j ∈ dasaUpdateSteps (by omega : 1 ≤ 3) (tdLinearOperator α) α
          (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit k := by
      intro j
      rw [mem_dasaUpdateSteps]
      exact hact_all ω j.1
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin]
  let Umin : ℕ := Nat.ceil ((T : ℝ) / (8 * (avgDelay (td3StragglerDelay T) T + 1)))
  have hw_const : ∀ (k : ℕ) (ω : tdSampleSpaceN 3),
      dasaPotentialWeight (by omega : 1 ≤ 3) (tdLinearOperator α) α 1
        (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit Umin k =
      if k < Umin then Real.exp (-α * 1) ^ (Umin - 1 - k) else 1 := by
    intro k ω
    rw [dasaPotentialWeight_def, hcum_eq ω k]
  have hquorum : ∀ k < T, IsQuorumAdaptedAtMixWeighted (by omega : 1 ≤ 3) (tdLinearOperator α) α 1
      tdObsN tdFiltrationN (td3StragglerDelay T) (fun _ ↦ θInit) 0 k
      (fun ω ↦ dasaPotentialWeight (by omega : 1 ≤ 3) (tdLinearOperator α) α 1
        (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit Umin k) := by
    intro k _
    have ho_meas := ho_jointFiltration_measurable (tdObsN_isDasaMarkovObservations 3 α)
    have hw_meas : Measurable[jointFiltration tdFiltrationN (((k : ℤ) - (1 : ℤ)).toNat)]
        (fun ω ↦ dasaPotentialWeight (by omega : 1 ≤ 3) (tdLinearOperator α) α 1
          (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit Umin k) := by
      have heq : (fun ω ↦ dasaPotentialWeight (by omega : 1 ≤ 3) (tdLinearOperator α) α 1
          (fun l t ↦ tdObsN l t ω) (td3StragglerDelay T) θInit Umin k) =
          fun _ ↦ (if k < Umin then Real.exp (-α * 1) ^ (Umin - 1 - k) else 1) :=
        funext (hw_const k)
      rw [heq]
      exact measurable_const
    exact isQuorumAdaptedAtMixWeighted_of_zero_delay_quorum (by omega : 1 ≤ 3)
      (tdLinearOperator_measurable α) α 1 ho_meas (td3StragglerDelay T) (fun _ ↦ θInit)
      stronglyMeasurable_const 0 k _ hw_meas ({0, 1} : Finset (Fin 3))
      (fun ω ↦ hact_all ω k) (fun ω ↦ hS_all ω k)
      (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [td3StragglerDelay])
  have hθ0_norm : ‖θInit - 0‖ = 1 := by
    simp [θInit]
  refine ⟨tdLinearMeanDrift_strongMonotone, hlip,
    tdObsN_isDasaMarkovObservations 3 α, hstrag, havg, hθ0_norm, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    dasa_linear_speedup (tdProbMeasureN 3) (by omega : 1 ≤ 3)
      (tdLinearOperator α) tdLinearMeanDrift 0
      hlip (tdLinearOperator_measurable α)
      (fun θ₁ θ₂ ↦ by
        have hsub : tdLinearMeanDrift θ₁ - tdLinearMeanDrift θ₂ = -(θ₁ - θ₂) := by
          dsimp [tdLinearMeanDrift]; abel
        rw [hsub, norm_neg, one_mul])
      tdLinearMeanDrift_strongMonotone (by simp) hT hNT (le_refl 1) (le_refl 1) zero_lt_one
      (le_refl 1) (td3StragglerDelay T) (by simpa only [Nat.cast_ofNat, Nat.cast_one] using hT_cond)
      (tdObsN_isDasaMarkovObservations 3 α) (fun _ ↦ θInit)
      stronglyMeasurable_const
      (fun _ ↦ by simp [θInit])
      (fun _ ↦ by rw [hθ0_norm])
      (fun k _ ↦ ⟨({0, 1} : Finset (Fin 3)), Filter.Eventually.of_forall fun ω ↦ hS_all ω k⟩)
      hquorum

/-! ### Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample operator on 1D Euclidean space $\mathbb{R}$ with symmetric Bernoulli$(1/2)$
observations: $g(\theta, b) = -\theta + (2\text{ if }b\text{ else }0)$, having mean drift
$\bar{g}(\theta) = -\theta + 1$, root $\theta^* = 1$ ($\bar{g}(1) = 0$), and parameters
$\mu = 1, L = 1, \sigma = 2$. -/
def errataScalarOp (θ : ℝ) (b : Bool) : ℝ :=
  -θ + if b then (2 : ℝ) else 0

/-- Mean drift $\bar{g}(\theta) = -\theta + 1$ of `errataScalarOp`. -/
def errataScalarDrift (θ : ℝ) : ℝ :=
  -θ + 1

private lemma errataScalarOp_measurable : Measurable (Function.uncurry errataScalarOp) := by
  have h1 : Measurable (fun p : ℝ × Bool ↦ -p.1) := continuous_neg.measurable.comp measurable_fst
  have h2 : Measurable (fun p : ℝ × Bool ↦ if p.2 then (2 : ℝ) else 0) :=
    (measurable_of_countable (fun b : Bool ↦ if b then (2 : ℝ) else 0)).comp measurable_snd
  exact h1.add h2

/-- `errataScalarDrift` satisfies Assumption 1 (`IsStrongMonotoneDrift`) with $\theta^* = 1$ and
$\mu = 1$. -/
theorem errataScalarDrift_strongMonotone :
    IsStrongMonotoneDrift errataScalarDrift 1 1 := by
  refine IsStrongMonotoneDrift.mk' (by simp [errataScalarDrift]) zero_lt_one fun θ ↦ ?_
  dsimp [errataScalarDrift]
  simp only [starRingEnd_apply, star_trivial, sq_abs]
  nlinarith

/-- `errataScalarOp` satisfies Assumption 2 (`IsLipschitzNoisyOperator`) with $L = 1, \sigma = 2$.
-/
theorem errataScalarOp_lipschitzNoisy :
    IsLipschitzNoisyOperator errataScalarOp 1 2 := by
  refine IsLipschitzNoisyOperator.mk' zero_lt_one (by norm_num) ?_ ?_
  · intro θ₁ θ₂ b
    dsimp [errataScalarOp]
    rw [one_mul]
    have heq : -θ₁ + (if b then (2 : ℝ) else 0) - (-θ₂ + if b then (2 : ℝ) else 0) =
        -(θ₁ - θ₂) := by ring
    rw [heq, abs_neg]
  · intro θ b
    dsimp [errataScalarOp]
    calc
      |-θ + (if b then (2 : ℝ) else 0)| ≤ |-θ| + |if b then (2 : ℝ) else 0| := abs_add_le _ _
      _ = |θ| + (if b then 2 else 0) := by rw [abs_neg]; split_ifs <;> norm_num
      _ ≤ 1 * (|θ| + 2) := by split_ifs <;> linarith

private lemma tdAgentPathMeasure_map_eval (n : ℕ) :
    tdAgentPathMeasure.map (fun w : ℕ → Bool ↦ w n) = tdStateMeasure := by
  induction n with
  | zero =>
    unfold tdAgentPathMeasure
    exact TauCeti.Probability.markovChainLaw_map_eval_zero tdStateMeasure tdStateKernel
  | succ m ih =>
    have heq : tdAgentPathMeasure =
        TauCeti.Probability.markovChainLaw tdStateMeasure tdStateKernel := rfl
    rw [heq, TauCeti.Probability.markovChainLaw_map_eval_succ, ← heq, ih]
    ext s hs
    rw [Measure.bind_apply hs tdStateKernel.aemeasurable]
    simp only [tdStateKernel, Kernel.const_apply, lintegral_const, measure_univ, mul_one]

private lemma errata_integral_tdProbMeasure2_coord (i₀ : Fin 2) (n₀ : ℕ) (g : Bool → ℝ) :
    ∫ ω : tdSampleSpaceN 2, g (ω i₀ n₀) ∂tdProbMeasureN 2 =
      (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have hmp_agent : MeasurePreserving (fun ω : tdSampleSpaceN 2 ↦ ω i₀)
      (tdProbMeasureN 2) tdAgentPathMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ tdAgentPathMeasure) i₀
  have hmeas_coord : Measurable (fun ω : tdSampleSpaceN 2 ↦ ω i₀ n₀) :=
    (measurable_pi_apply n₀).comp (measurable_pi_apply i₀)
  have hmap : (tdProbMeasureN 2).map (fun ω : tdSampleSpaceN 2 ↦ ω i₀ n₀) = tdStateMeasure := by
    have hcomp : (fun ω : tdSampleSpaceN 2 ↦ ω i₀ n₀) =
        (fun w : ℕ → Bool ↦ w n₀) ∘ (fun ω : tdSampleSpaceN 2 ↦ ω i₀) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n₀) (measurable_pi_apply i₀),
      hmp_agent.map_eq, tdAgentPathMeasure_map_eval n₀]
  have hg_aesm : AEStronglyMeasurable g
      ((tdProbMeasureN 2).map (fun ω : tdSampleSpaceN 2 ↦ ω i₀ n₀)) :=
    (measurable_of_countable g).aestronglyMeasurable
  have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [← integral_map hmeas_coord.aemeasurable hg_aesm, hmap]
  dsimp [tdStateMeasure]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma fin2_dasaOrder_zero_of_le (d : Fin 2 → ℝ) (hle : d 0 ≤ d 1) :
    dasaOrder d 0 = 0 := by
  have hp : (dasaOrder d).symm 0 = 0 := by
    by_contra hne
    have hpos : (0 : Fin 2) < (dasaOrder d).symm 0 := Fin.pos_of_ne_zero hne
    have h1 : (dasaOrder d).symm 0 = 1 := by
      ext
      have hlt := ((dasaOrder d).symm 0).isLt
      have hv : ((dasaOrder d).symm 0).val ≠ 0 := Fin.val_ne_of_ne hne
      omega
    have hmono := dasaOrder_lex_monotone d (le_of_lt hpos)
    dsimp only at hmono
    rw [Equiv.apply_symm_apply] at hmono
    have hne0 : dasaOrder d 0 ≠ 0 := fun h0 ↦ hne ((dasaOrder d).injective (by simp [h0]))
    have h0_eq1 : dasaOrder d 0 = 1 := by
      ext
      have hlt := (dasaOrder d 0).isLt
      have hv : (dasaOrder d 0).val ≠ 0 := Fin.val_ne_of_ne hne0
      omega
    rw [h0_eq1] at hmono
    rcases Prod.Lex.toLex_le_toLex.mp hmono with hlt | ⟨_, hidx⟩
    · dsimp only at hlt; linarith
    · dsimp only at hidx; exact not_le_of_gt (by decide : (0 : Fin 2) < 1) hidx
  exact ((Equiv.symm_apply_eq _).mp hp).symm

private lemma fin2_dasaOrder_zero_of_gt (d : Fin 2 → ℝ) (hlt : d 1 < d 0) :
    dasaOrder d 0 = 1 := by
  have hp : (dasaOrder d).symm 1 = 0 := by
    by_contra hne
    have hpos : (0 : Fin 2) < (dasaOrder d).symm 1 := Fin.pos_of_ne_zero hne
    have h1 : (dasaOrder d).symm 1 = 1 := by
      ext
      have hlt' := ((dasaOrder d).symm 1).isLt
      have hv : ((dasaOrder d).symm 1).val ≠ 0 := Fin.val_ne_of_ne hne
      omega
    have hmono := dasaOrder_lex_monotone d (le_of_lt hpos)
    dsimp only at hmono
    rw [Equiv.apply_symm_apply] at hmono
    have hne1 : dasaOrder d 0 ≠ 1 := fun h0 ↦ hne ((dasaOrder d).injective (by simp [h0]))
    have h0_eq0 : dasaOrder d 0 = 0 := by
      ext
      have hlt' := (dasaOrder d 0).isLt
      have hv : (dasaOrder d 0).val ≠ 1 := Fin.val_ne_of_ne hne1
      omega
    rw [h0_eq0] at hmono
    rcases Prod.Lex.toLex_le_toLex.mp hmono with hlt' | ⟨heq', _⟩
    · dsimp only at hlt'; linarith
    · dsimp only at heq'; linarith
  exact ((Equiv.symm_apply_eq _).mp hp).symm

/-- Erratum 1 counterexample (`arXiv:2403.17247v1`, Lemma 2 `\label{lemma:boundvk}`,
`mainv2.tex:466-470`): on a genuine 2-agent symmetric Bernoulli system ($N = 2, M = 1$,
$\theta_0 = 2, \theta^* = 1, \alpha = 1/2$, $\tau_{0,0} = 0, \tau_{1,0} = 1$,
$\tau_{0,1} = 1, \tau_{1,1} = 0$), the active quorum $\mathcal{I}_1(\omega)$ depends on
$o_{0,0}(\omega)$ ($\mathcal{I}_1 = \{0\}$ when $o_{0,0} = \mathrm{true}$, $\mathcal{I}_1 = \{1\}$
when $o_{0,0} = \mathrm{false}$), so $\mathbb{E}[\sum_{i \in \mathcal{I}_1}
g(\theta^*, o_{i, t_{i,1}})] = 1/2 \ne 0$, refuting the unconditioned quorum expansion in
`mainv2.tex:467`. -/
theorem erratum_lemma2_random_quorum_counterexample :
    let τ : Fin 2 → ℕ → ℕ := fun i k ↦
      if k = 0 then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 0)
    let θ := fun ω : tdSampleSpaceN 2 ↦
      dasaIterate (by omega : 1 ≤ 2) errataScalarOp (1 / 2) (fun i t ↦ tdObsN i t ω) τ 2
    IsStrongMonotoneDrift errataScalarDrift 1 1 ∧
      IsLipschitzNoisyOperator errataScalarOp 1 2 ∧
      (∀ ω : tdSampleSpaceN 2,
        dasaActiveSet 2 (stalenessVec (θ ω) τ 1) =
          if ω 0 0 then ({0} : Finset (Fin 2)) else ({1} : Finset (Fin 2))) ∧
      ∫ ω, (∑ i ∈ dasaActiveSet 2 (stalenessVec (θ ω) τ 1),
        errataScalarOp 1 (tdObsN i ((1 : ℤ) - (τ i 1 : ℤ)) ω)) ∂tdProbMeasureN 2 = 1 / 2 := by
  intro τ θ
  have hq2 : dasaQuota 2 = 1 := by rw [dasaQuota_def]
  have hactSet_eq : ∀ d : Fin 2 → ℝ, dasaActiveSet 2 d = {dasaOrder d 0} := by
    intro d
    rw [dasaActiveSet_def]
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hq2,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr0 : r = 0 := by ext; omega
      rw [hr0]
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  have hθ1 : ∀ ω : tdSampleSpaceN 2, θ ω (1 : ℤ) = if ω 0 0 then (2 : ℝ) else 1 := by
    intro ω
    dsimp [θ]
    rw [show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl, dasaIterate_succ,
      show ((0 : ℕ) : ℤ) = (0 : ℤ) from rfl, dasaIterate_zero]
    have hd0 : stalenessVec (dasaIterate (by omega : 1 ≤ 2) errataScalarOp (1 / 2)
        (fun i t ↦ tdObsN i t ω) τ 2) τ 0 = fun _ ↦ 0 := by
      ext i; rw [stalenessVec_apply]
      have hle : ((0 : ℕ) : ℤ) - (τ i 0 : ℤ) ≤ 0 := by omega
      rw [dasaIterate_of_nonpos _ _ _ _ _ _ hle, Nat.cast_zero, dasaIterate_zero, sub_self,
        norm_zero]
    have hact0 : dasaIndicator (by omega : 1 ≤ 2) (dasaThreshold (1 / 2) 2)
        (stalenessVec (dasaIterate (by omega : 1 ≤ 2) errataScalarOp (1 / 2)
          (fun i t ↦ tdObsN i t ω) τ 2) τ 0) = 1 := by
      rw [hd0, dasaIndicator_eq_one_iff]
      exact dasaThreshold_nonneg (by norm_num) 2
    rw [dasaDirection_of_indicator_eq_one _ _ _ _ _ _ _ hact0, hd0, hactSet_eq,
      fin2_dasaOrder_zero_of_le _ le_rfl, hq2]
    simp only [Nat.cast_one, inv_one, one_smul, Finset.sum_singleton, τ, ↓reduceIte,
      CharP.cast_eq_zero, sub_zero]
    rw [dasaIterate_zero]
    dsimp [tdObsN, errataScalarOp]
    split_ifs <;> norm_num
  have hset1 : ∀ ω : tdSampleSpaceN 2,
      dasaActiveSet 2 (stalenessVec (θ ω) τ 1) =
        if ω 0 0 then ({0} : Finset (Fin 2)) else ({1} : Finset (Fin 2)) := by
    intro ω
    rw [hactSet_eq]
    have hd0 : stalenessVec (θ ω) τ 1 0 = if ω 0 0 then 0 else 1 := by
      rw [stalenessVec_apply]
      have hτ0 : ((1 : ℕ) : ℤ) - (τ 0 1 : ℤ) = 0 := by dsimp [τ]
      rw [hτ0, Nat.cast_one, hθ1 ω]
      dsimp [θ]
      rw [dasaIterate_zero]
      split_ifs <;> norm_num
    have hd1 : stalenessVec (θ ω) τ 1 1 = 0 := by
      rw [stalenessVec_apply]
      have hτ1 : ((1 : ℕ) : ℤ) - (τ 1 1 : ℤ) = (1 : ℤ) := by dsimp [τ]
      rw [hτ1, Nat.cast_one, sub_self, norm_zero]
    by_cases h0 : ω 0 0 = true
    · simp only [h0, ↓reduceIte]
      congr 1
      refine fin2_dasaOrder_zero_of_le _ ?_
      rw [hd0, hd1]
      simp only [h0, ↓reduceIte]
      exact le_rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      congr 1
      refine fin2_dasaOrder_zero_of_gt _ ?_
      rw [hd0, hd1]
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      norm_num
  refine ⟨errataScalarDrift_strongMonotone, errataScalarOp_lipschitzNoisy, hset1, ?_⟩
  let gA : Bool → ℝ := fun b ↦ if b then 1 else 0
  let g0 : Bool → ℝ := fun b ↦ if b then 0 else 1
  let g1 : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hdecomp : (fun ω : tdSampleSpaceN 2 ↦
      ∑ i ∈ dasaActiveSet 2 (stalenessVec (θ ω) τ 1),
        errataScalarOp 1 (tdObsN i ((1 : ℤ) - (τ i 1 : ℤ)) ω)) =
      fun ω ↦ gA (ω 0 0) + g0 (ω 0 0) * g1 (ω 1 1) := by
    ext ω
    rw [hset1 ω]
    by_cases h0 : ω 0 0 = true
    · simp [gA, g0, g1, τ, tdObsN, errataScalarOp, h0]
      norm_num
    · simp only [gA, g0, g1, h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, τ,
        one_ne_zero, CharP.cast_eq_zero, sub_zero, tdObsN, errataScalarOp, zero_add, one_mul]
      have hto : (1 : ℤ).toNat = 1 := rfl
      rw [hto]
      by_cases h1 : ω 1 1 = true <;> simp [h1]
      norm_num
  rw [hdecomp]
  have h_intA : Integrable (fun ω : tdSampleSpaceN 2 ↦ gA (ω 0 0)) (tdProbMeasureN 2) := by
    have hm : Measurable (fun ω : tdSampleSpaceN 2 ↦ gA (ω 0 0)) :=
      (measurable_of_countable gA).comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    refine ⟨hm.aestronglyMeasurable, .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp [gA]; split_ifs <;> norm_num
  have h_int0 : Integrable (fun ω : tdSampleSpaceN 2 ↦ g0 (ω 0 0)) (tdProbMeasureN 2) := by
    have hm : Measurable (fun ω : tdSampleSpaceN 2 ↦ g0 (ω 0 0)) :=
      (measurable_of_countable g0).comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    refine ⟨hm.aestronglyMeasurable, .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp [g0]; split_ifs <;> norm_num
  have h_int1 : Integrable (fun ω : tdSampleSpaceN 2 ↦ g1 (ω 1 1)) (tdProbMeasureN 2) := by
    have hm : Measurable (fun ω : tdSampleSpaceN 2 ↦ g1 (ω 1 1)) :=
      (measurable_of_countable g1).comp ((measurable_pi_apply 1).comp (measurable_pi_apply 1))
    refine ⟨hm.aestronglyMeasurable, .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp [g1]; split_ifs <;> norm_num
  have hindep_agents : IndepFun (fun ω : tdSampleSpaceN 2 ↦ ω 0)
      (fun ω : tdSampleSpaceN 2 ↦ ω 1) (tdProbMeasureN 2) :=
    (iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : (ℕ → Bool) → (ℕ → Bool)))
      (fun _ ↦ aemeasurable_id)).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hindep_prod : IndepFun (fun ω : tdSampleSpaceN 2 ↦ g0 (ω 0 0))
      (fun ω : tdSampleSpaceN 2 ↦ g1 (ω 1 1)) (tdProbMeasureN 2) :=
    hindep_agents.comp ((measurable_of_countable g0).comp (measurable_pi_apply 0))
      ((measurable_of_countable g1).comp (measurable_pi_apply 1))
  have h_int_prod : Integrable (fun ω : tdSampleSpaceN 2 ↦ g0 (ω 0 0) * g1 (ω 1 1))
      (tdProbMeasureN 2) :=
    hindep_prod.integrable_mul h_int0 h_int1
  rw [integral_add h_intA h_int_prod,
    hindep_prod.integral_fun_mul_eq_mul_integral
      h_int0.aestronglyMeasurable h_int1.aestronglyMeasurable,
    errata_integral_tdProbMeasure2_coord 0 0 gA,
    errata_integral_tdProbMeasure2_coord 0 0 g0,
    errata_integral_tdProbMeasure2_coord 1 1 g1]
  dsimp [gA, g0, g1]
  norm_num

/-- Erratum 2 counterexample (`arXiv:2403.17247v1`, Lemma 5 `\label{lemma:psik}`,
`mainv2.tex:666-688`): on the same genuine 2-agent symmetric Bernoulli system ($N = 2, M = 1$,
$\theta_0 = 2, \theta^* = 1, \alpha = 1/2$, $\tau_{0,0} = 0, \tau_{1,0} = 1$,
$\tau_{0,1} = 1, \tau_{1,1} = 2$), the gating indicator $\mathcal{X}_1(\omega)$ equals $1$ iff
$o_{0,0}(\omega) = \mathrm{true}$, correlating $\mathcal{X}_1(\omega)$ with
$\Delta G_{0,1} = g(\theta_0, o_{0,0}) - \bar{g}(\theta_0)$ so that
$\mathbb{E}[\mathbf{1}_{\{\mathcal{X}_1 = 1 \wedge 0 \in \mathcal{I}_1\}}
\langle \Delta G_{0,1}, -(\boldsymbol{\theta}_{t_{\mathrm{mix}}^{(1)}} - \boldsymbol{\theta}^*)
\rangle] = -1/2 \ne 0$, refuting the unconditioned conditioning step in `mainv2.tex:667`. -/
theorem erratum_lemma5_random_gate_counterexample :
    let τ : Fin 2 → ℕ → ℕ := fun i k ↦
      if k = 0 then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 2)
    let θ := fun ω : tdSampleSpaceN 2 ↦
      dasaIterate (by omega : 1 ≤ 2) errataScalarOp (1 / 2) (fun i t ↦ tdObsN i t ω) τ 2
    IsStrongMonotoneDrift errataScalarDrift 1 1 ∧
      IsLipschitzNoisyOperator errataScalarOp 1 2 ∧
      (∀ ω : tdSampleSpaceN 2,
        dasaIndicator (by omega : 1 ≤ 2) (dasaThreshold (1 / 2) 2)
          (stalenessVec (θ ω) τ 1) = if ω 0 0 then 1 else 0) ∧
      ∫ ω, (if dasaIndicator (by omega : 1 ≤ 2) (dasaThreshold (1 / 2) 2)
          (stalenessVec (θ ω) τ 1) = 1 ∧
        0 ∈ dasaActiveSet 2 (stalenessVec (θ ω) τ 1) then
        ⟪errataScalarOp (θ ω ((1 : ℤ) - (τ 0 1 : ℤ))) (tdObsN 0 ((1 : ℤ) - (τ 0 1 : ℤ)) ω) -
          errataScalarDrift (θ ω ((1 : ℤ) - (τ 0 1 : ℤ))),
          -(θ ω (dasaMixAnchor (θ ω) τ 1 1) - 1)⟫_ℝ
      else 0) ∂tdProbMeasureN 2 = -(1 / 2) := by
  intro τ θ
  have hq2 : dasaQuota 2 = 1 := by rw [dasaQuota_def]
  have hmed_eq : ∀ d : Fin 2 → ℝ, dasaMedianIdx (by omega : 1 ≤ 2) d = dasaOrder d 0 := by
    intro d; rw [dasaMedianIdx_def]; congr 1; ext; simp [hq2]
  have hactSet_eq : ∀ d : Fin 2 → ℝ, dasaActiveSet 2 d = {dasaOrder d 0} := by
    intro d
    rw [dasaActiveSet_def]
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hq2,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr0 : r = 0 := by ext; omega
      rw [hr0]
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  have hθ1 : ∀ ω : tdSampleSpaceN 2, θ ω (1 : ℤ) = if ω 0 0 then (2 : ℝ) else 1 := by
    intro ω
    dsimp [θ]
    rw [show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl, dasaIterate_succ,
      show ((0 : ℕ) : ℤ) = (0 : ℤ) from rfl, dasaIterate_zero]
    have hd0 : stalenessVec (dasaIterate (by omega : 1 ≤ 2) errataScalarOp (1 / 2)
        (fun i t ↦ tdObsN i t ω) τ 2) τ 0 = fun _ ↦ 0 := by
      ext i; rw [stalenessVec_apply]
      have hle : ((0 : ℕ) : ℤ) - (τ i 0 : ℤ) ≤ 0 := by omega
      rw [dasaIterate_of_nonpos _ _ _ _ _ _ hle, Nat.cast_zero, dasaIterate_zero, sub_self,
        norm_zero]
    have hact0 : dasaIndicator (by omega : 1 ≤ 2) (dasaThreshold (1 / 2) 2)
        (stalenessVec (dasaIterate (by omega : 1 ≤ 2) errataScalarOp (1 / 2)
          (fun i t ↦ tdObsN i t ω) τ 2) τ 0) = 1 := by
      rw [hd0, dasaIndicator_eq_one_iff]
      exact dasaThreshold_nonneg (by norm_num) 2
    rw [dasaDirection_of_indicator_eq_one _ _ _ _ _ _ _ hact0, hd0, hactSet_eq,
      fin2_dasaOrder_zero_of_le _ le_rfl, hq2]
    simp only [Nat.cast_one, inv_one, one_smul, Finset.sum_singleton, τ, ↓reduceIte,
      CharP.cast_eq_zero, sub_zero]
    rw [dasaIterate_zero]
    dsimp [tdObsN, errataScalarOp]
    split_ifs <;> norm_num
  have hd_step1 : ∀ ω : tdSampleSpaceN 2,
      stalenessVec (θ ω) τ 1 0 = (if ω 0 0 then 0 else 1) ∧
      stalenessVec (θ ω) τ 1 1 = (if ω 0 0 then 0 else 1) := by
    intro ω
    refine ⟨?_, ?_⟩
    · rw [stalenessVec_apply]
      have hτ0 : ((1 : ℕ) : ℤ) - (τ 0 1 : ℤ) = 0 := by dsimp [τ]
      rw [hτ0, Nat.cast_one, hθ1 ω]
      dsimp [θ]; rw [dasaIterate_zero]
      split_ifs <;> norm_num
    · rw [stalenessVec_apply]
      have hτ1 : (1 : ℤ) - (τ 1 1 : ℤ) ≤ 0 := by dsimp [τ]; norm_num
      have h1_eq := hθ1 ω
      dsimp [θ] at h1_eq ⊢
      rw [dasaIterate_of_nonpos _ _ _ _ _ _ hτ1, h1_eq]
      split_ifs <;> norm_num
  have hact1 : ∀ ω : tdSampleSpaceN 2,
      dasaIndicator (by omega : 1 ≤ 2) (dasaThreshold (1 / 2) 2)
        (stalenessVec (θ ω) τ 1) = if ω 0 0 then 1 else 0 := by
    intro ω
    obtain ⟨hd0, hd1⟩ := hd_step1 ω
    have hord : dasaOrder (stalenessVec (θ ω) τ 1) 0 = 0 :=
      fin2_dasaOrder_zero_of_le _ (by rw [hd0, hd1])
    have heps : dasaThreshold (1 / 2) 2 = 1 / 2 := by
      rw [dasaThreshold_def, hq2]
      norm_num
      calc
        ((1 / 2 : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((1 / 2 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 1 / 2 := Real.rpow_one _
    rw [dasaIndicator_def, hmed_eq, hord, hd0, heps]
    split_ifs <;> linarith
  refine ⟨errataScalarDrift_strongMonotone, errataScalarOp_lipschitzNoisy, hact1, ?_⟩
  let gGate : Bool → ℝ := fun b ↦ if b then -1 else 0
  have hF_eval : ∀ ω : tdSampleSpaceN 2,
      (if dasaIndicator (by omega : 1 ≤ 2) (dasaThreshold (1 / 2) 2)
          (stalenessVec (θ ω) τ 1) = 1 ∧
        0 ∈ dasaActiveSet 2 (stalenessVec (θ ω) τ 1) then
        ⟪errataScalarOp (θ ω ((1 : ℤ) - (τ 0 1 : ℤ))) (tdObsN 0 ((1 : ℤ) - (τ 0 1 : ℤ)) ω) -
          errataScalarDrift (θ ω ((1 : ℤ) - (τ 0 1 : ℤ))),
          -(θ ω (dasaMixAnchor (θ ω) τ 1 1) - 1)⟫_ℝ
      else 0) = gGate (ω 0 0) := by
    intro ω
    rw [hact1 ω]
    obtain ⟨hd0, hd1⟩ := hd_step1 ω
    have hord : dasaOrder (stalenessVec (θ ω) τ 1) 0 = 0 :=
      fin2_dasaOrder_zero_of_le _ (by rw [hd0, hd1])
    have hmem0 : 0 ∈ dasaActiveSet 2 (stalenessVec (θ ω) τ 1) := by
      rw [hactSet_eq, hord]; exact Finset.mem_singleton_self 0
    have hanc : dasaMixAnchor (θ ω) τ 1 1 ≤ 0 := by
      rw [dasaMixAnchor_def, dasaHatDelay_def, hactSet_eq, hord, Finset.sup_singleton]
      simp [τ]
    by_cases h0 : ω 0 0 = true
    · simp only [gGate, h0, ↓reduceIte, true_and, hmem0]
      have hτ0 : (1 : ℤ) - (τ 0 1 : ℤ) = 0 := by dsimp [τ]
      dsimp [θ]
      rw [dasaIterate_of_nonpos _ _ _ _ _ _ hanc, hτ0, dasaIterate_zero]
      simp [tdObsN, errataScalarOp, errataScalarDrift, h0, conj_trivial]
      norm_num
    · simp only [gGate, h0, Bool.false_eq_true, zero_ne_one, false_and, ↓reduceIte]
  simp_rw [hF_eval]
  rw [errata_integral_tdProbMeasure2_coord 0 0 gGate]
  dsimp [gGate]
  norm_num

end Papers.arxiv_2403_17247

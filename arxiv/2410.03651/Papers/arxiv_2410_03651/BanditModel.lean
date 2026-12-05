module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Papers.arxiv_2410_03651.ProblemFormulation

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Trajectory Model and Divergence Decomposition for Trust-Aware Bandits

This module formalizes the stochastic bandit interaction model, admissible causal policies,
canonical trajectory probability measure, prefix marginals, and Kullback–Leibler divergence
decomposition of Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed
bandits"* (`arXiv:2410.03651v1`):

1. **Stochastic bandit environments (`problem.tex:11–16`)**:
   - `Papers.arxiv_2410_03651.TrustAwareBanditEnv`: extends `TrustAwareMAB K` with per-arm
     reward probability distributions `rewardLaw : Fin K → Measure ℝ` supported almost surely in
     `[0, 1]` with mean `rewardMean k`.
   - `Papers.arxiv_2410_03651.TrustAwareMAB.bernoulliEnv` and
     `Papers.arxiv_2410_03651.klDiv_bernoulliEnv_le`: canonical Bernoulli reward environment
     for any `TrustAwareMAB K` (`proof-minimax-lb.tex:12`).
2. **Causal observation histories and admissible policies (`problem.tex:103`, `MAB-ub.tex:125`)**:
   - `Papers.arxiv_2410_03651.BanditDisc`, `Papers.arxiv_2410_03651.BanditStep`,
     `Papers.arxiv_2410_03651.ObsStep`, `Papers.arxiv_2410_03651.BanditHist`, and
     `Papers.arxiv_2410_03651.AdmissiblePolicy`: at step `s`, an admissible policy maps the
     observable history `(a_i^ac, χ_i, R_i)_{1 ≤ i ≤ s}` measurably to a recommendation
     distribution in `PMF (Fin K)`.
   - 1-indexed trajectory projections `trajPm`, `trajOwn`, `trajChi`, `trajReward`, `trajAc`, and
     `trajTrust`, plus executed pull count `pullCount`.
3. **Canonical trajectory probability measure (`problem.tex:95–103`, `proof-minimax-lb.tex:19`)**:
   - `Papers.arxiv_2410_03651.banditTrajMeasure`: constructed inductively by `Measure.compProd`
     using the Markov step kernel `stepKernel` pushed forward via `snocEquiv`.
   - `Papers.arxiv_2410_03651.expectedRegret`: expected cumulative regret
     $\mathbb{E}[\mathsf{reg}_H(\pi)]$.
4. **Kullback–Leibler divergence decomposition (`proof-minimax-lb.tex:19–33`)**:
   - `Papers.arxiv_2410_03651.klDiv_banditTrajMeasure_eq`: exact chain-rule decomposition
     $\mathsf{KL}(\mathbb{P}^{(1)}_H \parallel \mathbb{P}^{(2)}_H) =
     \sum_{k \in [K]} \mathbb{E}^{(1)}[N^{\mathsf{ac}}_{H+1}(k)]\,
     \mathsf{KL}(\nu^{(1)}_k \parallel \nu^{(2)}_k)$ for environments sharing `trustSet` and
     `ownPolicy`.

## Main declarations

* `Papers.arxiv_2410_03651.TrustAwareBanditEnv`,
  `Papers.arxiv_2410_03651.TrustAwareMAB.bernoulliEnv`,
  `Papers.arxiv_2410_03651.klDiv_bernoulliEnv_le`: stochastic reward environments and Bernoulli
  realizations.
* `Papers.arxiv_2410_03651.BanditStep`, `Papers.arxiv_2410_03651.ObsStep`,
  `Papers.arxiv_2410_03651.BanditHist`, `Papers.arxiv_2410_03651.AdmissiblePolicy`:
  history spaces and measurable causal recommendation policies.
* `Papers.arxiv_2410_03651.pullCount`: executed arm pull counts $N^{\mathsf{ac}}_{H+1}(k)$.
* `Papers.arxiv_2410_03651.stepKernel`, `Papers.arxiv_2410_03651.banditTrajMeasure`,
  `Papers.arxiv_2410_03651.expectedRegret`: step transition kernels, canonical probability
  measure on trajectories, and expected cumulative regret.
* `Papers.arxiv_2410_03651.map_prefixProj_banditTrajMeasure`,
  `Papers.arxiv_2410_03651.integral_stepKernel_eq_sum`,
  `Papers.arxiv_2410_03651.klDiv_banditTrajMeasure_eq`: prefix marginals, finite-sum step
  integration, and the KL divergence decomposition across bandit environments sharing `trustSet`
  and `ownPolicy`.

## Source correspondence

* Section 2 stochastic game and admissible policies (`problem.tex:11–104`, `MAB-ub.tex:125`):
  `Papers.arxiv_2410_03651.TrustAwareBanditEnv`, `Papers.arxiv_2410_03651.AdmissiblePolicy`,
  `Papers.arxiv_2410_03651.banditTrajMeasure`, `Papers.arxiv_2410_03651.expectedRegret`.
* Appendix C Bernoulli reward environments and KL divergence decomposition
  (`proof-minimax-lb.tex:12–34`): `Papers.arxiv_2410_03651.TrustAwareMAB.bernoulliEnv`,
  `Papers.arxiv_2410_03651.klDiv_bernoulliEnv_le`, `Papers.arxiv_2410_03651.pullCount`,
  `Papers.arxiv_2410_03651.klDiv_banditTrajMeasure_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Stochastic bandit environments and Bernoulli realizations (`problem.tex:11–16`) -/

section Environment

variable {K : ℕ}

/-- A stochastic $K$-armed trust-aware bandit environment (`problem.tex:11–16`), extending
`TrustAwareMAB K` with per-arm reward probability distributions `rewardLaw k` supported almost
surely in `[0, 1]` whose expectations equal `rewardMean k`. -/
@[ext]
structure TrustAwareBanditEnv (K : ℕ) extends TrustAwareMAB K where
  /-- Reward probability distribution $\nu_k$ of arm $k$ on $\mathbb{R}$. -/
  rewardLaw : Fin K → Measure ℝ
  /-- Each arm's reward law is a probability measure. -/
  isProb : ∀ k : Fin K, IsProbabilityMeasure (rewardLaw k)
  /-- Realized rewards of every arm lie almost surely in $[0, 1]$. -/
  ae_mem_Icc : ∀ k : Fin K, ∀ᵐ x ∂(rewardLaw k), x ∈ Set.Icc (0 : ℝ) 1
  /-- The expectation of `rewardLaw k` equals `rewardMean k`. -/
  integral_rewardLaw : ∀ k : Fin K, ∫ x, x ∂(rewardLaw k) = rewardMean k

/-- Probability measure instance for the arm reward distribution `E.rewardLaw k`. -/
instance instIsProbabilityMeasureRewardLaw (E : TrustAwareBanditEnv K) (k : Fin K) :
    IsProbabilityMeasure (E.rewardLaw k) :=
  E.isProb k

/-- Realized rewards under `E.rewardLaw k` are integrable. -/
theorem TrustAwareBanditEnv.integrable_rewardLaw (E : TrustAwareBanditEnv K) (k : Fin K) :
    Integrable (fun x : ℝ ↦ x) (E.rewardLaw k) :=
  Integrable.of_mem_Icc 0 1 aemeasurable_id (E.ae_mem_Icc k)

/-- Canonical Bernoulli bandit environment realizing a `TrustAwareMAB K` (`proof-minimax-lb.tex:12`)
with $R_h(k) \sim \mathsf{Bern}(r(k))$ supported on $\{0, 1\} \subseteq [0, 1]$. -/
def TrustAwareMAB.bernoulliEnv (M : TrustAwareMAB K) : TrustAwareBanditEnv K where
  toTrustAwareMAB := M
  rewardLaw k :=
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨M.rewardMean k, M.rewardMean_mem_Icc k⟩
  isProb _ := inferInstance
  ae_mem_Icc k := by
    rw [ae_iff]
    have hsub : {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} ⊆ ({0, 1} : Set ℝ)ᶜ := fun x hx hmem ↦ by
      rcases hmem with rfl | rfl
      · exact hx ⟨le_rfl, zero_le_one⟩
      · exact hx ⟨zero_le_one, le_rfl⟩
    refine measure_mono_null hsub ?_
    have hmeas : MeasurableSet (({0, 1} : Set ℝ)ᶜ) :=
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem
      ⟨M.rewardMean k, M.rewardMean_mem_Icc k⟩ hmeas (by simp) (by simp)
  integral_rewardLaw k := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp

@[simp, grind =]
theorem TrustAwareMAB.bernoulliEnv_toTrustAwareMAB (M : TrustAwareMAB K) :
    M.bernoulliEnv.toTrustAwareMAB = M := by rfl

/-- Data-processing upper bound on the KL divergence between Bernoulli reward laws on `ℝ`
(`proof-minimax-lb.tex:30–32`). -/
theorem klDiv_bernoulliEnv_le (M₁ M₂ : TrustAwareMAB K) (k : Fin K) :
    InformationTheory.klDiv (M₁.bernoulliEnv.rewardLaw k) (M₂.bernoulliEnv.rewardLaw k) ≤
      InformationTheory.binaryKL ⟨M₁.rewardMean k, M₁.rewardMean_mem_Icc k⟩
        ⟨M₂.rewardMean k, M₂.rewardMean_mem_Icc k⟩ := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  have h1 :
      M₁.bernoulliEnv.rewardLaw k =
        (ProbabilityTheory.bernoulliMeasure true false
          ⟨M₁.rewardMean k, M₁.rewardMean_mem_Icc k⟩).map f :=
    (ProbabilityTheory.map_bernoulliMeasure' true false hf _).symm
  have h2 :
      M₂.bernoulliEnv.rewardLaw k =
        (ProbabilityTheory.bernoulliMeasure true false
          ⟨M₂.rewardMean k, M₂.rewardMean_mem_Icc k⟩).map f :=
    (ProbabilityTheory.map_bernoulliMeasure' true false hf _).symm
  rw [h1, h2, InformationTheory.binaryKL_def]
  exact InformationTheory.klDiv_map_le _ _ hf

end Environment

/-! ### History spaces, step projections, and admissible policies -/

section HistoryAndPolicy

/-- Discrete choice triple $(a^{\mathsf{pm}}_h, a^{\mathsf{own}}_h, \chi_h)$ at a single step. -/
abbrev BanditDisc (K : ℕ) : Type :=
  Fin K × Fin K × Bool

/-- Full single-step realization $((a^{\mathsf{pm}}_h, a^{\mathsf{own}}_h, \chi_h), R_h)$
recorded in the full trajectory $\mathcal{D}$ (`proof-minimax-lb.tex:10`). -/
abbrev BanditStep (K : ℕ) : Type :=
  BanditDisc K × ℝ

/-- Observable single-step outcome $(a^{\mathsf{ac}}_h, \chi_h, R_h)$ visible to the policy-maker
(`problem.tex:103`, `MAB-ub.tex:125`). -/
abbrev ObsStep (K : ℕ) : Type :=
  Fin K × Bool × ℝ

/-- Space of $s$-step full bandit trajectories `(Fin s → BanditStep K)`. -/
abbrev BanditHist (K s : ℕ) : Type :=
  Fin s → BanditStep K

variable {K : ℕ}

/-- Recommended arm $a^{\mathsf{pm}}$ of a discrete step triple. -/
def discPm (d : BanditDisc K) : Fin K := d.1

/-- Own-policy arm $a^{\mathsf{own}}$ of a discrete step triple. -/
def discOwn (d : BanditDisc K) : Fin K := d.2.1

/-- Compliance indicator $\chi \in \mathrm{Bool}$ of a discrete step triple. -/
def discChi (d : BanditDisc K) : Bool := d.2.2

/-- Executed arm $a^{\mathsf{ac}} = \mathrm{executedArm}\,\chi\,a^{\mathsf{pm}}\,a^{\mathsf{own}}$
of a discrete step triple. -/
def discAc (d : BanditDisc K) : Fin K :=
  executedArm d.2.2 d.1 d.2.1

/-- Recommended arm $a^{\mathsf{pm}}$ of a full step. -/
def stepPm (x : BanditStep K) : Fin K := discPm x.1

/-- Own-policy arm $a^{\mathsf{own}}$ of a full step. -/
def stepOwn (x : BanditStep K) : Fin K := discOwn x.1

/-- Compliance bit $\chi$ of a full step. -/
def stepChi (x : BanditStep K) : Bool := discChi x.1

/-- Realized reward $R$ of a full step. -/
def stepReward (x : BanditStep K) : ℝ := x.2

/-- Executed arm $a^{\mathsf{ac}}$ of a full step. -/
def stepAc (x : BanditStep K) : Fin K := discAc x.1

/-- Observable triple $(a^{\mathsf{ac}}, \chi, R)$ extracted from a full step. -/
def stepObs (x : BanditStep K) : ObsStep K :=
  (stepAc x, stepChi x, stepReward x)

@[simp, grind =]
theorem discPm_mk (a_pm a_own : Fin K) (χ : Bool) : discPm (a_pm, a_own, χ) = a_pm := by rfl

@[simp, grind =]
theorem discOwn_mk (a_pm a_own : Fin K) (χ : Bool) : discOwn (a_pm, a_own, χ) = a_own := by rfl

@[simp, grind =]
theorem discChi_mk (a_pm a_own : Fin K) (χ : Bool) : discChi (a_pm, a_own, χ) = χ := by rfl

@[simp, grind =]
theorem discAc_mk (a_pm a_own : Fin K) (χ : Bool) :
    discAc (a_pm, a_own, χ) = executedArm χ a_pm a_own := by rfl

@[simp, grind =]
theorem stepPm_mk (d : BanditDisc K) (r : ℝ) : stepPm (d, r) = d.1 := by rfl

@[simp, grind =]
theorem stepOwn_mk (d : BanditDisc K) (r : ℝ) : stepOwn (d, r) = d.2.1 := by rfl

@[simp, grind =]
theorem stepChi_mk (d : BanditDisc K) (r : ℝ) : stepChi (d, r) = d.2.2 := by rfl

@[simp, grind =]
theorem stepReward_mk (d : BanditDisc K) (r : ℝ) : stepReward (d, r) = r := by rfl

@[simp, grind =]
theorem stepAc_mk (d : BanditDisc K) (r : ℝ) :
    stepAc (d, r) = executedArm d.2.2 d.1 d.2.1 := by rfl

theorem discAc_apply (d : BanditDisc K) :
    discAc d = executedArm d.2.2 d.1 d.2.1 := by rfl

theorem stepPm_apply (x : BanditStep K) : stepPm x = x.1.1 := by rfl

theorem stepOwn_apply (x : BanditStep K) : stepOwn x = x.1.2.1 := by rfl

theorem stepChi_apply (x : BanditStep K) : stepChi x = x.1.2.2 := by rfl

theorem stepReward_apply (x : BanditStep K) : stepReward x = x.2 := by rfl

theorem stepAc_apply (x : BanditStep K) : stepAc x = discAc x.1 := by rfl

@[simp, grind =]
theorem stepObs_apply (x : BanditStep K) :
    stepObs x = (stepAc x, stepChi x, stepReward x) := by rfl

theorem measurable_stepPm : Measurable (stepPm (K := K)) := by
  have heq : (stepPm (K := K)) = discPm ∘ Prod.fst := funext fun _ ↦ rfl
  rw [heq]
  exact (measurable_of_finite _).comp measurable_fst

theorem measurable_stepOwn : Measurable (stepOwn (K := K)) := by
  have heq : (stepOwn (K := K)) = discOwn ∘ Prod.fst := funext fun _ ↦ rfl
  rw [heq]
  exact (measurable_of_finite _).comp measurable_fst

theorem measurable_stepChi : Measurable (stepChi (K := K)) := by
  have heq : (stepChi (K := K)) = discChi ∘ Prod.fst := funext fun _ ↦ rfl
  rw [heq]
  exact (measurable_of_finite _).comp measurable_fst

theorem measurable_stepReward : Measurable (stepReward (K := K)) := by
  have heq : (stepReward (K := K)) = Prod.snd := funext fun _ ↦ rfl
  rw [heq]
  exact measurable_snd

theorem measurable_stepAc : Measurable (stepAc (K := K)) := by
  have heq : (stepAc (K := K)) = discAc ∘ Prod.fst := funext fun _ ↦ rfl
  rw [heq]
  exact (measurable_of_finite _).comp measurable_fst

theorem measurable_stepObs : Measurable (stepObs (K := K)) := by
  have heq : (stepObs (K := K)) = fun x ↦ (stepAc x, stepChi x, stepReward x) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact measurable_stepAc.prodMk (measurable_stepChi.prodMk measurable_stepReward)

/-- Measurable equivalence between `BanditHist K s × BanditStep K` and `BanditHist K (s + 1)`
by appending the `(s + 1)`-st step at `Fin.last s`. -/
def snocEquiv (K s : ℕ) : (BanditHist K s × BanditStep K) ≃ᵐ BanditHist K (s + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last s))
  left_inv p := by ext <;> simp
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Measurable fun p : BanditHist K s × BanditStep K ↦
        (Fin.snoc p.1 p.2 : BanditHist K (s + 1)) (Fin.last s)
      simp_rw [Fin.snoc_last]
      exact measurable_snd
    · change Measurable fun p : BanditHist K s × BanditStep K ↦
        (Fin.snoc p.1 p.2 : BanditHist K (s + 1)) j.castSucc
      simp_rw [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last s))

@[simp, grind =]
theorem snocEquiv_apply (s : ℕ) (h : BanditHist K s) (x : BanditStep K) :
    snocEquiv K s (h, x) = Fin.snoc h x := by
  unfold snocEquiv
  rfl

@[simp, grind =]
theorem snocEquiv_symm_apply (s : ℕ) (f : BanditHist K (s + 1)) :
    (snocEquiv K s).symm f = (Fin.init f, f (Fin.last s)) := by
  unfold snocEquiv
  rfl

/-- Extract the observable history $(a^{\mathsf{ac}}_i, \chi_i, R_i)_{0 \le i < s}$ from a full
history of length $s$. -/
def obsPrefix {K s : ℕ} (h : BanditHist K s) : Fin s → ObsStep K :=
  fun i ↦ stepObs (h i)

@[simp, grind =]
theorem obsPrefix_apply {s : ℕ} (h : BanditHist K s) (i : Fin s) :
    obsPrefix h i = stepObs (h i) := by rfl

theorem measurable_obsPrefix (K s : ℕ) : Measurable (obsPrefix (K := K) (s := s)) := by
  have heq : (obsPrefix (K := K) (s := s)) = fun h i ↦ stepObs (h i) := funext fun _ ↦ rfl
  rw [heq]
  exact Measurable.of_eval fun i ↦ measurable_stepObs.comp (measurable_pi_apply i)

/-- Extract the 1-indexed recommended arm sequence from a prefix history of length `s`, defaulting
to `0` outside `[1, s]`. -/
def histPmSeq [NeZero K] {s : ℕ} (h : BanditHist K s) (j : ℕ) : Fin K :=
  if hj : 1 ≤ j ∧ j ≤ s then stepPm (h ⟨j - 1, by omega⟩) else 0

theorem measurable_histPmSeq [NeZero K] (s j : ℕ) :
    Measurable (fun h : BanditHist K s ↦ histPmSeq h j) := by
  have heq : (fun h : BanditHist K s ↦ histPmSeq h j) =
      fun h ↦ if hj : 1 ≤ j ∧ j ≤ s then stepPm (h ⟨j - 1, by omega⟩) else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  split_ifs
  · exact measurable_stepPm.comp (measurable_pi_apply _)
  · exact measurable_const

/-- Prefix projection from `BanditHist K H` to `BanditHist K i` for `i ≤ H`. -/
def prefixProj {K : ℕ} (H i : ℕ) (hi : i ≤ H) (ω : BanditHist K H) : BanditHist K i :=
  fun j ↦ ω (Fin.castLE hi j)

@[simp, grind =]
theorem prefixProj_apply {H i : ℕ} (hi : i ≤ H) (ω : BanditHist K H) (j : Fin i) :
    prefixProj H i hi ω j = ω (Fin.castLE hi j) := by rfl

@[simp, grind =]
theorem prefixProj_refl (H : ℕ) (ω : BanditHist K H) :
    prefixProj H H le_rfl ω = ω := by
  funext j
  simp

theorem prefixProj_succ_lt {H i : ℕ} (hi : i < H + 1) (ω : BanditHist K H) (x : BanditStep K) :
    prefixProj (H + 1) i hi.le (Fin.snoc ω x) =
      prefixProj H i (Nat.lt_succ_iff.mp hi) ω := by
  funext j
  simp only [prefixProj_apply]
  have hcast : Fin.castLE hi.le j = (Fin.castLE (Nat.lt_succ_iff.mp hi) j).castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

theorem measurable_prefixProj (H i : ℕ) (hi : i ≤ H) :
    Measurable (prefixProj (K := K) H i hi) := by
  have heq : (prefixProj (K := K) H i hi) = fun ω j ↦ ω (Fin.castLE hi j) := funext fun _ ↦ rfl
  rw [heq]
  exact Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE hi j)

theorem prefixProj_prefixProj {H j i : ℕ} (hij : i ≤ j) (hjH : j ≤ H) (ω : BanditHist K H) :
    prefixProj j i hij (prefixProj H j hjH ω) = prefixProj H i (hij.trans hjH) ω := by rfl

/-- 1-indexed recommended arm $a^{\mathsf{pm}}_h$ extracted from a trajectory `ω : BanditHist K H`
(defaults to `0` if `h = 0` or `h > H`). -/
def trajPm [NeZero K] (H h : ℕ) (ω : BanditHist K H) : Fin K :=
  if hh : 1 ≤ h ∧ h ≤ H then stepPm (ω ⟨h - 1, by omega⟩) else 0

/-- 1-indexed own-policy arm $a^{\mathsf{own}}_h$ extracted from `ω : BanditHist K H`. -/
def trajOwn [NeZero K] (H h : ℕ) (ω : BanditHist K H) : Fin K :=
  if hh : 1 ≤ h ∧ h ≤ H then stepOwn (ω ⟨h - 1, by omega⟩) else 0

/-- 1-indexed compliance bit $\chi_h \in \mathrm{Bool}$ extracted from a trajectory
`ω : BanditHist K H`. -/
def trajChi (H h : ℕ) (ω : BanditHist K H) : Bool :=
  if hh : 1 ≤ h ∧ h ≤ H then stepChi (ω ⟨h - 1, by omega⟩) else false

/-- 1-indexed observed reward $R_h(a^{\mathsf{ac}}_h)$ extracted from a trajectory
`ω : BanditHist K H`. -/
def trajReward (H h : ℕ) (ω : BanditHist K H) : ℝ :=
  if hh : 1 ≤ h ∧ h ≤ H then stepReward (ω ⟨h - 1, by omega⟩) else 0

/-- 1-indexed executed arm $a^{\mathsf{ac}}_h$ extracted from a trajectory `ω : BanditHist K H`. -/
def trajAc [NeZero K] (H h : ℕ) (ω : BanditHist K H) : Fin K :=
  executedArm (trajChi H h ω) (trajPm H h ω) (trajOwn H h ω)

/-- 1-indexed trust level $t_h$ along a trajectory `ω : BanditHist K H`. -/
def trajTrust [NeZero K] (E : TrustAwareBanditEnv K) (H h : ℕ) (ω : BanditHist K H) : ℝ :=
  trustLevel E.trustSet (fun j ↦ trajPm H j ω) h

theorem trajPm_def [NeZero K] (H h : ℕ) (ω : BanditHist K H) :
    trajPm H h ω = if hh : 1 ≤ h ∧ h ≤ H then stepPm (ω ⟨h - 1, by omega⟩) else 0 := by rfl

theorem trajOwn_def [NeZero K] (H h : ℕ) (ω : BanditHist K H) :
    trajOwn H h ω = if hh : 1 ≤ h ∧ h ≤ H then stepOwn (ω ⟨h - 1, by omega⟩) else 0 := by rfl

theorem trajChi_def (H h : ℕ) (ω : BanditHist K H) :
    trajChi H h ω = if hh : 1 ≤ h ∧ h ≤ H then stepChi (ω ⟨h - 1, by omega⟩) else false := by rfl

theorem trajReward_def (H h : ℕ) (ω : BanditHist K H) :
    trajReward H h ω = if hh : 1 ≤ h ∧ h ≤ H then stepReward (ω ⟨h - 1, by omega⟩) else 0 := by rfl

theorem trajAc_def [NeZero K] (H h : ℕ) (ω : BanditHist K H) :
    trajAc H h ω = executedArm (trajChi H h ω) (trajPm H h ω) (trajOwn H h ω) := by rfl

theorem trajTrust_def [NeZero K] (E : TrustAwareBanditEnv K) (H h : ℕ) (ω : BanditHist K H) :
    trajTrust E H h ω = trustLevel E.trustSet (fun j ↦ trajPm H j ω) h := by rfl

theorem trajAc_eq_stepAc [NeZero K] {H h : ℕ} (hh : 1 ≤ h ∧ h ≤ H) (ω : BanditHist K H) :
    trajAc H h ω = stepAc (ω ⟨h - 1, by omega⟩) := by
  simp [trajAc_def, trajChi_def, trajPm_def, trajOwn_def, hh, stepAc, stepChi, stepPm, stepOwn,
    discAc, discChi, discPm, discOwn]

theorem measurable_trajPm [NeZero K] (H h : ℕ) : Measurable (trajPm (K := K) H h) := by
  have heq : (trajPm (K := K) H h) =
      fun ω ↦ if hh : 1 ≤ h ∧ h ≤ H then stepPm (ω ⟨h - 1, by omega⟩) else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  split_ifs
  · exact measurable_stepPm.comp (measurable_pi_apply _)
  · exact measurable_const

theorem measurable_trajOwn [NeZero K] (H h : ℕ) : Measurable (trajOwn (K := K) H h) := by
  have heq : (trajOwn (K := K) H h) =
      fun ω ↦ if hh : 1 ≤ h ∧ h ≤ H then stepOwn (ω ⟨h - 1, by omega⟩) else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  split_ifs
  · exact measurable_stepOwn.comp (measurable_pi_apply _)
  · exact measurable_const

theorem measurable_trajChi (H h : ℕ) : Measurable (trajChi (K := K) H h) := by
  have heq : (trajChi (K := K) H h) =
      fun ω ↦ if hh : 1 ≤ h ∧ h ≤ H then stepChi (ω ⟨h - 1, by omega⟩) else false :=
    funext fun _ ↦ rfl
  rw [heq]
  split_ifs
  · exact measurable_stepChi.comp (measurable_pi_apply _)
  · exact measurable_const

theorem measurable_trajReward (H h : ℕ) : Measurable (trajReward (K := K) H h) := by
  have heq : (trajReward (K := K) H h) =
      fun ω ↦ if hh : 1 ≤ h ∧ h ≤ H then stepReward (ω ⟨h - 1, by omega⟩) else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  split_ifs
  · exact measurable_stepReward.comp (measurable_pi_apply _)
  · exact measurable_const

theorem measurable_trajAc [NeZero K] (H h : ℕ) : Measurable (trajAc (K := K) H h) := by
  have heq : trajAc (K := K) H h =
      (fun t : Fin K × Fin K × Bool ↦ executedArm t.2.2 t.1 t.2.1) ∘
        fun ω ↦ (trajPm H h ω, trajOwn H h ω, trajChi H h ω) := by
    funext ω; rfl
  rw [heq]
  exact (measurable_of_finite _).comp
    ((measurable_trajPm H h).prodMk ((measurable_trajOwn H h).prodMk (measurable_trajChi H h)))

theorem measurable_trajTrust [NeZero K] (E : TrustAwareBanditEnv K) (H h : ℕ) :
    Measurable (trajTrust E H h) := by
  have heq : trajTrust E H h =
      (fun f : Fin H → Fin K ↦
        trustLevel E.trustSet (fun j ↦ if hj : 1 ≤ j ∧ j ≤ H then f ⟨j - 1, by omega⟩ else 0) h) ∘
        fun ω (i : Fin H) ↦ stepPm (ω i) := by
    funext ω
    simp only [trajTrust_def, trustLevel_def, trustAlpha_def, trustBeta_def, Function.comp_apply,
      trajPm_def]
  rw [heq]
  exact (measurable_of_finite _).comp
    (Measurable.of_eval fun i ↦ measurable_stepPm.comp (measurable_pi_apply i))

theorem trajPm_prefixProj [NeZero K] {H i j : ℕ} (hi : i ≤ H) (hj : j ≤ i)
    (ω : BanditHist K H) :
    histPmSeq (prefixProj H i hi ω) j = trajPm H j ω := by
  simp only [histPmSeq, trajPm_def, prefixProj_apply]
  by_cases hj1 : 1 ≤ j
  · have hjH : j ≤ H := hj.trans hi
    simp [hj1, hj, hjH]
  · simp [hj1]

theorem trajPm_eq_prefixProj [NeZero K] {H i h : ℕ} (hi : i ≤ H) (hh : h ≤ i)
    (ω : BanditHist K H) :
    trajPm H h ω = trajPm i h (prefixProj H i hi ω) := by
  rw [trajPm_def, trajPm_def]
  by_cases h1 : 1 ≤ h
  · have hhH : h ≤ H := hh.trans hi
    simp [h1, hh, hhH, prefixProj_apply]
  · simp [h1]

theorem trajOwn_eq_prefixProj [NeZero K] {H i h : ℕ} (hi : i ≤ H) (hh : h ≤ i)
    (ω : BanditHist K H) :
    trajOwn H h ω = trajOwn i h (prefixProj H i hi ω) := by
  rw [trajOwn_def, trajOwn_def]
  by_cases h1 : 1 ≤ h
  · have hhH : h ≤ H := hh.trans hi
    simp [h1, hh, hhH, prefixProj_apply]
  · simp [h1]

theorem trajChi_eq_prefixProj {H i h : ℕ} (hi : i ≤ H) (hh : h ≤ i) (ω : BanditHist K H) :
    trajChi H h ω = trajChi i h (prefixProj H i hi ω) := by
  rw [trajChi_def, trajChi_def]
  by_cases h1 : 1 ≤ h
  · have hhH : h ≤ H := hh.trans hi
    simp [h1, hh, hhH, prefixProj_apply]
  · simp [h1]

theorem trajReward_eq_prefixProj {H i h : ℕ} (hi : i ≤ H) (hh : h ≤ i) (ω : BanditHist K H) :
    trajReward H h ω = trajReward i h (prefixProj H i hi ω) := by
  rw [trajReward_def, trajReward_def]
  by_cases h1 : 1 ≤ h
  · have hhH : h ≤ H := hh.trans hi
    simp [h1, hh, hhH, prefixProj_apply]
  · simp [h1]

theorem trajAc_eq_prefixProj [NeZero K] {H i h : ℕ} (hi : i ≤ H) (hh : h ≤ i)
    (ω : BanditHist K H) :
    trajAc H h ω = trajAc i h (prefixProj H i hi ω) := by
  rw [trajAc_def, trajAc_def, trajChi_eq_prefixProj hi hh, trajPm_eq_prefixProj hi hh,
    trajOwn_eq_prefixProj hi hh]

theorem trajTrust_eq_prefixProj [NeZero K] (E : TrustAwareBanditEnv K) {H i : ℕ} (hi : i ≤ H)
    (ω : BanditHist K H) :
    trajTrust E H (i + 1) ω =
      trustLevel E.trustSet (histPmSeq (prefixProj H i hi ω)) (i + 1) := by
  rw [trajTrust_def, trustLevel_def, trustLevel_def, trustAlpha_def, trustAlpha_def,
    trustBeta_def, trustBeta_def]
  have hcongr1 :
      (∑ j ∈ Finset.Ico 1 (i + 1), if trajPm H j ω ∈ E.trustSet then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Ico 1 (i + 1),
          if histPmSeq (prefixProj H i hi ω) j ∈ E.trustSet then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    rw [trajPm_prefixProj hi hji ω]
  have hcongr2 :
      (∑ j ∈ Finset.Ico 1 (i + 1), if trajPm H j ω ∉ E.trustSet then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Ico 1 (i + 1),
          if histPmSeq (prefixProj H i hi ω) j ∉ E.trustSet then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    rw [trajPm_prefixProj hi hji ω]
  rw [hcongr1, hcongr2]

theorem trajTrust_eq_trajTrust_prefixProj [NeZero K] (E : TrustAwareBanditEnv K) {H i h : ℕ}
    (hi : i ≤ H) (hh : h ≤ i + 1) (ω : BanditHist K H) :
    trajTrust E H h ω = trajTrust E i h (prefixProj H i hi ω) := by
  rw [trajTrust_def, trajTrust_def, trustLevel_def, trustLevel_def, trustAlpha_def, trustAlpha_def,
    trustBeta_def, trustBeta_def]
  have hcongr1 :
      (∑ j ∈ Finset.Ico 1 h, if trajPm H j ω ∈ E.trustSet then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Ico 1 h,
          if trajPm i j (prefixProj H i hi ω) ∈ E.trustSet then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := by
      have hjh : j < h := (Finset.mem_Ico.mp hj).2
      omega
    rw [trajPm_eq_prefixProj hi hji ω]
  have hcongr2 :
      (∑ j ∈ Finset.Ico 1 h, if trajPm H j ω ∉ E.trustSet then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Ico 1 h,
          if trajPm i j (prefixProj H i hi ω) ∉ E.trustSet then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := by
      have hjh : j < h := (Finset.mem_Ico.mp hj).2
      omega
    rw [trajPm_eq_prefixProj hi hji ω]
  rw [hcongr1, hcongr2]

/-- Observable prefix agreement: for `i : Fin s` (`s ≤ H`), entry `i` of
`obsPrefix (prefixProj H s hs ω)` records `(trajAc H (i + 1) ω, trajChi H (i + 1) ω,
trajReward H (i + 1) ω)`. -/
theorem obsPrefix_prefixProj_apply [NeZero K] {H s : ℕ} (hs : s ≤ H) (ω : BanditHist K H)
    (i : Fin s) :
    obsPrefix (prefixProj H s hs ω) i =
      (trajAc H (i.1 + 1) ω, trajChi H (i.1 + 1) ω, trajReward H (i.1 + 1) ω) := by
  have h1 : 1 ≤ i.1 + 1 := Nat.succ_pos _
  have hle : i.1 + 1 ≤ H := Nat.lt_of_lt_of_le i.isLt hs
  simp only [obsPrefix_apply, prefixProj_apply, stepObs_apply]
  have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin H) = Fin.castLE hs i :=
    Fin.ext (Nat.add_sub_cancel i.1 1)
  have hac : trajAc H (i.1 + 1) ω = stepAc (ω (Fin.castLE hs i)) := by
    rw [trajAc_eq_stepAc ⟨h1, hle⟩ ω, hidx]
  have hchi : trajChi H (i.1 + 1) ω = stepChi (ω (Fin.castLE hs i)) := by
    rw [trajChi_def]
    simp only [h1, hle, and_self, ↓reduceDIte]
    rw [hidx]
  have hrew : trajReward H (i.1 + 1) ω = stepReward (ω (Fin.castLE hs i)) := by
    rw [trajReward_def]
    simp only [h1, hle, and_self, ↓reduceDIte]
    rw [hidx]
  rw [hac, hchi, hrew]

/-- Total number of times arm $k \in \mathrm{Fin}\,K$ is pulled by the implementer over steps
$h \in \{1, \dots, H\}$ (`proof-minimax-lb.tex:13, 29`). -/
def pullCount (a_ac : ℕ → Fin K) (H : ℕ) (k : Fin K) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, if a_ac h = k then (1 : ℝ) else 0

/-- Definitional unfolding of `pullCount`. -/
theorem pullCount_def (a_ac : ℕ → Fin K) (H : ℕ) (k : Fin K) :
    pullCount a_ac H k = ∑ h ∈ Finset.Icc 1 H, if a_ac h = k then (1 : ℝ) else 0 := by rfl

/-- Every arm's pull count is nonnegative. -/
theorem pullCount_nonneg (a_ac : ℕ → Fin K) (H : ℕ) (k : Fin K) :
    0 ≤ pullCount a_ac H k :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Every arm's pull count over horizon $H$ is at most $H$. -/
theorem pullCount_le_horizon (a_ac : ℕ → Fin K) (H : ℕ) (k : Fin K) :
    pullCount a_ac H k ≤ H := by
  calc pullCount a_ac H k
      ≤ ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = H := by simp [Nat.card_Icc]

/-- The sum of pull counts over all arms $k \in \mathrm{Fin}\,K$ equals the horizon $H$. -/
theorem sum_pullCount_eq_horizon (a_ac : ℕ → Fin K) (H : ℕ) :
    ∑ k : Fin K, pullCount a_ac H k = H := by
  simp_rw [pullCount_def]
  rw [Finset.sum_comm]
  have h1 : ∀ h : ℕ, (∑ k : Fin K, if a_ac h = k then (1 : ℝ) else 0) = 1 := fun h ↦ by simp
  simp_rw [h1]
  simp [Nat.card_Icc]

/-- Measurability of the trajectory pull count `pullCount (fun h ↦ trajAc H h ω) t k`. -/
theorem measurable_pullCount_trajAc [NeZero K] (H t : ℕ) (k : Fin K) :
    Measurable (fun ω : BanditHist K H ↦ pullCount (fun h ↦ trajAc H h ω) t k) := by
  simp_rw [pullCount_def]
  refine Finset.measurable_sum (Finset.Icc 1 t) fun h _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_trajAc H h) measurable_const)
    measurable_const measurable_const

/-- An admissible causal policy (`problem.tex:103`, `MAB-ub.tex:125`) choosing a distribution over
arms at step `h = s + 1` as a measurable function of the observable history `(a_ac, χ, R)_{1..s}`.
-/
@[ext]
structure AdmissiblePolicy (K : ℕ) where
  /-- Causal recommendation distribution $\pi^{\mathsf{pm}}_{s+1}(\cdot \mid \mathcal{H}_s)$. -/
  choose : (s : ℕ) → (Fin s → ObsStep K) → PMF (Fin K)
  /-- Measurability of singleton weights with respect to the observable history σ-algebra. -/
  measurable_choose : ∀ (s : ℕ) (a : Fin K), Measurable fun h ↦ (choose s h a : ℝ≥0∞)

/-- Helper constructor for `AdmissiblePolicy K` when the step policy factors through a measurable
finite-valued summary `summary : (Fin s → ObsStep K) → α`. -/
def AdmissiblePolicy.ofFiniteSummary {K : ℕ} (α : ℕ → Type*) [∀ s, MeasurableSpace (α s)]
    [∀ s, MeasurableSingletonClass (α s)] [∀ s, Finite (α s)]
    (summary : (s : ℕ) → (Fin s → ObsStep K) → α s)
    (hsum : ∀ s, Measurable (summary s)) (rule : (s : ℕ) → α s → PMF (Fin K)) :
    AdmissiblePolicy K where
  choose s h := rule s (summary s h)
  measurable_choose s a := (measurable_of_finite (fun x ↦ (rule s x a : ℝ≥0∞))).comp (hsum s)

end HistoryAndPolicy

/-! ### Step kernels, trajectory measure, and prefix marginals -/

section TrajectoryMeasure

variable {K : ℕ} [NeZero K]

private def stepDiscWeight (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ)
    (h : BanditHist K s) (d : BanditDisc K) : ℝ≥0∞ :=
  pol.choose s (obsPrefix h) d.1 * E.ownPolicy (s + 1) d.2.1 *
    if d.2.2 then ENNReal.ofReal (trustLevel E.trustSet (histPmSeq h) (s + 1))
    else ENNReal.ofReal (1 - trustLevel E.trustSet (histPmSeq h) (s + 1))

private lemma sum_stepDiscWeight_eq_one (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    (s : ℕ) (h : BanditHist K s) :
    ∑ d : BanditDisc K, stepDiscWeight E pol s h d = 1 := by
  have ht_nn := trustLevel_nonneg E.trustSet (histPmSeq h) (s + 1)
  have ht1_nn := one_sub_trustLevel_nonneg E.trustSet (histPmSeq h) (s + 1)
  have hbool :
      ENNReal.ofReal (trustLevel E.trustSet (histPmSeq h) (s + 1)) +
        ENNReal.ofReal (1 - trustLevel E.trustSet (histPmSeq h) (s + 1)) = 1 := by
    rw [← ENNReal.ofReal_add ht_nn ht1_nn]
    norm_num
  have hsum_bool : ∀ a_pm a_own : Fin K,
      ∑ b : Bool, stepDiscWeight E pol s h (a_pm, a_own, b) =
        pol.choose s (obsPrefix h) a_pm * E.ownPolicy (s + 1) a_own := fun a_pm a_own ↦ by
    simp only [stepDiscWeight, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← mul_add, hbool,
      mul_one]
  calc ∑ d : BanditDisc K, stepDiscWeight E pol s h d
      = ∑ a_pm : Fin K, ∑ a_own : Fin K, ∑ b : Bool,
          stepDiscWeight E pol s h (a_pm, a_own, b) := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ a_pm : Fin K, ∑ a_own : Fin K,
          pol.choose s (obsPrefix h) a_pm * E.ownPolicy (s + 1) a_own := by
        simp_rw [hsum_bool]
    _ = ∑ a_pm : Fin K, pol.choose s (obsPrefix h) a_pm *
          ∑ a_own : Fin K, E.ownPolicy (s + 1) a_own := by
        simp_rw [Finset.mul_sum]
    _ = ∑ a_pm : Fin K, pol.choose s (obsPrefix h) a_pm := by
        have hown : (∑ a_own : Fin K, E.ownPolicy (s + 1) a_own) = 1 :=
          (tsum_fintype fun a_own ↦ E.ownPolicy (s + 1) a_own).symm.trans
            (E.ownPolicy (s + 1)).tsum_coe
        simp_rw [hown, mul_one]
    _ = 1 :=
        (tsum_fintype fun a_pm ↦ pol.choose s (obsPrefix h) a_pm).symm.trans
          (pol.choose s (obsPrefix h)).tsum_coe

/-- Discrete joint PMF over `(a_pm, a_own, χ)` at step `s` (`h = s + 1`) given history `h`. -/
def stepDiscPMF (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ)
    (h : BanditHist K s) : PMF (BanditDisc K) :=
  PMF.ofFintype (stepDiscWeight E pol s h) (sum_stepDiscWeight_eq_one E pol s h)

@[simp, grind =]
theorem stepDiscPMF_apply (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ)
    (h : BanditHist K s) (d : BanditDisc K) :
    (stepDiscPMF E pol s h d : ℝ≥0∞) =
      pol.choose s (obsPrefix h) d.1 * E.ownPolicy (s + 1) d.2.1 *
        if d.2.2 then ENNReal.ofReal (trustLevel E.trustSet (histPmSeq h) (s + 1))
        else ENNReal.ofReal (1 - trustLevel E.trustSet (histPmSeq h) (s + 1)) := by rfl

private lemma measurable_stepDiscPMF_apply (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    (s : ℕ) (d : BanditDisc K) :
    Measurable (fun h : BanditHist K s ↦ (stepDiscPMF E pol s h d : ℝ≥0∞)) := by
  have hm1 : Measurable fun h : BanditHist K s ↦ pol.choose s (obsPrefix h) d.1 :=
    (pol.measurable_choose s d.1).comp (measurable_obsPrefix K s)
  have hm3 : Measurable fun h : BanditHist K s ↦
      if d.2.2 then ENNReal.ofReal (trustLevel E.trustSet (histPmSeq h) (s + 1))
      else ENNReal.ofReal (1 - trustLevel E.trustSet (histPmSeq h) (s + 1)) := by
    have hhist : Measurable (fun h : BanditHist K s ↦ fun j : Fin (s + 1) ↦ histPmSeq h j) :=
      Measurable.of_eval fun j ↦ measurable_histPmSeq s j
    have hfin : Measurable (fun f : Fin (s + 1) → Fin K ↦
        if d.2.2 then ENNReal.ofReal (trustLevel E.trustSet (fun j ↦ if hj : j < s + 1 then
          f ⟨j, hj⟩ else 0) (s + 1))
        else ENNReal.ofReal (1 - trustLevel E.trustSet (fun j ↦ if hj : j < s + 1 then
          f ⟨j, hj⟩ else 0) (s + 1))) :=
      measurable_of_finite _
    have heq : (fun h : BanditHist K s ↦
        if d.2.2 then ENNReal.ofReal (trustLevel E.trustSet (histPmSeq h) (s + 1))
        else ENNReal.ofReal (1 - trustLevel E.trustSet (histPmSeq h) (s + 1))) =
        (fun f : Fin (s + 1) → Fin K ↦
          if d.2.2 then ENNReal.ofReal (trustLevel E.trustSet (fun j ↦ if hj : j < s + 1 then
            f ⟨j, hj⟩ else 0) (s + 1))
          else ENNReal.ofReal (1 - trustLevel E.trustSet (fun j ↦ if hj : j < s + 1 then
            f ⟨j, hj⟩ else 0) (s + 1))) ∘
          (fun h : BanditHist K s ↦ fun j : Fin (s + 1) ↦ histPmSeq h j) := by
      ext h
      have hsub : ∀ h' : BanditHist K s,
          trustLevel E.trustSet (fun j ↦ if hj : j < s + 1 then histPmSeq h' j else 0) (s + 1) =
            trustLevel E.trustSet (histPmSeq h') (s + 1) := fun h' ↦ by
        simp only [trustLevel_def, trustAlpha_def, trustBeta_def]
        have hc1 :
            (∑ j ∈ Finset.Ico 1 (s + 1),
              if (if hj : j < s + 1 then histPmSeq h' j else 0) ∈ E.trustSet then (1 : ℝ)
              else 0) =
              ∑ j ∈ Finset.Ico 1 (s + 1), if histPmSeq h' j ∈ E.trustSet then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2]
        have hc2 :
            (∑ j ∈ Finset.Ico 1 (s + 1),
              if (if hj : j < s + 1 then histPmSeq h' j else 0) ∉ E.trustSet then (1 : ℝ)
              else 0) =
              ∑ j ∈ Finset.Ico 1 (s + 1),
                if histPmSeq h' j ∉ E.trustSet then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2]
        rw [hc1, hc2]
      simp only [Function.comp_apply, hsub h]
    rw [heq]
    exact hfin.comp hhist
  exact (hm1.mul measurable_const).mul hm3

/-- Markov kernel sampling `(a_pm, a_own, χ)` at step `s` given history `h : BanditHist K s`. -/
def stepDiscKernel (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ) :
    Kernel (BanditHist K s) (BanditDisc K) :=
  Kernel.mk (fun h ↦ (stepDiscPMF E pol s h).toMeasure) <| by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    classical
    have heq : (fun h : BanditHist K s ↦ (stepDiscPMF E pol s h).toMeasure S) =
        fun h ↦ ∑ d ∈ S.toFinset, (stepDiscPMF E pol s h d : ℝ≥0∞) := by
      ext h
      rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS, PMF.toOuterMeasure_apply,
        tsum_fintype]
      simp only [Set.indicator_apply, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext d; simp) fun _ _ ↦ rfl
    rw [heq]
    exact Finset.measurable_sum _ fun d _ ↦ measurable_stepDiscPMF_apply E pol s d

instance instIsMarkovKernelStepDiscKernel (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    (s : ℕ) : IsMarkovKernel (stepDiscKernel E pol s) :=
  ⟨fun h ↦ by change IsProbabilityMeasure (stepDiscPMF E pol s h).toMeasure; infer_instance⟩

/-- Markov kernel sampling the executed arm's reward `R ~ E.rewardLaw (discAc d)`. -/
def stepRewKernel (E : TrustAwareBanditEnv K) : Kernel (BanditDisc K) ℝ :=
  Kernel.ofFunOfCountable fun d ↦ E.rewardLaw (discAc d)

instance instIsMarkovKernelStepRewKernel (E : TrustAwareBanditEnv K) :
    IsMarkovKernel (stepRewKernel E) :=
  ⟨fun d ↦ E.isProb (discAc d)⟩

/-- Full one-step transition kernel `BanditHist K s → BanditStep K` (`proof-minimax-lb.tex:19`). -/
def stepKernel (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ) :
    Kernel (BanditHist K s) (BanditStep K) :=
  stepDiscKernel E pol s ⊗ₖ Kernel.prodMkLeft (BanditHist K s) (stepRewKernel E)

instance instIsMarkovKernelStepKernel (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    (s : ℕ) : IsMarkovKernel (stepKernel E pol s) :=
  Kernel.IsMarkovKernel.compProd _ _

omit [NeZero K] in
theorem stepRewKernel_apply (E : TrustAwareBanditEnv K) (d : BanditDisc K) :
    stepRewKernel E d = E.rewardLaw (discAc d) := by rfl

theorem stepKernel_apply (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ)
    (h : BanditHist K s) :
    stepKernel E pol s h = (stepDiscPMF E pol s h).toMeasure ⊗ₘ (stepRewKernel E) := by
  rw [stepKernel, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

theorem map_fst_stepKernel (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ)
    (h : BanditHist K s) :
    (stepKernel E pol s h).map Prod.fst = (stepDiscPMF E pol s h).toMeasure := by
  rw [stepKernel_apply]
  change ((stepDiscPMF E pol s h).toMeasure ⊗ₘ (stepRewKernel E)).fst =
    (stepDiscPMF E pol s h).toMeasure
  exact Measure.fst_compProd ((stepDiscPMF E pol s h).toMeasure) (stepRewKernel E)

/-- Canonical probability measure $\mathbb{P}_H$ on $H$-step trajectories `BanditHist K H` induced
by policy `pol` interacting with trust-aware bandit environment `E`. -/
def banditTrajMeasure (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) :
    (H : ℕ) → Measure (BanditHist K H)
  | 0 => Measure.dirac Fin.elim0
  | s + 1 => ((banditTrajMeasure E pol s) ⊗ₘ (stepKernel E pol s)).map (snocEquiv K s)

@[simp, grind =]
theorem banditTrajMeasure_zero (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) :
    banditTrajMeasure E pol 0 = Measure.dirac Fin.elim0 := by rfl

@[simp, grind =]
theorem banditTrajMeasure_succ (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ) :
    banditTrajMeasure E pol (s + 1) =
      ((banditTrajMeasure E pol s) ⊗ₘ (stepKernel E pol s)).map (snocEquiv K s) := by rfl

instance instIsProbabilityMeasureBanditTrajMeasure (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) (H : ℕ) :
    IsProbabilityMeasure (banditTrajMeasure E pol H) := by
  induction H with
  | zero =>
    rw [banditTrajMeasure]
    exact inferInstance
  | succ s _ =>
    rw [banditTrajMeasure]
    exact inferInstance

/-- Expected $H$-step cumulative regret $\mathbb{E}[\mathsf{reg}_H(\pi)]$ of policy `pol` in
environment `E` (`problem.tex:97`). -/
def expectedRegret (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (H : ℕ) : ℝ :=
  ∫ ω, trajRegret E.toTrustAwareMAB (fun h ↦ trajAc H h ω) H ∂(banditTrajMeasure E pol H)

theorem expectedRegret_def (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (H : ℕ) :
    expectedRegret E pol H =
      ∫ ω, trajRegret E.toTrustAwareMAB (fun h ↦ trajAc H h ω) H ∂(banditTrajMeasure E pol H) :=
  by rfl

/-- Prefix marginal of `banditTrajMeasure E pol H` under `prefixProj H i hi` equals
`banditTrajMeasure E pol i`. -/
theorem map_prefixProj_banditTrajMeasure (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    {H i : ℕ} (hi : i ≤ H) :
    (banditTrajMeasure E pol H).map (prefixProj H i hi) = banditTrajMeasure E pol i := by
  induction H generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [show prefixProj (K := K) 0 0 le_rfl = id from funext (prefixProj_refl 0), Measure.map_id]
  | succ H ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [show prefixProj (K := K) (H + 1) (H + 1) le_rfl = id from
        funext (prefixProj_refl (H + 1)), Measure.map_id]
    · have hcomp :
          prefixProj (K := K) (H + 1) i hi ∘ (snocEquiv K H) =
            (prefixProj H i (Nat.lt_succ_iff.mp hlt)) ∘ Prod.fst := by
        funext ⟨ω, x⟩
        funext j
        rw [Function.comp_apply, Function.comp_apply, snocEquiv_apply]
        exact congrFun (prefixProj_succ_lt hlt ω x) j
      rw [banditTrajMeasure, Measure.map_map (measurable_prefixProj (H + 1) i hi)
        (snocEquiv K H).measurable, hcomp,
        ← Measure.map_map (measurable_prefixProj H i (Nat.lt_succ_iff.mp hlt)) measurable_fst]
      change (((banditTrajMeasure E pol H) ⊗ₘ (stepKernel E pol H)).fst).map
          (prefixProj H i (Nat.lt_succ_iff.mp hlt)) = banditTrajMeasure E pol i
      rw [Measure.fst_compProd]
      exact ih (Nat.lt_succ_iff.mp hlt)

theorem integral_prefixProj_banditTrajMeasure (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H i : ℕ} (hi : i ≤ H) {f : BanditHist K i → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ ω, f (prefixProj H i hi ω) ∂(banditTrajMeasure E pol H) =
      ∫ a, f a ∂(banditTrajMeasure E pol i) := by
  rw [← integral_map (measurable_prefixProj H i hi).aemeasurable hf.aestronglyMeasurable,
    map_prefixProj_banditTrajMeasure E pol hi]

theorem lintegral_prefixProj_banditTrajMeasure (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H i : ℕ} (hi : i ≤ H) {f : BanditHist K i → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f (prefixProj H i hi ω) ∂(banditTrajMeasure E pol H) =
      ∫⁻ a, f a ∂(banditTrajMeasure E pol i) := by
  rw [← lintegral_map hf (measurable_prefixProj H i hi),
    map_prefixProj_banditTrajMeasure E pol hi]

/-- Explicit finite-sum evaluation of an integrable function over `stepKernel E pol s h`. -/
theorem integral_stepKernel_eq_sum (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (s : ℕ)
    (h : BanditHist K s) {f : BanditStep K → ℝ} (hf : Integrable f (stepKernel E pol s h)) :
    ∫ x, f x ∂(stepKernel E pol s h) =
      ∑ d : BanditDisc K, (stepDiscPMF E pol s h d).toReal *
        ∫ r, f (d, r) ∂(E.rewardLaw (discAc d)) := by
  rw [stepKernel, ProbabilityTheory.integral_compProd hf]
  have hp : stepDiscKernel E pol s h = (stepDiscPMF E pol s h).toMeasure := rfl
  rw [hp, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rfl

/-- Along a trajectory drawn from `banditTrajMeasure E pol H`, every step reward lies in
`[0, 1]` almost surely. -/
theorem ae_trajReward_mem_Icc (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (H h : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure E pol H), trajReward H h ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hh : 1 ≤ h ∧ h ≤ H
  · rcases h with _ | m
    · omega
    · have hm : m + 1 ≤ H := hh.2
      have hstep :
          ∀ᵐ ω₀ ∂(banditTrajMeasure E pol (m + 1)),
            stepReward (ω₀ (Fin.last m)) ∈ Set.Icc (0 : ℝ) 1 := by
        have hmeas_set :
            MeasurableSet {x : BanditStep K | stepReward x ∉ Set.Icc (0 : ℝ) 1} :=
          measurableSet_Icc.compl.preimage measurable_stepReward
        have hmeas_top :
            MeasurableSet {ω₀ : BanditHist K (m + 1) |
              stepReward (ω₀ (Fin.last m)) ∉ Set.Icc (0 : ℝ) 1} :=
          hmeas_set.preimage (measurable_pi_apply (Fin.last m))
        rw [ae_iff, banditTrajMeasure,
          Measure.map_apply (snocEquiv K m).measurable hmeas_top]
        have hpre :
            snocEquiv K m ⁻¹' {ω₀ : BanditHist K (m + 1) |
              stepReward (ω₀ (Fin.last m)) ∉ Set.Icc (0 : ℝ) 1} =
              {p : BanditHist K m × BanditStep K | stepReward p.2 ∉ Set.Icc (0 : ℝ) 1} := by
          ext ⟨ω₀, x⟩
          simp
        have hpre_meas :
            MeasurableSet {p : BanditHist K m × BanditStep K |
              stepReward p.2 ∉ Set.Icc (0 : ℝ) 1} :=
          hmeas_set.preimage measurable_snd
        rw [hpre, Measure.compProd_apply hpre_meas]
        refine (lintegral_eq_zero_iff'
          (Kernel.measurable_kernel_prodMk_left hpre_meas).aemeasurable).mpr
          (ae_of_all _ fun a ↦ ?_)
        dsimp only
        have hpre2_meas :
            MeasurableSet {x : BanditStep K | stepReward x ∉ Set.Icc (0 : ℝ) 1} := hmeas_set
        have hset_eq :
            Prod.mk a ⁻¹' {p : BanditHist K m × BanditStep K |
              stepReward p.2 ∉ Set.Icc (0 : ℝ) 1} =
              {x : BanditStep K | stepReward x ∉ Set.Icc (0 : ℝ) 1} := rfl
        rw [hset_eq, stepKernel_apply, Measure.compProd_apply hpre2_meas]
        refine (lintegral_eq_zero_iff'
          (Kernel.measurable_kernel_prodMk_left hpre2_meas).aemeasurable).mpr
          (ae_of_all _ fun d ↦ ?_)
        dsimp only
        have hrew_eq : (stepRewKernel E) d = E.rewardLaw (discAc d) := rfl
        have hset2 :
            Prod.mk d ⁻¹' {x : BanditStep K | stepReward x ∉ Set.Icc (0 : ℝ) 1} =
              {r : ℝ | r ∉ Set.Icc (0 : ℝ) 1} := by
          ext r; simp
        rw [hrew_eq, hset2]
        exact ae_iff.mp (E.ae_mem_Icc (discAc d))
      have hmap := map_prefixProj_banditTrajMeasure E pol hm
      have hmeas_set :
          MeasurableSet {ω₀ : BanditHist K (m + 1) |
            stepReward (ω₀ (Fin.last m)) ∈ Set.Icc (0 : ℝ) 1} :=
        measurableSet_Icc.preimage (measurable_stepReward.comp (measurable_pi_apply (Fin.last m)))
      have hpre_ae := (ae_map_iff (measurable_prefixProj H (m + 1) hm).aemeasurable hmeas_set).mp
        (hmap.symm ▸ hstep)
      filter_upwards [hpre_ae] with ω hω
      have hrew : trajReward H (m + 1) ω = stepReward (prefixProj H (m + 1) hm ω (Fin.last m)) := by
        rw [trajReward_def]
        simp only [hh, and_self, ↓reduceDIte, prefixProj_apply]
        congr 2
      rw [hrew]
      exact hω
  · filter_upwards with ω
    simp [trajReward_def, hh]

end TrajectoryMeasure

/-! ### Kullback–Leibler divergence decomposition (`proof-minimax-lb.tex:19–33`) -/

section KLDivergenceDecomposition

variable {K : ℕ} [NeZero K]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h1 : μ = (μ.map e).map e.symm := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have h2 : ν = (ν.map e).map e.symm := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  conv_lhs => rw [h1, h2]
  exact InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma stepDiscPMF_eq_of_eq (E₁ E₂ : TrustAwareBanditEnv K)
    (hT : E₁.trustSet = E₂.trustSet) (hown : E₁.ownPolicy = E₂.ownPolicy)
    (pol : AdmissiblePolicy K) (s : ℕ) (h : BanditHist K s) :
    stepDiscPMF E₁ pol s h = stepDiscPMF E₂ pol s h := by
  ext d
  simp [stepDiscPMF_apply, hT, hown]

private lemma klDiv_stepKernel_eq (E₁ E₂ : TrustAwareBanditEnv K)
    (hT : E₁.trustSet = E₂.trustSet) (hown : E₁.ownPolicy = E₂.ownPolicy)
    (pol : AdmissiblePolicy K) (s : ℕ) (h : BanditHist K s) :
    InformationTheory.klDiv (stepKernel E₁ pol s h) (stepKernel E₂ pol s h) =
      ∑ k : Fin K,
        (stepDiscPMF E₁ pol s h).toMeasure {d | discAc d = k} *
          InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k) := by
  rw [stepKernel_apply, stepKernel_apply, stepDiscPMF_eq_of_eq E₁ E₂ hT hown pol s h]
  rw [TauCeti.klDiv_compProd_right]
  have hf :
      (fun d : BanditDisc K ↦
        InformationTheory.klDiv (stepRewKernel E₁ d) (stepRewKernel E₂ d)) =
      fun d : BanditDisc K ↦
        ∑ k : Fin K,
          ({d' : BanditDisc K | discAc d' = k}.indicator (fun _ ↦ 1) d) *
            InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k) := by
    ext d
    change InformationTheory.klDiv (E₁.rewardLaw (discAc d)) (E₂.rewardLaw (discAc d)) = _
    simp [Set.indicator]
  have hind : ∀ k : Fin K,
      Measurable (fun d : BanditDisc K ↦
        {d' : BanditDisc K | discAc d' = k}.indicator (fun _ ↦ (1 : ℝ≥0∞)) d) :=
    fun k ↦ measurable_const.indicator
      (measurableSet_eq_fun (measurable_of_finite _) measurable_const)
  rw [hf, lintegral_finsetSum _ fun k _ ↦ (hind k).mul_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_mul_const _ (hind k),
    lintegral_indicator (measurableSet_eq_fun (measurable_of_finite _) measurable_const)]
  simp

/-- **Divergence decomposition across trust-aware bandit environments (`proof-minimax-lb.tex:27–29`,
Lattimore–Szepesvári Lemma 15.1)**: if `E₁` and `E₂` share `trustSet` and `ownPolicy`, then for any
admissible causal policy `pol` and horizon `H`,
$$\mathsf{KL}(\mathbb{P}^{(1)}_H \parallel \mathbb{P}^{(2)}_H) =
\sum_{k \in [K]} \mathrm{ENNReal.ofReal}\big(\mathbb{E}^{(1)}[N^{\mathsf{ac}}_{H+1}(k)]\big) \cdot
\mathsf{KL}(\nu^{(1)}_k \parallel \nu^{(2)}_k).$$ -/
theorem klDiv_banditTrajMeasure_eq (E₁ E₂ : TrustAwareBanditEnv K)
    (hT : E₁.trustSet = E₂.trustSet) (hown : E₁.ownPolicy = E₂.ownPolicy)
    (pol : AdmissiblePolicy K) (H : ℕ) :
    InformationTheory.klDiv (banditTrajMeasure E₁ pol H) (banditTrajMeasure E₂ pol H) =
      ∑ k : Fin K,
        ENNReal.ofReal
          (∫ ω, pullCount (fun h ↦ trajAc H h ω) H k ∂(banditTrajMeasure E₁ pol H)) *
          InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k) := by
  have hrec : ∀ s : ℕ,
      InformationTheory.klDiv (banditTrajMeasure E₁ pol s) (banditTrajMeasure E₂ pol s) =
        ∑ k : Fin K,
          ENNReal.ofReal
            (∫ ω, pullCount (fun h ↦ trajAc s h ω) s k ∂(banditTrajMeasure E₁ pol s)) *
            InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k) := by
    intro s
    induction s with
    | zero =>
      simp [banditTrajMeasure, pullCount_def]
    | succ s ih =>
      have hmap_kl :
          InformationTheory.klDiv (banditTrajMeasure E₁ pol (s + 1))
              (banditTrajMeasure E₂ pol (s + 1)) =
            InformationTheory.klDiv ((banditTrajMeasure E₁ pol s) ⊗ₘ (stepKernel E₁ pol s))
              ((banditTrajMeasure E₂ pol s) ⊗ₘ (stepKernel E₂ pol s)) :=
        klDiv_map_measurableEquiv _ _ (snocEquiv K s)
      have hchain :
          InformationTheory.klDiv (banditTrajMeasure E₁ pol (s + 1))
              (banditTrajMeasure E₂ pol (s + 1)) =
            InformationTheory.klDiv (banditTrajMeasure E₁ pol s) (banditTrajMeasure E₂ pol s) +
              ∫⁻ a, InformationTheory.klDiv (stepKernel E₁ pol s a) (stepKernel E₂ pol s a)
                ∂(banditTrajMeasure E₁ pol s) := by
        rw [hmap_kl]
        exact TauCeti.klDiv_compProd_eq_add_lintegral
      have hmeas_sum : ∀ k : Fin K,
          Measurable (fun a : BanditHist K s ↦
            (stepDiscPMF E₁ pol s a).toMeasure {d | discAc d = k} *
              InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k)) := fun k ↦ by
        refine Measurable.mul_const ?_ _
        have hstep_m :
            (fun a : BanditHist K s ↦
              (stepDiscPMF E₁ pol s a).toMeasure {d | discAc d = k}) =
              fun a ↦ (stepDiscKernel E₁ pol s a) {d | discAc d = k} := funext fun _ ↦ rfl
        rw [hstep_m]
        exact (stepDiscKernel E₁ pol s).measurable_coe
          (measurableSet_eq_fun (measurable_of_finite _) measurable_const)
      have hlint :
          (∫⁻ a, InformationTheory.klDiv (stepKernel E₁ pol s a) (stepKernel E₂ pol s a)
              ∂(banditTrajMeasure E₁ pol s)) =
            ∑ k : Fin K,
              (∫⁻ a, (stepDiscPMF E₁ pol s a).toMeasure {d | discAc d = k}
                ∂(banditTrajMeasure E₁ pol s)) *
                InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k) := by
        simp_rw [klDiv_stepKernel_eq E₁ E₂ hT hown pol s]
        rw [lintegral_finsetSum _ fun k _ ↦ hmeas_sum k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_mul_const _ ?_]
        exact (stepDiscKernel E₁ pol s).measurable_coe
          (measurableSet_eq_fun (measurable_of_finite _) measurable_const)
      have hstep_prob : ∀ k : Fin K,
          (∫⁻ a, (stepDiscPMF E₁ pol s a).toMeasure {d | discAc d = k}
            ∂(banditTrajMeasure E₁ pol s)) =
            ENNReal.ofReal
              (∫ ω, (if trajAc (s + 1) (s + 1) ω = k then (1 : ℝ) else 0)
                ∂(banditTrajMeasure E₁ pol (s + 1))) := by
        intro k
        have heq_set :
            (fun ω : BanditHist K (s + 1) ↦
                if trajAc (s + 1) (s + 1) ω = k then (1 : ℝ) else 0) =
              {ω | stepAc (ω (Fin.last s)) = k}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω
          simp [trajAc_eq_stepAc (H := s + 1) ⟨by omega, le_rfl⟩, Set.indicator]
          rfl
        have hmeas_set :
            MeasurableSet {ω : BanditHist K (s + 1) | stepAc (ω (Fin.last s)) = k} :=
          measurableSet_eq_fun (measurable_stepAc.comp (measurable_pi_apply _)) measurable_const
        rw [heq_set, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), banditTrajMeasure,
          Measure.map_apply (snocEquiv K s).measurable hmeas_set]
        have hpre_eq :
            snocEquiv K s ⁻¹' {ω : BanditHist K (s + 1) | stepAc (ω (Fin.last s)) = k} =
              {p : BanditHist K s × BanditStep K | stepAc p.2 = k} := by
          ext ⟨ω₀, x⟩
          simp
        have hpre_meas :
            MeasurableSet {p : BanditHist K s × BanditStep K | stepAc p.2 = k} :=
          measurableSet_eq_fun (measurable_stepAc.comp measurable_snd) measurable_const
        rw [hpre_eq, Measure.compProd_apply hpre_meas]
        refine lintegral_congr fun a ↦ ?_
        have hpre2_meas : MeasurableSet {x : BanditStep K | stepAc x = k} :=
          measurableSet_eq_fun measurable_stepAc measurable_const
        have hset_eq :
            Prod.mk a ⁻¹' {p : BanditHist K s × BanditStep K | stepAc p.2 = k} =
              {x : BanditStep K | stepAc x = k} := rfl
        rw [hset_eq, stepKernel_apply, Measure.compProd_apply hpre2_meas]
        have hdisc_pre :
            (fun d : BanditDisc K ↦
              stepRewKernel E₁ d (Prod.mk d ⁻¹' {x : BanditStep K | stepAc x = k})) =
              {d : BanditDisc K | discAc d = k}.indicator (fun _ ↦ 1) := by
          ext d
          by_cases hd : discAc d = k
          · have hsub : Prod.mk d ⁻¹' {x : BanditStep K | stepAc x = k} = Set.univ := by
              ext r; simp [hd, stepAc]
            simp [hd, hsub]
          · have hsub : Prod.mk d ⁻¹' {x : BanditStep K | stepAc x = k} = ∅ := by
              ext r; simp [hd, stepAc]
            simp [hd, hsub]
        change (stepDiscPMF E₁ pol s a).toMeasure {d | discAc d = k} =
          ∫⁻ d, stepRewKernel E₁ d (Prod.mk d ⁻¹' {x : BanditStep K | stepAc x = k})
            ∂(stepDiscPMF E₁ pol s a).toMeasure
        rw [hdisc_pre, lintegral_indicator
          (measurableSet_eq_fun (measurable_of_finite _) measurable_const)]
        simp
      have hpull_succ : ∀ k : Fin K,
          (∫ ω, pullCount (fun h ↦ trajAc s h ω) s k ∂(banditTrajMeasure E₁ pol s)) +
              (∫ ω, (if trajAc (s + 1) (s + 1) ω = k then (1 : ℝ) else 0)
                ∂(banditTrajMeasure E₁ pol (s + 1))) =
            ∫ ω, pullCount (fun h ↦ trajAc (s + 1) h ω) (s + 1) k
              ∂(banditTrajMeasure E₁ pol (s + 1)) := by
        intro k
        have hmap_pull :
            (∫ ω, pullCount (fun h ↦ trajAc s h ω) s k ∂(banditTrajMeasure E₁ pol s)) =
              ∫ ω, pullCount (fun h ↦ trajAc (s + 1) h ω) s k
                ∂(banditTrajMeasure E₁ pol (s + 1)) := by
          have hp :
              (fun ω : BanditHist K (s + 1) ↦ pullCount (fun h ↦ trajAc (s + 1) h ω) s k) =
                fun ω ↦
                  pullCount (fun h ↦ trajAc s h (prefixProj (s + 1) s (Nat.le_succ s) ω)) s k := by
            ext ω
            simp_rw [pullCount_def]
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            rw [trajAc_eq_prefixProj (Nat.le_succ s) (Finset.mem_Icc.mp hh).2 ω]
          rw [hp]
          have hf_meas : StronglyMeasurable
              (fun ω₀ : BanditHist K s ↦ pullCount (fun h ↦ trajAc s h ω₀) s k) :=
            (measurable_pullCount_trajAc s s k).stronglyMeasurable
          exact (integral_prefixProj_banditTrajMeasure E₁ pol (Nat.le_succ s) hf_meas).symm
        have hint1 : Integrable
            (fun ω ↦ pullCount (fun h ↦ trajAc (s + 1) h ω) s k)
            (banditTrajMeasure E₁ pol (s + 1)) := by
          refine Integrable.of_bound
            (measurable_pullCount_trajAc (s + 1) s k).aestronglyMeasurable s ?_
          filter_upwards with ω
          rw [Real.norm_of_nonneg (pullCount_nonneg _ s k)]
          exact pullCount_le_horizon _ s k
        have hint2 : Integrable
            (fun ω ↦ if trajAc (s + 1) (s + 1) ω = k then (1 : ℝ) else 0)
            (banditTrajMeasure E₁ pol (s + 1)) := by
          have hm2 : Measurable (fun ω : BanditHist K (s + 1) ↦
              if trajAc (s + 1) (s + 1) ω = k then (1 : ℝ) else 0) :=
            Measurable.ite (measurableSet_eq_fun (measurable_trajAc (s + 1) (s + 1))
              measurable_const) measurable_const measurable_const
          refine Integrable.of_bound hm2.aestronglyMeasurable 1 ?_
          filter_upwards with ω
          split_ifs <;> norm_num
        rw [hmap_pull, ← integral_add hint1 hint2]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp [pullCount_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 s)]
      rw [hchain, ih, hlint, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hstep_prob k, ← add_mul, ← ENNReal.ofReal_add, hpull_succ k]
      · exact integral_nonneg fun ω ↦ pullCount_nonneg _ s k
      · exact integral_nonneg fun ω ↦ by split_ifs <;> norm_num
  exact hrec H

end KLDivergenceDecomposition

end Papers.arxiv_2410_03651

end

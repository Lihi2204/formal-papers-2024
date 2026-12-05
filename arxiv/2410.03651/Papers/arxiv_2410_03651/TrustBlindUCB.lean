module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.ArgmaxPolicy

/-!
# Trust-Blind UCB (Algorithm 2), Hard Bandit Instance, and Single-Step Score Bounds

This module formalizes Algorithm 2 (trust-blind UCB, `proof-lb.tex:7–30`), the
hard $K = 260$ Bernoulli bandit instance (`analysis.tex:27–36`, `proof-lb.tex:43–50`), the
cumulative trust schedule $s_h$ (Eq. (13), `analysis.tex:54–58`,
`proof-lb.tex:61–65`) with its algebraic bounds Eqs. (29)–(31) (`proof-lb.tex:352–363`), and the
single-step score, pigeonhole, and tie-breaking bounds for Theorem 1
in Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed bandits"*
(`arXiv:2410.03651v1`). Both the literal unclipped UCB index (`proof-lb.tex:24`) and the
`1 ∧ (...)`-clipped UCB index (`proof-lb.tex:165, 412, 418`) are formalized as causal policies.

## Main declarations

* `Papers.arxiv_2410_03651.trustBlindPullCount`,
  `Papers.arxiv_2410_03651.trustBlindUCBRawScore`,
  `Papers.arxiv_2410_03651.trustBlindUCBScore`,
  `Papers.arxiv_2410_03651.trustBlindUCBClippedScore`,
  `Papers.arxiv_2410_03651.trustBlindUCBPolicy`,
  `Papers.arxiv_2410_03651.trustBlindUCBClippedPolicy`: Algorithm 2 indices and causal policies.
* `Papers.arxiv_2410_03651.ucbHardMAB`, `Papers.arxiv_2410_03651.ucbHardEnv`,
  `Papers.arxiv_2410_03651.ucbHardEnv_hasOptimalTrustArm`,
  `Papers.arxiv_2410_03651.ucbHardMAB_ownGap`: hard $K = 260$ Bernoulli bandit instance.
* `Papers.arxiv_2410_03651.stage1End`, `Papers.arxiv_2410_03651.stage2End`,
  `Papers.arxiv_2410_03651.trustSumBound`, `Papers.arxiv_2410_03651.trustSumBound_le_half`,
  `Papers.arxiv_2410_03651.trustSumBound_ge_511_mul_log`,
  `Papers.arxiv_2410_03651.trustSumBound_lt_512_mul_log_mul_one_add_log`: cumulative trust
  schedule $s_h$ and Eqs. (29)–(31).
* `Papers.arxiv_2410_03651.trajCondProbPm_trustBlindUCBClipped_le_quarter`,
  `Papers.arxiv_2410_03651.pullCountIco_optArm260_lt_of_argmax_stage2`,
  `Papers.arxiv_2410_03651.exists_nonSupportArm_strict_gt_optArm260_stage3`: single-step UCB
  score and tie-breaking bounds for Stages 2 and 3.

## Source correspondence

* Algorithm 2 (`\label{alg:UCB}`, `proof-lb.tex:7–30, 165, 412, 418`):
  `Papers.arxiv_2410_03651.trustBlindPullCount`, `Papers.arxiv_2410_03651.trustBlindUCBScore`,
  `Papers.arxiv_2410_03651.trustBlindUCBClippedScore`,
  `Papers.arxiv_2410_03651.trustBlindUCBPolicy`,
  `Papers.arxiv_2410_03651.trustBlindUCBClippedPolicy`.
* Section 4.1 hard instance & Eq. (13) (`\label{eq:s_h}`, `analysis.tex:27–59`,
  `proof-lb.tex:43–65`): `Papers.arxiv_2410_03651.ucbHardMAB`,
  `Papers.arxiv_2410_03651.ucbHardEnv`, `Papers.arxiv_2410_03651.trustSumBound`.
* Appendix A Eqs. (21), (29)–(31), and score bounds (`proof-lb.tex:153–175, 352–363, 391–430`):
  `Papers.arxiv_2410_03651.trustSumBound_le_half`,
  `Papers.arxiv_2410_03651.trustSumBound_ge_511_mul_log`,
  `Papers.arxiv_2410_03651.trustSumBound_lt_512_mul_log_mul_one_add_log`,
  `Papers.arxiv_2410_03651.trajCondProbPm_trustBlindUCBClipped_le_quarter`,
  `Papers.arxiv_2410_03651.exists_nonSupportArm_strict_gt_optArm260_stage3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Algorithm 2: Trust-blind UCB indices and policies (`\label{alg:UCB}`, `proof-lb.tex`) -/

section TrustBlindUCBAlgorithm

variable {K : ℕ}

/-- Regularized empirical pull count $N^{\mathsf{tb}}_{s+1}(a) \coloneqq 1 \vee \sum_{i=1}^s
\mathds{1}\{a^{\mathsf{ac}}_i = a\}$ of arm `a` after `s` observed rounds (`proof-lb.tex:12, 18`),
equal to `1` at `s = 0` ($h = 1$). -/
def trustBlindPullCount {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) : ℕ :=
  max 1 (obsPullCount 0 obs a)

/-- Definitional unfolding of `trustBlindPullCount`. -/
theorem trustBlindPullCount_def {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) :
    trustBlindPullCount obs a = max 1 (obsPullCount 0 obs a) := by rfl

/-- At round $h = 1$ (`s = 0`), $N^{\mathsf{tb}}_1(a) = 1$ (`proof-lb.tex:12`). -/
@[simp, grind =]
theorem trustBlindPullCount_zero (obs : Fin 0 → ObsStep K) (a : Fin K) :
    trustBlindPullCount obs a = 1 := by
  rw [trustBlindPullCount_def, obsPullCount_def]; simp

/-- `trustBlindPullCount` is always at least `1`. -/
theorem one_le_trustBlindPullCount {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) :
    1 ≤ trustBlindPullCount obs a := le_max_left 1 (obsPullCount 0 obs a)

/-- `trustBlindPullCount` is strictly positive as a real number. -/
theorem trustBlindPullCount_cast_pos {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) :
    (0 : ℝ) < (trustBlindPullCount obs a : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (one_le_trustBlindPullCount obs a))

/-- `obsPullCount 0 obs a` is bounded above by `trustBlindPullCount obs a`. -/
theorem obsPullCount_le_trustBlindPullCount {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) :
    obsPullCount 0 obs a ≤ trustBlindPullCount obs a := le_max_right 1 (obsPullCount 0 obs a)

/-- `trustBlindPullCount · a` is measurable on `Fin s → ObsStep K`. -/
theorem measurable_trustBlindPullCount (s : ℕ) (a : Fin K) :
    Measurable (fun obs : Fin s → ObsStep K ↦ trustBlindPullCount obs a) := by
  have heq : (fun obs : Fin s → ObsStep K ↦ trustBlindPullCount obs a) =
      (fun n : ℕ ↦ max 1 n) ∘ (fun obs ↦ obsPullCount 0 obs a) := rfl
  rw [heq]; exact (measurable_of_countable _).comp (measurable_obsPullCount s 0 a)

/-- Along `ω : BanditHist K H`, `trustBlindPullCount` on the length-`s` observable prefix equals
`max 1 (pullCountIco H 0 s a ω)`. -/
theorem trustBlindPullCount_obsPrefix_prefixProj [NeZero K] {H s : ℕ} (hs : s ≤ H) (a : Fin K)
    (ω : BanditHist K H) :
    trustBlindPullCount (obsPrefix (prefixProj H s hs ω)) a = max 1 (pullCountIco H 0 s a ω) := by
  rw [trustBlindPullCount_def, obsPullCount_obsPrefix_prefixProj hs 0 a ω]

/-- Unclipped empirical UCB formula $\frac{1}{N^{\mathsf{tb}}_{s+1}(a)} \sum_{i=1}^s R_i(a)
\mathds{1}\{a^{\mathsf{ac}}_i = a\} + 2\sqrt{\frac{\log H}{N^{\mathsf{tb}}_{s+1}(a)}}$ from Eq. (16)
(`proof-lb.tex:24`). -/
def trustBlindUCBRawScore (H : ℕ) {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) : ℝ :=
  obsRewardSum 0 obs a / (trustBlindPullCount obs a : ℝ) +
    2 * √(Real.log (H : ℝ) / (trustBlindPullCount obs a : ℝ))

/-- Definitional unfolding of `trustBlindUCBRawScore`. -/
theorem trustBlindUCBRawScore_def (H : ℕ) {s : ℕ} (obs : Fin s → ObsStep K) (a : Fin K) :
    trustBlindUCBRawScore H obs a = obsRewardSum 0 obs a / (trustBlindPullCount obs a : ℝ) +
      2 * √(Real.log (H : ℝ) / (trustBlindPullCount obs a : ℝ)) := by rfl

/-- `trustBlindUCBRawScore H · a` is measurable on `Fin s → ObsStep K`. -/
theorem measurable_trustBlindUCBRawScore (H s : ℕ) (a : Fin K) :
    Measurable (fun obs : Fin s → ObsStep K ↦ trustBlindUCBRawScore H obs a) := by
  have hmN : Measurable (fun obs : Fin s → ObsStep K ↦ (trustBlindPullCount obs a : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_trustBlindPullCount s a)
  simp_rw [trustBlindUCBRawScore_def]
  exact ((measurable_obsRewardSum s 0 a).div hmN).add
    (((measurable_const.div hmN).sqrt).const_mul 2)

/-- Literal unclipped trust-blind UCB score $\mathsf{UCB}^{\mathsf{tb}}_{s+1}(a)$ from Algorithm 2
(`proof-lb.tex:12, 24`): `1` at `s = 0` ($h = 1$) and `trustBlindUCBRawScore` for `s ≥ 1`. -/
def trustBlindUCBScore (H : ℕ) (s : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) : ℝ :=
  if s = 0 then 1 else trustBlindUCBRawScore H obs a

/-- Definitional unfolding of `trustBlindUCBScore`. -/
theorem trustBlindUCBScore_def (H : ℕ) (s : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) :
    trustBlindUCBScore H s obs a = if s = 0 then 1 else trustBlindUCBRawScore H obs a := by rfl

/-- At round $h = 1$ (`s = 0`), `trustBlindUCBScore` equals `1` (`proof-lb.tex:12`). -/
@[simp, grind =]
theorem trustBlindUCBScore_zero (H : ℕ) (obs : Fin 0 → ObsStep K) (a : Fin K) :
    trustBlindUCBScore H 0 obs a = 1 := by rfl

/-- For `s ≠ 0` ($h = s + 1 > 1$), `trustBlindUCBScore` equals `trustBlindUCBRawScore`. -/
theorem trustBlindUCBScore_of_ne_zero (H : ℕ) {s : ℕ} (hs : s ≠ 0) (obs : Fin s → ObsStep K)
    (a : Fin K) : trustBlindUCBScore H s obs a = trustBlindUCBRawScore H obs a := by
  simp [trustBlindUCBScore, hs]

/-- `trustBlindUCBScore H s · a` is measurable on `Fin s → ObsStep K`. -/
theorem measurable_trustBlindUCBScore (H s : ℕ) (a : Fin K) :
    Measurable (fun obs : Fin s → ObsStep K ↦ trustBlindUCBScore H s obs a) := by
  by_cases hs : s = 0
  · subst hs; exact measurable_const
  · simp_rw [trustBlindUCBScore_of_ne_zero H hs]; exact measurable_trustBlindUCBRawScore H s a

/-- Clipped (`1 ∧ ...`) trust-blind UCB score $\mathsf{UCB}^{\mathsf{tb}}_{s+1}(a)$ from
`proof-lb.tex:12, 165, 412, 418`: `1` at `s = 0` and `min 1 (trustBlindUCBRawScore H obs a)` for
`s ≥ 1`. -/
def trustBlindUCBClippedScore (H : ℕ) (s : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) : ℝ :=
  if s = 0 then 1 else min 1 (trustBlindUCBRawScore H obs a)

/-- Definitional unfolding of `trustBlindUCBClippedScore`. -/
theorem trustBlindUCBClippedScore_def (H : ℕ) (s : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) :
    trustBlindUCBClippedScore H s obs a =
      if s = 0 then 1 else min 1 (trustBlindUCBRawScore H obs a) := by rfl

/-- At round $h = 1$ (`s = 0`), `trustBlindUCBClippedScore` equals `1` (`proof-lb.tex:12`). -/
@[simp, grind =]
theorem trustBlindUCBClippedScore_zero (H : ℕ) (obs : Fin 0 → ObsStep K) (a : Fin K) :
    trustBlindUCBClippedScore H 0 obs a = 1 := by rfl

/-- For `s ≠ 0` ($h = s + 1 > 1$), `trustBlindUCBClippedScore` equals
`min 1 (trustBlindUCBRawScore H obs a)` (`proof-lb.tex:165, 412`). -/
theorem trustBlindUCBClippedScore_of_ne_zero (H : ℕ) {s : ℕ} (hs : s ≠ 0)
    (obs : Fin s → ObsStep K) (a : Fin K) :
    trustBlindUCBClippedScore H s obs a = min 1 (trustBlindUCBRawScore H obs a) := by
  simp [trustBlindUCBClippedScore, hs]

/-- `trustBlindUCBClippedScore` never exceeds `1`. -/
theorem trustBlindUCBClippedScore_le_one (H : ℕ) (s : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) :
    trustBlindUCBClippedScore H s obs a ≤ 1 := by
  rw [trustBlindUCBClippedScore_def]; split_ifs with h
  · exact le_rfl
  · exact min_le_left 1 _

/-- `trustBlindUCBClippedScore H s · a` is measurable on `Fin s → ObsStep K`. -/
theorem measurable_trustBlindUCBClippedScore (H s : ℕ) (a : Fin K) :
    Measurable (fun obs : Fin s → ObsStep K ↦ trustBlindUCBClippedScore H s obs a) := by
  by_cases hs : s = 0
  · subst hs; exact measurable_const
  · simp_rw [trustBlindUCBClippedScore_of_ne_zero H hs]
    exact measurable_const.min (measurable_trustBlindUCBRawScore H s a)

private lemma measurableSet_const_univ (K s : ℕ) (B : Finset (Fin K)) :
    MeasurableSet {_obs : Fin s → ObsStep K | (Finset.univ : Finset (Fin K)) = B} := by
  by_cases hB : (Finset.univ : Finset (Fin K)) = B <;> simp [hB]

/-- **Algorithm 2: Unclipped Trust-Blind UCB Policy** (`\label{alg:UCB}`, `proof-lb.tex:7–30`),
selecting $a^{\mathsf{pm}}_h \in \arg\max_{a \in [K]} \mathsf{UCB}^{\mathsf{tb}}_h(a)$ with ties
broken uniformly at random using the literal unclipped index of Eq. (16) (`proof-lb.tex:24`). -/
def trustBlindUCBPolicy (K : ℕ) [NeZero K] (H : ℕ) : AdmissiblePolicy K :=
  AdmissiblePolicy.ofArgmax (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty)
    (fun s B ↦ measurableSet_const_univ K s B) (trustBlindUCBScore H)
    (fun s b ↦ measurable_trustBlindUCBScore H s b)

/-- Selection distribution of `trustBlindUCBPolicy` at step `s`. -/
@[simp, grind =]
theorem trustBlindUCBPolicy_choose [NeZero K] (H s : ℕ) (obs : Fin s → ObsStep K) :
    (trustBlindUCBPolicy K H).choose s obs =
      uniformArgmaxPMF Finset.univ Finset.univ_nonempty (trustBlindUCBScore H s obs) := by
  rw [trustBlindUCBPolicy, AdmissiblePolicy.ofArgmax_choose]

/-- Almost surely under `banditTrajMeasure`, `trustBlindUCBPolicy K H` recommends an arm maximizing
`trustBlindUCBScore` at every step `s < H`. -/
theorem ae_forall_trajPm_mem_argmaxSet_trustBlindUCB [NeZero K] (E : TrustAwareBanditEnv K)
    (H : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure E (trustBlindUCBPolicy K H) H),
      ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
        argmaxSet Finset.univ Finset.univ_nonempty
          (trustBlindUCBScore H s (obsPrefix (prefixProj H s hs.le ω))) :=
  ae_forall_trajPm_mem_argmaxSet E _ _ _ _ _ H

/-- **Algorithm 2: Clipped Trust-Blind UCB Policy** (`\label{alg:UCB}`, `proof-lb.tex:7–30, 165,
412, 418`), selecting $a^{\mathsf{pm}}_h \in \arg\max_{a \in [K]} \mathsf{UCB}^{\mathsf{tb}}_h(a)$
with ties broken uniformly at random using the `1 ∧ (...)`-clipped UCB index. -/
def trustBlindUCBClippedPolicy (K : ℕ) [NeZero K] (H : ℕ) : AdmissiblePolicy K :=
  AdmissiblePolicy.ofArgmax (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty)
    (fun s B ↦ measurableSet_const_univ K s B) (trustBlindUCBClippedScore H)
    (fun s b ↦ measurable_trustBlindUCBClippedScore H s b)

/-- Selection distribution of `trustBlindUCBClippedPolicy` at step `s`. -/
@[simp, grind =]
theorem trustBlindUCBClippedPolicy_choose [NeZero K] (H s : ℕ) (obs : Fin s → ObsStep K) :
    (trustBlindUCBClippedPolicy K H).choose s obs =
      uniformArgmaxPMF Finset.univ Finset.univ_nonempty (trustBlindUCBClippedScore H s obs) := by
  rw [trustBlindUCBClippedPolicy, AdmissiblePolicy.ofArgmax_choose]

/-- Almost surely under `banditTrajMeasure`, `trustBlindUCBClippedPolicy K H` recommends an arm
maximizing `trustBlindUCBClippedScore` at every step `s < H`. -/
theorem ae_forall_trajPm_mem_argmaxSet_trustBlindUCBClipped [NeZero K] (E : TrustAwareBanditEnv K)
    (H : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure E (trustBlindUCBClippedPolicy K H) H),
      ∀ (s : ℕ) (hs : s < H), trajPm H (s + 1) ω ∈
        argmaxSet Finset.univ Finset.univ_nonempty
          (trustBlindUCBClippedScore H s (obsPrefix (prefixProj H s hs.le ω))) :=
  ae_forall_trajPm_mem_argmaxSet E _ _ _ _ _ H

/-- Uniform-tie-breaking upper bound on `trajCondProbPm` for `trustBlindUCBClippedPolicy`. -/
theorem trajCondProbPm_trustBlindUCBClippedPolicy_le_one_div_succ [NeZero K] {H s : ℕ}
    (hs : s ≤ H) {ω : BanditHist K H} {T : Finset (Fin K)} {k : Fin K}
    (hT : T ⊆ argmaxSet Finset.univ Finset.univ_nonempty
      (trustBlindUCBClippedScore H s (obsPrefix (prefixProj H s hs ω))))
    (hk : k ∉ T) :
    trajCondProbPm (trustBlindUCBClippedPolicy K H) H s k ω ≤ 1 / ((T.card : ℝ) + 1) := by
  rw [trustBlindUCBClippedPolicy]
  exact trajCondProbPm_ofArgmax_le_one_div_succ _ _ _ _ _ hs hT hk

end TrustBlindUCBAlgorithm

/-! ### Hard $K = 260$ Bernoulli bandit instance (`analysis.tex:27–36`, `proof-lb.tex:43–50`) -/

section HardInstance260

/-- Unique optimal arm $K = 260$ (`259` in `Fin 260`) of the Theorem 1 lower-bound instance
(`analysis.tex:27–36`, `proof-lb.tex:44–50`). -/
def optArm260 : Fin 260 := ⟨259, by omega⟩

/-- Second arm $K - 1 = 259$ (`258` in `Fin 260`) in the support of $\pi^{\mathsf{own}}$
(`analysis.tex:36`, `proof-lb.tex:50`). -/
def subArm260 : Fin 260 := ⟨258, by omega⟩

/-- The `258` suboptimal arms $\{1, \dots, K - 2\}$ (`k.1 < 258`) outside the support of
$\pi^{\mathsf{own}}$ (`proof-lb.tex:152`). -/
def nonSupportArms260 : Finset (Fin 260) :=
  Finset.univ.filter fun k : Fin 260 ↦ k.1 < 258

/-- `subArm260` and `optArm260` are distinct arms. -/
theorem subArm260_ne_optArm260 : subArm260 ≠ optArm260 := by
  intro h; have hv := congr_arg Fin.val h; simp [subArm260, optArm260] at hv

/-- Membership in `nonSupportArms260`: arm index `< 258`. -/
@[simp, grind =]
theorem mem_nonSupportArms260_iff (k : Fin 260) : k ∈ nonSupportArms260 ↔ k.1 < 258 := by
  simp [nonSupportArms260]

/-- Membership in `nonSupportArms260` iff distinct from both `subArm260` and `optArm260`. -/
theorem mem_nonSupportArms260_iff_ne (k : Fin 260) :
    k ∈ nonSupportArms260 ↔ k ≠ subArm260 ∧ k ≠ optArm260 := by
  rw [mem_nonSupportArms260_iff]; rcases k with ⟨v, hv⟩
  simp only [subArm260, optArm260, ne_eq, Fin.mk.injEq]; omega

/-- `optArm260` does not belong to `nonSupportArms260`. -/
theorem optArm260_notMem_nonSupportArms260 : optArm260 ∉ nonSupportArms260 := by
  simp [mem_nonSupportArms260_iff, optArm260]

/-- `subArm260` does not belong to `nonSupportArms260`. -/
theorem subArm260_notMem_nonSupportArms260 : subArm260 ∉ nonSupportArms260 := by
  simp [mem_nonSupportArms260_iff, subArm260]

/-- `nonSupportArms260` is nonempty. -/
theorem nonSupportArms260_nonempty : nonSupportArms260.Nonempty :=
  ⟨⟨0, by omega⟩, by simp [mem_nonSupportArms260_iff]⟩

/-- `nonSupportArms260` contains exactly `258` arms. -/
@[simp, grind =]
theorem card_nonSupportArms260 : nonSupportArms260.card = 258 := by
  have heq : nonSupportArms260 = (Finset.univ.erase optArm260).erase subArm260 := by
    ext k; simp only [mem_nonSupportArms260_iff_ne, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨subArm260_ne_optArm260,
    Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Implementer trust set $\mathcal{T} = \{K\}$ for the Theorem 1 hard instance
(`analysis.tex:36`). -/
def ucbHardTrustSet : Finset (Fin 260) := {optArm260}

/-- Definitional unfolding of `ucbHardTrustSet`. -/
theorem ucbHardTrustSet_def : ucbHardTrustSet = {optArm260} := by rfl

/-- Membership in `ucbHardTrustSet` is equality with `optArm260`. -/
@[simp, grind =]
theorem mem_ucbHardTrustSet_iff (k : Fin 260) : k ∈ ucbHardTrustSet ↔ k = optArm260 :=
  Finset.mem_singleton

/-- Time-homogeneous implementer own policy $\pi^{\mathsf{own}}_h = \mathsf{Unif}(\{K - 1, K\})$
for the Theorem 1 hard instance (`analysis.tex:36`, `proof-lb.tex:50`). -/
def ucbHardOwnPolicy : ℕ → PMF (Fin 260) :=
  fun _ ↦ PMF.uniformOfFinset {subArm260, optArm260} (Finset.insert_nonempty _ _)

private lemma card_pair_arms260 : ({subArm260, optArm260} : Finset (Fin 260)).card = 2 :=
  Finset.card_pair subArm260_ne_optArm260

/-- Under `ucbHardOwnPolicy`, arm `optArm260` ($K$) is chosen with probability `1 / 2`. -/
@[simp, grind =]
theorem toReal_ucbHardOwnPolicy_optArm260 (h : ℕ) :
    (ucbHardOwnPolicy h optArm260).toReal = 1 / 2 := by
  rw [ucbHardOwnPolicy, PMF.apply_uniformOfFinset]; simp [card_pair_arms260]

/-- Under `ucbHardOwnPolicy`, arm `subArm260` ($K - 1$) is chosen with probability `1 / 2`. -/
@[simp, grind =]
theorem toReal_ucbHardOwnPolicy_subArm260 (h : ℕ) :
    (ucbHardOwnPolicy h subArm260).toReal = 1 / 2 := by
  rw [ucbHardOwnPolicy, PMF.apply_uniformOfFinset]; simp [card_pair_arms260]

/-- Any arm in `nonSupportArms260` ($k < K - 1$) has zero probability under `ucbHardOwnPolicy`. -/
theorem ucbHardOwnPolicy_eq_zero_of_mem_nonSupport (h : ℕ) {k : Fin 260}
    (hk : k ∈ nonSupportArms260) : ucbHardOwnPolicy h k = 0 := by
  obtain ⟨hne1, hne2⟩ := (mem_nonSupportArms260_iff_ne k).mp hk
  rw [ucbHardOwnPolicy, PMF.apply_uniformOfFinset]; simp [hne1, hne2]

private lemma log_natCast_nonneg (H : ℕ) : 0 ≤ Real.log (H : ℝ) := by
  rcases H with _ | n
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

private lemma one_le_sqrt_log_add_one (H : ℕ) : 1 ≤ √(Real.log (H : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log (H : ℝ) + 1 := by linarith [log_natCast_nonneg H]
  simpa using Real.sqrt_le_sqrt h1

/-- Expected arm rewards $r(k)$ of the Theorem 1 hard instance (`analysis.tex:35`,
`proof-lb.tex:44–48`): $r(K) = \frac{1}{3\sqrt{\log H + 1}}$ and
$r(k) = \frac{1}{6\sqrt{\log H + 1}}$ for $k < K$. -/
def ucbHardRewardMean (H : ℕ) (k : Fin 260) : ℝ :=
  if k = optArm260 then 1 / (3 * √(Real.log (H : ℝ) + 1))
  else 1 / (6 * √(Real.log (H : ℝ) + 1))

/-- Definitional unfolding of `ucbHardRewardMean`. -/
theorem ucbHardRewardMean_def (H : ℕ) (k : Fin 260) :
    ucbHardRewardMean H k = if k = optArm260 then 1 / (3 * √(Real.log (H : ℝ) + 1))
      else 1 / (6 * √(Real.log (H : ℝ) + 1)) := by rfl

/-- Expected reward of `optArm260` in `ucbHardRewardMean H`. -/
@[simp, grind =]
theorem ucbHardRewardMean_optArm260 (H : ℕ) :
    ucbHardRewardMean H optArm260 = 1 / (3 * √(Real.log (H : ℝ) + 1)) := by
  simp [ucbHardRewardMean]

/-- Expected reward of any suboptimal arm `k ≠ optArm260` in `ucbHardRewardMean H`. -/
theorem ucbHardRewardMean_of_ne_optArm260 (H : ℕ) {k : Fin 260} (hk : k ≠ optArm260) :
    ucbHardRewardMean H k = 1 / (6 * √(Real.log (H : ℝ) + 1)) := by
  simp [ucbHardRewardMean, hk]

/-- Expected rewards in `ucbHardRewardMean H` are nonnegative. -/
theorem ucbHardRewardMean_nonneg (H : ℕ) (k : Fin 260) : 0 ≤ ucbHardRewardMean H k := by
  rw [ucbHardRewardMean_def]; split_ifs <;> positivity

/-- Expected rewards in `ucbHardRewardMean H` are at most `1`. -/
theorem ucbHardRewardMean_le_one (H : ℕ) (k : Fin 260) : ucbHardRewardMean H k ≤ 1 := by
  have hs := one_le_sqrt_log_add_one H
  rw [ucbHardRewardMean_def]; split_ifs <;> rw [div_le_one (by positivity)] <;> linarith

/-- The $K = 260$ `TrustAwareMAB` instance constructed in Section 4.1 (`analysis.tex:27–36`) and
Appendix A (`proof-lb.tex:43–50`). -/
def ucbHardMAB (H : ℕ) : TrustAwareMAB 260 where
  rewardMean := ucbHardRewardMean H
  rewardMean_nonneg := ucbHardRewardMean_nonneg H
  rewardMean_le_one := ucbHardRewardMean_le_one H
  trustSet := ucbHardTrustSet
  ownPolicy := ucbHardOwnPolicy

/-- The trust set of `ucbHardMAB H` is `ucbHardTrustSet`. -/
@[simp, grind =]
theorem ucbHardMAB_trustSet (H : ℕ) : (ucbHardMAB H).trustSet = ucbHardTrustSet := by rfl

/-- The own policy of `ucbHardMAB H` is `ucbHardOwnPolicy`. -/
@[simp, grind =]
theorem ucbHardMAB_ownPolicy (H : ℕ) : (ucbHardMAB H).ownPolicy = ucbHardOwnPolicy := by rfl

/-- Canonical Bernoulli stochastic bandit environment realizing `ucbHardMAB H`. -/
def ucbHardEnv (H : ℕ) : TrustAwareBanditEnv 260 :=
  (ucbHardMAB H).bernoulliEnv

/-- Underlying `TrustAwareMAB` of `ucbHardEnv H` is `ucbHardMAB H`. -/
@[simp, grind =]
theorem ucbHardEnv_toTrustAwareMAB (H : ℕ) :
    (ucbHardEnv H).toTrustAwareMAB = ucbHardMAB H := by
  rw [ucbHardEnv, TrustAwareMAB.bernoulliEnv_toTrustAwareMAB]

/-- The trust set of `ucbHardEnv H` is `ucbHardTrustSet`. -/
theorem ucbHardEnv_trustSet (H : ℕ) : (ucbHardEnv H).trustSet = ucbHardTrustSet := by
  rw [ucbHardEnv_toTrustAwareMAB, ucbHardMAB_trustSet]

/-- The own policy of `ucbHardEnv H` is `ucbHardOwnPolicy`. -/
theorem ucbHardEnv_ownPolicy (H : ℕ) : (ucbHardEnv H).ownPolicy = ucbHardOwnPolicy := by
  rw [ucbHardEnv_toTrustAwareMAB, ucbHardMAB_ownPolicy]

/-- The optimal expected reward of `ucbHardMAB H` is $r^\star = \frac{1}{3\sqrt{\log H + 1}}$. -/
@[simp, grind =]
theorem ucbHardMAB_optReward (H : ℕ) :
    (ucbHardMAB H).optReward = 1 / (3 * √(Real.log (H : ℝ) + 1)) := by
  have hs : 0 < √(Real.log (H : ℝ) + 1) := lt_of_lt_of_le zero_lt_one (one_le_sqrt_log_add_one H)
  refine le_antisymm ?_ ?_
  · rw [TrustAwareMAB.optReward_def]
    refine Finset.sup'_le Finset.univ_nonempty (ucbHardMAB H).rewardMean fun k _ ↦ ?_
    change ucbHardRewardMean H k ≤ _
    rw [ucbHardRewardMean_def]
    split_ifs
    · exact le_rfl
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · simpa [ucbHardMAB] using (ucbHardMAB H).rewardMean_le_optReward optArm260

/-- `ucbHardMAB H` satisfies Assumption 1 (`HasOptimalTrustArm`). -/
theorem ucbHardMAB_hasOptimalTrustArm (H : ℕ) : (ucbHardMAB H).HasOptimalTrustArm := by
  rw [TrustAwareMAB.hasOptimalTrustArm_iff]
  exact ⟨optArm260, Finset.mem_singleton_self _, by
    rw [ucbHardMAB_optReward]
    simp [ucbHardMAB]⟩

/-- `ucbHardEnv H` satisfies Assumption 1 (`HasOptimalTrustArm`). -/
theorem ucbHardEnv_hasOptimalTrustArm (H : ℕ) : (ucbHardEnv H).HasOptimalTrustArm := by
  rw [ucbHardEnv_toTrustAwareMAB]
  exact ucbHardMAB_hasOptimalTrustArm H

/-- `ucbHardMAB H` belongs to $\Pi(260, \{K\}, \mathsf{Unif}(\{K - 1, K\}))$. -/
theorem ucbHardMAB_inClass (H : ℕ) :
    (ucbHardMAB H).InClass ucbHardTrustSet ucbHardOwnPolicy := by
  rw [TrustAwareMAB.inClass_iff]
  exact ⟨rfl, rfl, ucbHardMAB_hasOptimalTrustArm H⟩

/-- The implementer's own-policy expected reward in `ucbHardMAB H` equals
$\frac{1}{4\sqrt{\log H + 1}}$. -/
@[simp, grind =]
theorem ucbHardMAB_ownExpectedReward (H h : ℕ) :
    (ucbHardMAB H).ownExpectedReward h = 1 / (4 * √(Real.log (H : ℝ) + 1)) := by
  rw [TrustAwareMAB.ownExpectedReward_def]
  have hsplit : (Finset.univ : Finset (Fin 260)) =
      nonSupportArms260 ∪ {subArm260, optArm260} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, mem_nonSupportArms260_iff_ne, Finset.mem_insert,
      Finset.mem_singleton, true_iff]
    tauto
  have hdisj : Disjoint nonSupportArms260 ({subArm260, optArm260} : Finset (Fin 260)) := by
    rw [Finset.disjoint_right]
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact subArm260_notMem_nonSupportArms260
    · rw [Finset.mem_singleton.mp hk']; exact optArm260_notMem_nonSupportArms260
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ a ∈ nonSupportArms260,
      ((ucbHardMAB H).ownPolicy h a).toReal * (ucbHardMAB H).rewardMean a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have h0 : ucbHardOwnPolicy h a = 0 := ucbHardOwnPolicy_eq_zero_of_mem_nonSupport h ha
      simp [h0]
  rw [hzero, zero_add, Finset.sum_pair subArm260_ne_optArm260]
  change (ucbHardOwnPolicy h subArm260).toReal * ucbHardRewardMean H subArm260 +
      (ucbHardOwnPolicy h optArm260).toReal * ucbHardRewardMean H optArm260 = _
  rw [toReal_ucbHardOwnPolicy_subArm260, toReal_ucbHardOwnPolicy_optArm260,
    ucbHardRewardMean_of_ne_optArm260 H subArm260_ne_optArm260, ucbHardRewardMean_optArm260]
  have hs : √(Real.log (H : ℝ) + 1) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_sqrt_log_add_one H)).ne'
  field_simp [hs]; ring

/-- **Constant own-policy gap (`analysis.tex:36`, `proof-lb.tex:50`)**:
$\Delta^{\mathsf{own}}_h = \frac{1}{12\sqrt{\log H + 1}}$ for every step `h`. -/
@[simp, grind =]
theorem ucbHardMAB_ownGap (H h : ℕ) :
    (ucbHardMAB H).ownGap h = 1 / (12 * √(Real.log (H : ℝ) + 1)) := by
  rw [TrustAwareMAB.ownGap_def, ucbHardMAB_optReward, ucbHardMAB_ownExpectedReward]
  have hs : √(Real.log (H : ℝ) + 1) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_sqrt_log_add_one H)).ne'
  field_simp [hs]; ring

end HardInstance260

/-! ### Three-stage cumulative trust bound $s_h$ (`\label{eq:s_h}`, Eqs. (29)–(31)) -/

section TrustSumBound

/-- End of Stage 1: $\lfloor 256 \log H \rfloor$ (`analysis.tex:46, 55`, `proof-lb.tex:62`). -/
def stage1End (H : ℕ) : ℕ :=
  ⌊256 * Real.log (H : ℝ)⌋₊

/-- Definitional unfolding of `stage1End`. -/
theorem stage1End_def (H : ℕ) : stage1End H = ⌊256 * Real.log (H : ℝ)⌋₊ := by rfl

/-- End of Stage 2: $\lfloor 1024 \log H \rfloor$ (`analysis.tex:47, 56`, `proof-lb.tex:63`). -/
def stage2End (H : ℕ) : ℕ :=
  ⌊1024 * Real.log (H : ℝ)⌋₊

/-- Definitional unfolding of `stage2End`. -/
theorem stage2End_def (H : ℕ) : stage2End H = ⌊1024 * Real.log (H : ℝ)⌋₊ := by rfl

/-- Floor superadditivity `4 * ⌊256 log H⌋₊ ≤ ⌊1024 log H⌋₊` (`proof-lb.tex:318`). -/
theorem four_mul_stage1End_le_stage2End (H : ℕ) : 4 * stage1End H ≤ stage2End H := by
  rw [stage2End]
  refine Nat.le_floor ?_
  have hle : (stage1End H : ℝ) ≤ 256 * Real.log (H : ℝ) :=
    Nat.floor_le (mul_nonneg (by norm_num) (log_natCast_nonneg H))
  push_cast; linarith

/-- Cumulative trust upper-bound schedule $s_h$ (Eq. (13), `analysis.tex:54–58`,
`proof-lb.tex:61–65`). -/
def trustSumBound (H h : ℕ) : ℝ :=
  if h ≤ stage1End H then (h : ℝ)
  else if h ≤ stage2End H then (1 / 3 : ℝ) * (h : ℝ) + (2 / 3 : ℝ) * (stage1End H : ℝ)
  else (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log ((h : ℝ) / (stage2End H : ℝ)))

/-- Definitional unfolding of `trustSumBound`. -/
theorem trustSumBound_def (H h : ℕ) :
    trustSumBound H h =
      if h ≤ stage1End H then (h : ℝ)
      else if h ≤ stage2End H then (1 / 3 : ℝ) * (h : ℝ) + (2 / 3 : ℝ) * (stage1End H : ℝ)
      else
        (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log ((h : ℝ) / (stage2End H : ℝ))) := by rfl

/-- Stage 1 formula (`h ≤ ⌊256 log H⌋`): `s_h = h`. -/
theorem trustSumBound_of_le_stage1End {H h : ℕ} (hh : h ≤ stage1End H) :
    trustSumBound H h = (h : ℝ) := by
  simp [trustSumBound, hh]

/-- Stage 2 formula (`⌊256 log H⌋ < h ≤ ⌊1024 log H⌋`):
`s_h = (1 / 3) * h + (2 / 3) * ⌊256 log H⌋`. -/
theorem trustSumBound_of_stage2 {H h : ℕ} (hh1 : stage1End H < h) (hh2 : h ≤ stage2End H) :
    trustSumBound H h = (1 / 3 : ℝ) * (h : ℝ) + (2 / 3 : ℝ) * (stage1End H : ℝ) := by
  simp [trustSumBound, not_le.mpr hh1, hh2]

/-- Stage 3 formula (`⌊1024 log H⌋ < h`):
`s_h = (1 / 2) * ⌊1024 log H⌋ * (1 + log (h / ⌊1024 log H⌋))`. -/
theorem trustSumBound_of_gt_stage2End {H h : ℕ} (hh2 : stage2End H < h) :
    trustSumBound H h =
      (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log ((h : ℝ) / (stage2End H : ℝ))) := by
  have h12 : stage1End H ≤ stage2End H := by have := four_mul_stage1End_le_stage2End H; omega
  simp [trustSumBound, not_le.mpr (lt_of_le_of_lt h12 hh2), not_le.mpr hh2]

private lemma half_le_log_of_two_le {H : ℕ} (hH : 2 ≤ H) : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := div_two_le_log_one_add (x := 1) ⟨zero_le_one, le_rfl⟩
    norm_num at h
    exact h
  exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hH))

private lemma one_lt_log_of_three_le {H : ℕ} (hH : 3 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have h98 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have h109 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  have h65 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
  have h43 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hprod : ((9 / 8 : ℝ) ^ 2) * ((10 / 9 : ℝ) ^ 2) * ((6 / 5 : ℝ) ^ 2) * (4 / 3 : ℝ) = 3 := by
    norm_num
  have hlog3 : Real.log 3 =
      2 * Real.log (9 / 8) + 2 * Real.log (10 / 9) + 2 * Real.log (6 / 5) +
        Real.log (4 / 3) := by
    rw [← hprod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring_nf
  have h1 : (1 : ℝ) < Real.log 3 := by linarith
  exact h1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hH))

/-- For `2 ≤ H`, `stage1End H < stage2End H`. -/
theorem stage1End_lt_stage2End {H : ℕ} (hH : 2 ≤ H) : stage1End H < stage2End H := by
  have hlog := half_le_log_of_two_le hH
  have h1 : (stage1End H : ℝ) ≤ 256 * Real.log (H : ℝ) := Nat.floor_le (by positivity)
  have h2 := Nat.sub_one_lt_floor (1024 * Real.log (H : ℝ))
  have hlt : (stage1End H : ℝ) < (stage2End H : ℝ) := by dsimp [stage2End]; linarith
  exact_mod_cast hlt

/-- At `h = stage2End H`, `s_{stage2End H} ≤ stage2End H / 2` (`proof-lb.tex:314, 355`). -/
theorem trustSumBound_stage2End_le_half (H : ℕ) :
    trustSumBound H (stage2End H) ≤ (stage2End H : ℝ) / 2 := by
  have h4 : 4 * (stage1End H : ℝ) ≤ (stage2End H : ℝ) := by
    exact_mod_cast four_mul_stage1End_le_stage2End H
  by_cases hle : stage2End H ≤ stage1End H
  · have h4' := four_mul_stage1End_le_stage2End H
    have h0 : stage2End H = 0 := by omega
    simp [trustSumBound, h0]
  · rw [trustSumBound_of_stage2 (not_le.mp hle) le_rfl]; linarith

/-- **Bound Eq. (29) (`\label{sh<h/2}`, `proof-lb.tex:353–355`)**: for `2 ≤ H` and
`i ≥ ⌊1024 log H⌋`, `s_i ≤ i / 2`. -/
theorem trustSumBound_le_half {H i : ℕ} (hH : 2 ≤ H) (hi : stage2End H ≤ i) :
    trustSumBound H i ≤ (i : ℝ) / 2 := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact trustSumBound_stage2End_le_half H
  · rw [trustSumBound_of_gt_stage2End hlt]
    have hlog := half_le_log_of_two_le hH
    have hh2_ge : 1024 * Real.log (H : ℝ) - 1 < (stage2End H : ℝ) :=
      Nat.sub_one_lt_floor (1024 * Real.log (H : ℝ))
    have hh2_pos : (0 : ℝ) < (stage2End H : ℝ) := by linarith
    have hi_pos : (0 : ℝ) < (i : ℝ) := hh2_pos.trans (by exact_mod_cast hlt)
    have hlog_le : 1 + Real.log ((i : ℝ) / (stage2End H : ℝ)) ≤
        (i : ℝ) / (stage2End H : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hi_pos hh2_pos)]
    calc (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log ((i : ℝ) / (stage2End H : ℝ)))
        ≤ (1 / 2 : ℝ) * (stage2End H : ℝ) * ((i : ℝ) / (stage2End H : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (i : ℝ) / 2 := by field_simp [hh2_pos.ne']

/-- **Bound Eq. (30) (`\label{s_h>511logh}`, `proof-lb.tex:358`)**: for `3 ≤ H` and
`i ≥ ⌊1024 log H⌋`, `511 * log H ≤ s_i`. -/
theorem trustSumBound_ge_511_mul_log {H i : ℕ} (hH : 3 ≤ H) (hi : stage2End H ≤ i) :
    511 * Real.log (H : ℝ) ≤ trustSumBound H i := by
  have hlog1 := one_lt_log_of_three_le hH
  have hh1_gt : 256 * Real.log (H : ℝ) - 1 < (stage1End H : ℝ) :=
    Nat.sub_one_lt_floor (256 * Real.log (H : ℝ))
  have hh2_gt : 1024 * Real.log (H : ℝ) - 1 < (stage2End H : ℝ) :=
    Nat.sub_one_lt_floor (1024 * Real.log (H : ℝ))
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [trustSumBound_of_stage2 (stage1End_lt_stage2End (by omega)) le_rfl]; linarith
  · rw [trustSumBound_of_gt_stage2End hlt]
    have hh2_pos : (0 : ℝ) < (stage2End H : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log ((i : ℝ) / (stage2End H : ℝ)) :=
      Real.log_nonneg ((one_le_div hh2_pos).mpr (by exact_mod_cast hlt.le))
    have hge : (1 / 2 : ℝ) * (stage2End H : ℝ) ≤
        (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log ((i : ℝ) / (stage2End H : ℝ))) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith

/-- **Bound Eq. (31) (`\label{s_h<511logh(1+logh)}`, `proof-lb.tex:362`)**: for `3 ≤ H` and
`⌊1024 log H⌋ ≤ i ≤ H`, `s_i < 512 * log H * (1 + log H)`. -/
theorem trustSumBound_lt_512_mul_log_mul_one_add_log {H i : ℕ} (hH : 3 ≤ H)
    (hi : stage2End H ≤ i) (hiH : i ≤ H) :
    trustSumBound H i < 512 * Real.log (H : ℝ) * (1 + Real.log (H : ℝ)) := by
  have hlog1 := one_lt_log_of_three_le hH
  have hh2_le : (stage2End H : ℝ) ≤ 1024 * Real.log (H : ℝ) := Nat.floor_le (by positivity)
  have hh2_gt : 1024 * Real.log (H : ℝ) - 1 < (stage2End H : ℝ) :=
    Nat.sub_one_lt_floor (1024 * Real.log (H : ℝ))
  rcases eq_or_lt_of_le hi with rfl | hlt
  · have hle := trustSumBound_stage2End_le_half H
    have h512 : (stage2End H : ℝ) / 2 ≤ 512 * Real.log (H : ℝ) := by linarith
    exact (hle.trans h512).trans_lt (lt_mul_of_one_lt_right (by positivity) (by linarith))
  · rw [trustSumBound_of_gt_stage2End hlt]
    have hh2_pos : (0 : ℝ) < (stage2End H : ℝ) := by linarith
    have hi_pos : (0 : ℝ) < (i : ℝ) := hh2_pos.trans (by exact_mod_cast hlt)
    have hdiv_lt : (i : ℝ) / (stage2End H : ℝ) < (H : ℝ) := by
      rw [div_lt_iff₀ hh2_pos]
      have hiH' : (i : ℝ) ≤ (H : ℝ) := by exact_mod_cast hiH
      nlinarith
    have hlog_lt := Real.log_lt_log (div_pos hi_pos hh2_pos) hdiv_lt
    calc (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log ((i : ℝ) / (stage2End H : ℝ)))
        < (1 / 2 : ℝ) * (stage2End H : ℝ) * (1 + Real.log (H : ℝ)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ ≤ 512 * Real.log (H : ℝ) * (1 + Real.log (H : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TrustSumBound

/-! ### Single-step score comparison, pigeonhole, and tie-breaking bounds -/

section SingleStepScoreBounds

/-- Total raw pulls of arms in `nonSupportArms260` over steps `0 .. s - 1` never exceed `s`. -/
theorem sum_nonSupportArms260_pullCountIco_le {H s : ℕ} (ω : BanditHist 260 H) :
    ∑ k ∈ nonSupportArms260, pullCountIco H 0 s k ω ≤ s := by
  simp_rw [pullCountIco_def]
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.Ico 0 s, ∑ k ∈ nonSupportArms260,
          (if trajAc H (j + 1) ω = k then 1 else 0)
      ≤ ∑ j ∈ Finset.Ico 0 s, ∑ k : Fin 260,
          (if trajAc H (j + 1) ω = k then 1 else 0) :=
        Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> omega
    _ = ∑ _j ∈ Finset.Ico 0 s, 1 := Finset.sum_congr rfl fun j _ ↦ by simp
    _ = s := by simp

/-- When `trajOwn` stays in `{subArm260, optArm260}`, arms in `nonSupportArms260` are pulled only
on compliant steps (`χ_j = true`, `proof-lb.tex:152–155, 391–392`). -/
theorem sum_nonSupportArms260_pullCountIco_le_sum_complianceBit {H i : ℕ}
    (ω : BanditHist 260 H)
    (hown : ∀ j ∈ Finset.Icc 1 (i - 1),
      trajOwn H j ω = subArm260 ∨ trajOwn H j ω = optArm260) :
    ∑ k ∈ nonSupportArms260, (pullCountIco H 0 (i - 1) k ω : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 i, complianceBit (trajChi H j ω) := by
  simp_rw [pullCountIco_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  have hstep : ∀ s ∈ Finset.Ico 0 (i - 1),
      (∑ k ∈ nonSupportArms260, if trajAc H (s + 1) ω = k then (1 : ℝ) else 0) ≤
        complianceBit (trajChi H (s + 1) ω) := fun s hs ↦ by
    have hs_lt : s < i - 1 := (Finset.mem_Ico.mp hs).2
    have hj_mem : s + 1 ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    cases hchi : trajChi H (s + 1) ω
    · have hac : trajAc H (s + 1) ω = trajOwn H (s + 1) ω := by simp [trajAc_def, hchi]
      have hnot : trajAc H (s + 1) ω ∉ nonSupportArms260 := by
        rw [hac]
        rcases hown (s + 1) hj_mem with h1 | h2
        · rw [h1]; exact subArm260_notMem_nonSupportArms260
        · rw [h2]; exact optArm260_notMem_nonSupportArms260
      have hzero : (∑ k ∈ nonSupportArms260,
          if trajAc H (s + 1) ω = k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hne : trajAc H (s + 1) ω ≠ k := fun heq ↦ hnot (heq ▸ hk)
          simp [hne]
      rw [hzero]; simp
    · simp only [complianceBit_true]
      calc (∑ k ∈ nonSupportArms260, if trajAc H (s + 1) ω = k then (1 : ℝ) else 0)
          ≤ ∑ k : Fin 260, if trajAc H (s + 1) ω = k then (1 : ℝ) else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num
        _ = 1 := by simp
  calc ∑ s ∈ Finset.Ico 0 (i - 1), ∑ k ∈ nonSupportArms260,
          (if trajAc H (s + 1) ω = k then (1 : ℝ) else 0)
      ≤ ∑ s ∈ Finset.Ico 0 (i - 1), complianceBit (trajChi H (s + 1) ω) :=
        Finset.sum_le_sum hstep
    _ = ∑ j ∈ Finset.Icc 1 (i - 1), complianceBit (trajChi H j ω) := by
        have hshift := Finset.sum_Ico_add' (fun j ↦ complianceBit (trajChi H j ω)) 0 (i - 1) 1
        rw [zero_add] at hshift
        have hset : Finset.Ico 1 (i - 1 + 1) = Finset.Icc 1 (i - 1) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rwa [hset] at hshift
    _ ≤ ∑ j ∈ Finset.Icc 1 i, complianceBit (trajChi H j ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans (Nat.sub_le i 1)⟩)
          fun _ _ _ ↦ (complianceBit_mem_Icc _).1

/-- Executed pulls of `optArm260` before step `i` (`1 ≤ i`) are at least
$\sum_{j=1}^i \gamma_j (1 - \chi_j) - 1$ (`proof-lb.tex:404`). -/
theorem pullCountIco_optArm260_ge_sum_noncompliance_sub_one {H i : ℕ} (hi1 : 1 ≤ i)
    (ω : BanditHist 260 H) :
    (∑ j ∈ Finset.Icc 1 i,
        (if trajOwn H j ω = optArm260 then (1 : ℝ) else 0) *
          (1 - complianceBit (trajChi H j ω))) - 1 ≤
      (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) := by
  let g : ℕ → ℝ := fun j ↦
    (if trajOwn H j ω = optArm260 then (1 : ℝ) else 0) * (1 - complianceBit (trajChi H j ω))
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
  simp only [Nat.add_sub_cancel]
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hgm1 : g (m + 1) ≤ 1 := by
    dsimp only [g]
    have hc := complianceBit_mem_Icc (trajChi H (m + 1) ω)
    split_ifs <;> linarith [hc.1, hc.2]
  have hsub1 : (∑ j ∈ Finset.Icc 1 (m + 1), g j) - 1 ≤ ∑ j ∈ Finset.Icc 1 m, g j := by
    rw [hins, Finset.sum_insert (by simp)]
    linarith
  refine hsub1.trans ?_
  have hshift : ∑ j ∈ Finset.Icc 1 m, g j = ∑ s ∈ Finset.Ico 0 m, g (s + 1) := by
    have hs := (Finset.sum_Ico_add' g 0 m 1).symm
    rw [zero_add] at hs
    have hset : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rwa [hset] at hs
  rw [hshift]
  simp_rw [pullCountIco_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  dsimp only [g]
  cases hchi : trajChi H (s + 1) ω
  · simp [trajAc_def, hchi]
  · simp [trajAc_def, hchi]; split_ifs <;> norm_num

/-- Nonnegativity of `obsRewardSum` along a trajectory when all step rewards up to `s` are
nonnegative. -/
theorem obsRewardSum_obsPrefix_nonneg {K H s : ℕ} [NeZero K] (hs : s ≤ H) {ω : BanditHist K H}
    (hrew : ∀ j ∈ Finset.Icc 1 s, 0 ≤ trajReward H j ω) (a : Fin K) :
    0 ≤ obsRewardSum 0 (obsPrefix (prefixProj H s hs ω)) a := by
  rw [obsRewardSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [obsPrefix_prefixProj_apply hs ω i]
  split_ifs
  · exact hrew (i.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
  · exact le_rfl

/-- Lower bound on `trustBlindUCBRawScore` when cumulative arm rewards are nonnegative and
`trustBlindPullCount ≤ B`. -/
theorem trustBlindUCBRawScore_lower_of_nonneg (H : ℕ) {K s : ℕ} {obs : Fin s → ObsStep K}
    {a : Fin K} {B : ℝ} (hrew : 0 ≤ obsRewardSum 0 obs a)
    (hN_le : (trustBlindPullCount obs a : ℝ) ≤ B) :
    2 * √(Real.log (H : ℝ) / B) ≤ trustBlindUCBRawScore H obs a := by
  have hN_pos := trustBlindPullCount_cast_pos obs a
  have hlog_nn := log_natCast_nonneg H
  rw [trustBlindUCBRawScore_def]
  have h1 : 0 ≤ obsRewardSum 0 obs a / (trustBlindPullCount obs a : ℝ) :=
    div_nonneg hrew hN_pos.le
  have h2 : √(Real.log (H : ℝ) / B) ≤
      √(Real.log (H : ℝ) / (trustBlindPullCount obs a : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog_nn hN_pos hN_le)
  linarith

/-- Upper bound on `trustBlindUCBRawScore` along a trajectory when the empirical reward deviation
of arm `a` is bounded by $\sqrt{2 N^{\mathsf{ac}}_s(a) \log H}$ (`proof-lb.tex:410–412`). -/
theorem trustBlindUCBRawScore_upper_of_rewardDevSum_le {K : ℕ} [NeZero K]
    (E : TrustAwareBanditEnv K) {H s : ℕ} (hs : s ≤ H) (a : Fin K) (ω : BanditHist K H)
    (hdev : rewardDevSum E H 0 s a ω ≤
      √(2 * (pullCountIco H 0 s a ω : ℝ) * Real.log (H : ℝ))) :
    trustBlindUCBRawScore H (obsPrefix (prefixProj H s hs ω)) a ≤
      E.rewardMean a +
        4 * √(Real.log (H : ℝ) /
          (trustBlindPullCount (obsPrefix (prefixProj H s hs ω)) a : ℝ)) := by
  set obs := obsPrefix (prefixProj H s hs ω)
  set N : ℝ := (trustBlindPullCount obs a : ℝ)
  set n : ℝ := (pullCountIco H 0 s a ω : ℝ)
  have hN_pos : 0 < N := trustBlindPullCount_cast_pos obs a
  have hn_le_N : n ≤ N := by
    dsimp only [n, N, obs]
    rw [trustBlindPullCount_obsPrefix_prefixProj hs a ω]
    exact_mod_cast le_max_right 1 (pullCountIco H 0 s a ω)
  have hlog_nn := log_natCast_nonneg H
  rw [trustBlindUCBRawScore_def, obsRewardSum_obsPrefix_prefixProj E hs 0 a ω, add_div]
  have hmean_le : n * E.rewardMean a / N ≤ E.rewardMean a := by
    rw [div_le_iff₀ hN_pos]
    linarith [mul_le_mul_of_nonneg_right hn_le_N (E.rewardMean_nonneg a)]
  have hdev_le : rewardDevSum E H 0 s a ω / N ≤ 2 * √(Real.log (H : ℝ) / N) := by
    rw [div_le_iff₀ hN_pos]
    calc rewardDevSum E H 0 s a ω
        ≤ √(2 * n * Real.log (H : ℝ)) := hdev
      _ ≤ √(4 * N * Real.log (H : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * √(Real.log (H : ℝ) / N) * N := by
          have hsq : 4 * N * Real.log (H : ℝ) =
              (2 * √(Real.log (H : ℝ) / N) * N) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hN_pos.ne']; ring
          rw [hsq, Real.sqrt_sq (by positivity)]
  linarith

/-- **Pigeonhole existence of three under-explored arms in Stage 2 (`proof-lb.tex:157–160`)**:
for `2 ≤ H` and `s < ⌊1024 log H⌋`, at least `3` arms in `nonSupportArms260` satisfy
`trustBlindPullCount ≤ 4 log H`. -/
theorem exists_card_three_subset_nonSupportArms260_pullCount_le {H s : ℕ} (hH : 2 ≤ H)
    (hs_lt : s < stage2End H) (hsH : s ≤ H) (ω : BanditHist 260 H) :
    ∃ T ⊆ nonSupportArms260, T.card = 3 ∧
      ∀ k ∈ T,
        (trustBlindPullCount (obsPrefix (prefixProj H s hsH ω)) k : ℝ) ≤
          4 * Real.log (H : ℝ) := by
  let T₀ := nonSupportArms260.filter fun k ↦
    (pullCountIco H 0 s k ω : ℝ) ≤ 4 * Real.log (H : ℝ)
  have hcard3 : 3 ≤ T₀.card := by
    by_contra hlt3
    let B := nonSupportArms260.filter fun k ↦
      ¬ (pullCountIco H 0 s k ω : ℝ) ≤ 4 * Real.log (H : ℝ)
    have hunion : T₀ ∪ B = nonSupportArms260 := by
      ext k; simp only [T₀, B, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint T₀ B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hpart : T₀.card + B.card = 258 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_nonSupportArms260]
    have hB_card : 256 ≤ B.card := by omega
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_gt : (B.card : ℝ) * (4 * Real.log (H : ℝ)) <
        ∑ k ∈ B, (pullCountIco H 0 s k ω : ℝ) := by
      calc (B.card : ℝ) * (4 * Real.log (H : ℝ))
          = ∑ _k ∈ B, (4 * Real.log (H : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ k ∈ B, (pullCountIco H 0 s k ω : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hB_ne fun k hk ↦ not_le.mp (Finset.mem_filter.mp hk).2
    have hsum_le : ∑ k ∈ B, (pullCountIco H 0 s k ω : ℝ) ≤ (s : ℝ) := by
      calc ∑ k ∈ B, (pullCountIco H 0 s k ω : ℝ)
          ≤ ∑ k ∈ nonSupportArms260, (pullCountIco H 0 s k ω : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Nat.cast_nonneg _
        _ ≤ (s : ℝ) := by exact_mod_cast sum_nonSupportArms260_pullCountIco_le ω
    have hlog_nn := log_natCast_nonneg H
    have h1024 : 1024 * Real.log (H : ℝ) ≤ (B.card : ℝ) * (4 * Real.log (H : ℝ)) := by
      have hB' : (256 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_card
      nlinarith
    have hs_ub : (s : ℝ) < 1024 * Real.log (H : ℝ) := by
      have hfl : (stage2End H : ℝ) ≤ 1024 * Real.log (H : ℝ) := Nat.floor_le (by positivity)
      have hs_st : (s : ℝ) < (stage2End H : ℝ) := by exact_mod_cast hs_lt
      linarith
    linarith
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard3
  refine ⟨T, hT_sub.trans (Finset.filter_subset _ _), hT_card, fun k hk ↦ ?_⟩
  rw [trustBlindPullCount_obsPrefix_prefixProj hsH k ω, Nat.cast_max, Nat.cast_one]
  have hlog := half_le_log_of_two_le hH
  exact max_le (by linarith) (Finset.mem_filter.mp (hT_sub hk)).2

/-- **Stage 2 Clipped UCB tie-breaking bound (Eq. (21),
`proof-lb.tex:172–175`)**: for `2 ≤ H`, `s < ⌊1024 log H⌋` (`h = s + 1 ≤ ⌊1024 log H⌋`), and
nonnegative realized rewards, `trustBlindUCBClippedPolicy 260 H` recommends `optArm260` with
conditional probability at most `1 / 4`. -/
theorem trajCondProbPm_trustBlindUCBClipped_le_quarter {H s : ℕ} (hH : 2 ≤ H)
    (hs_lt : s < stage2End H) (hsH : s ≤ H) {ω : BanditHist 260 H}
    (hrew : ∀ j ∈ Finset.Icc 1 s, 0 ≤ trajReward H j ω) :
    trajCondProbPm (trustBlindUCBClippedPolicy 260 H) H s optArm260 ω ≤ 1 / 4 := by
  obtain ⟨T, hT_nonSupp, hT_card, hT_N⟩ :=
    exists_card_three_subset_nonSupportArms260_pullCount_le hH hs_lt hsH ω
  have hopt_notMem : optArm260 ∉ T := fun hmem ↦
    optArm260_notMem_nonSupportArms260 (hT_nonSupp hmem)
  set obs := obsPrefix (prefixProj H s hsH ω)
  have hT_argmax :
      T ⊆ argmaxSet Finset.univ Finset.univ_nonempty (trustBlindUCBClippedScore H s obs) := by
    intro k hk
    rw [mem_argmaxSet_iff Finset.univ_nonempty]
    refine ⟨Finset.mem_univ k, fun b _ ↦ ?_⟩
    have hb_le := trustBlindUCBClippedScore_le_one H s obs b
    suffices hk_eq : trustBlindUCBClippedScore H s obs k = 1 by linarith
    by_cases hs0 : s = 0
    · subst hs0; rfl
    · rw [trustBlindUCBClippedScore_of_ne_zero H hs0, min_eq_left_iff]
      have hlog_pos : 0 < Real.log (H : ℝ) :=
        lt_of_lt_of_le (by norm_num) (half_le_log_of_two_le hH)
      have hlow := trustBlindUCBRawScore_lower_of_nonneg H
        (obsRewardSum_obsPrefix_nonneg hsH hrew k) (hT_N k hk)
      have hquarter : Real.log (H : ℝ) / (4 * Real.log (H : ℝ)) = (1 / 2 : ℝ) ^ 2 := by
        field_simp [hlog_pos.ne']; norm_num
      rw [hquarter, Real.sqrt_sq (by norm_num)] at hlow
      linarith
  have hbound := trajCondProbPm_trustBlindUCBClippedPolicy_le_one_div_succ hsH hT_argmax hopt_notMem
  rw [hT_card] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- **Stage 2 Unclipped UCB maximizer pull-count bound**: if `optArm260` maximizes the unclipped
`trustBlindUCBScore` at step `s` (`1 ≤ s < i ≤ ⌊1024 log H⌋`, `258 ≤ i`), then under nonnegative
rewards and bounded reward deviation of `optArm260`, `pullCountIco H 0 s optArm260 ω < (3 / 86) i`.
-/
theorem pullCountIco_optArm260_lt_of_argmax_stage2 {H s i : ℕ} (hH : 2 ≤ H) (hs1 : 1 ≤ s)
    (hsi : s < i) (hi258 : 258 ≤ i) (hi_le : i ≤ stage2End H) (hsH : s ≤ H)
    {ω : BanditHist 260 H} (hrew : ∀ j ∈ Finset.Icc 1 s, 0 ≤ trajReward H j ω)
    (hdev : rewardDevSum (ucbHardEnv H) H 0 s optArm260 ω ≤
      √(2 * (pullCountIco H 0 s optArm260 ω : ℝ) * Real.log (H : ℝ)))
    (hmax : optArm260 ∈ argmaxSet Finset.univ Finset.univ_nonempty
      (trustBlindUCBScore H s (obsPrefix (prefixProj H s hsH ω)))) :
    (pullCountIco H 0 s optArm260 ω : ℝ) < (3 / 86 : ℝ) * (i : ℝ) := by
  set obs := obsPrefix (prefixProj H s hsH ω)
  have hs0 : s ≠ 0 := by omega
  have hlog_pos : 0 < Real.log (H : ℝ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_of_two_le hH)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hsum_le : ∑ k ∈ nonSupportArms260, (pullCountIco H 0 s k ω : ℝ) ≤
      ∑ _k ∈ nonSupportArms260, ((i : ℝ) / 258) := by
    have h1 : ∑ k ∈ nonSupportArms260, pullCountIco H 0 s k ω ≤ i :=
      (sum_nonSupportArms260_pullCountIco_le ω).trans hsi.le
    have h2 : ∑ k ∈ nonSupportArms260, (pullCountIco H 0 s k ω : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast h1
    rw [Finset.sum_const, card_nonSupportArms260, nsmul_eq_mul]
    linarith
  obtain ⟨k, hk_mem, hk_le⟩ := Finset.exists_le_of_sum_le nonSupportArms260_nonempty hsum_le
  have hNk_le : (trustBlindPullCount obs k : ℝ) ≤ (i : ℝ) / 258 := by
    dsimp only [obs]
    rw [trustBlindPullCount_obsPrefix_prefixProj hsH k ω, Nat.cast_max, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (i : ℝ) / 258 := by
      rw [le_div_iff₀ (by norm_num)]
      have hi258' : (258 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi258
      linarith
    exact max_le h1 hk_le
  have hk_score :
      2 * √(258 * Real.log (H : ℝ) / (i : ℝ)) ≤ trustBlindUCBScore H s obs k := by
    rw [trustBlindUCBScore_of_ne_zero H hs0]
    have hlow := trustBlindUCBRawScore_lower_of_nonneg H
      (obsRewardSum_obsPrefix_nonneg hsH hrew k) hNk_le
    have hdiv : Real.log (H : ℝ) / ((i : ℝ) / 258) = 258 * Real.log (H : ℝ) / (i : ℝ) := by ring
    rwa [hdiv] at hlow
  have hopt_ge : trustBlindUCBScore H s obs k ≤ trustBlindUCBScore H s obs optArm260 :=
    ((mem_argmaxSet_iff Finset.univ_nonempty).mp hmax).2 k (Finset.mem_univ k)
  have hopt_ub := trustBlindUCBRawScore_upper_of_rewardDevSum_le (ucbHardEnv H) hsH optArm260 ω
    hdev
  rw [← trustBlindUCBScore_of_ne_zero H hs0] at hopt_ub
  have hi_ub : (i : ℝ) ≤ 1024 * Real.log (H : ℝ) :=
    (Nat.cast_le.mpr hi_le).trans (Nat.floor_le (by positivity))
  have hsqrt_gt_half : (1 / 2 : ℝ) < √(258 * Real.log (H : ℝ) / (i : ℝ)) := by
    have hsq : (1 / 2 : ℝ) ^ 2 < 258 * Real.log (H : ℝ) / (i : ℝ) := by
      rw [lt_div_iff₀ hi_pos]; nlinarith
    simpa [Real.sqrt_sq] using Real.sqrt_lt_sqrt (by norm_num) hsq
  have hrK_le : (ucbHardEnv H).rewardMean optArm260 ≤ 1 / 3 := by
    rw [ucbHardEnv_toTrustAwareMAB]
    change ucbHardRewardMean H optArm260 ≤ 1 / 3
    rw [ucbHardRewardMean_optArm260]
    have hs_ge := one_le_sqrt_log_add_one H
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set NK : ℝ := (trustBlindPullCount obs optArm260 : ℝ)
  have hNK_pos : 0 < NK := trustBlindPullCount_cast_pos obs optArm260
  have hbonus_lt :
      (1 / 3 : ℝ) * √(258 * Real.log (H : ℝ) / (i : ℝ)) < √(Real.log (H : ℝ) / NK) := by
    linarith
  have hsq_lt :
      ((1 / 3 : ℝ) * √(258 * Real.log (H : ℝ) / (i : ℝ))) ^ 2 < Real.log (H : ℝ) / NK := by
    have hsq := pow_lt_pow_left₀ hbonus_lt (by positivity) (by omega : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_lt
  have hsimp : (1 / 3 : ℝ) ^ 2 * (258 * Real.log (H : ℝ) / (i : ℝ)) =
      (86 / 3 : ℝ) * Real.log (H : ℝ) / (i : ℝ) := by ring
  rw [hsimp, div_lt_div_iff₀ hi_pos hNK_pos] at hsq_lt
  have hNK_lt : NK < (3 / 86 : ℝ) * (i : ℝ) := by nlinarith
  have hn_le_NK : (pullCountIco H 0 s optArm260 ω : ℝ) ≤ NK := by
    dsimp only [NK, obs]
    rw [trustBlindPullCount_obsPrefix_prefixProj hsH optArm260 ω]
    exact_mod_cast le_max_right 1 _
  exact hn_le_NK.trans_lt hNK_lt

/-- **Stage 3 unified strict score dominance (`proof-lb.tex:398–430`)**: for `3 ≤ H` and
`⌊1024 log H⌋ < i ≤ H`, under nonnegative rewards, bounded reward deviation of `optArm260`,
total non-support pulls at most `(3 / 2) s_i`, and `optArm260` pulls at least `s_i / 6`, some arm
`k ∈ nonSupportArms260` strictly beats `optArm260` under **both** `trustBlindUCBScore` and
`trustBlindUCBClippedScore`. -/
theorem exists_nonSupportArm_strict_gt_optArm260_stage3 {H i : ℕ} (hH : 3 ≤ H)
    (hi_gt : stage2End H < i) (hiH : i ≤ H) {ω : BanditHist 260 H}
    (hrew : ∀ j ∈ Finset.Icc 1 (i - 1), 0 ≤ trajReward H j ω)
    (hdev : rewardDevSum (ucbHardEnv H) H 0 (i - 1) optArm260 ω ≤
      √(2 * (pullCountIco H 0 (i - 1) optArm260 ω : ℝ) * Real.log (H : ℝ)))
    (hnonSupp : ∑ k ∈ nonSupportArms260, (pullCountIco H 0 (i - 1) k ω : ℝ) ≤
      (3 / 2 : ℝ) * trustSumBound H i)
    (hoptPull : trustSumBound H i / 6 ≤ (pullCountIco H 0 (i - 1) optArm260 ω : ℝ)) :
    ∃ k ∈ nonSupportArms260,
      trustBlindUCBScore H (i - 1) (obsPrefix (prefixProj H (i - 1) (by omega) ω)) optArm260 <
        trustBlindUCBScore H (i - 1) (obsPrefix (prefixProj H (i - 1) (by omega) ω)) k ∧
      trustBlindUCBClippedScore H (i - 1)
          (obsPrefix (prefixProj H (i - 1) (by omega) ω)) optArm260 <
        trustBlindUCBClippedScore H (i - 1)
          (obsPrefix (prefixProj H (i - 1) (by omega) ω)) k := by
  have hlog1 := one_lt_log_of_three_le hH
  have hh2_gt := Nat.sub_one_lt_floor (1024 * Real.log (H : ℝ))
  have hi_ge2 : 2 ≤ i := by
    have hh2_ge1 : 1 ≤ stage2End H := by
      have : (1 : ℝ) < (stage2End H : ℝ) := by dsimp [stage2End]; linarith
      exact_mod_cast this.le
    omega
  have hs0 : i - 1 ≠ 0 := by omega
  have hsH : i - 1 ≤ H := by omega
  set obs := obsPrefix (prefixProj H (i - 1) hsH ω)
  set si := trustSumBound H i
  have hsi_ge := trustSumBound_ge_511_mul_log hH hi_gt.le
  have hsi_lt := trustSumBound_lt_512_mul_log_mul_one_add_log hH hi_gt.le hiH
  have hsi_pos : 0 < si := by linarith
  have hsum_le : ∑ k ∈ nonSupportArms260, (pullCountIco H 0 (i - 1) k ω : ℝ) ≤
      ∑ _k ∈ nonSupportArms260, (si / 172) := by
    rw [Finset.sum_const, card_nonSupportArms260, nsmul_eq_mul]; linarith
  obtain ⟨k, hk_mem, hk_le⟩ := Finset.exists_le_of_sum_le nonSupportArms260_nonempty hsum_le
  have hNk_le : (trustBlindPullCount obs k : ℝ) ≤ si / 172 := by
    dsimp only [obs]
    rw [trustBlindPullCount_obsPrefix_prefixProj hsH k ω, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) hk_le
  have hk_raw : 26 * √(Real.log (H : ℝ) / si) < trustBlindUCBRawScore H obs k := by
    have hlow := trustBlindUCBRawScore_lower_of_nonneg H
      (obsRewardSum_obsPrefix_nonneg hsH hrew k) hNk_le
    have hdiv : Real.log (H : ℝ) / (si / 172) = 172 * (Real.log (H : ℝ) / si) := by ring
    rw [hdiv, Real.sqrt_mul (by norm_num)] at hlow
    have h26 : (26 : ℝ) < 2 * √172 := by
      have h13 : (13 : ℝ) < √172 := by
        simpa [Real.sqrt_sq] using
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (13 : ℝ) ^ 2 < 172)
      linarith
    have hpos_rt : 0 < √(Real.log (H : ℝ) / si) := Real.sqrt_pos.mpr (by positivity)
    exact (mul_lt_mul_of_pos_right h26 hpos_rt).trans_le (by linarith)
  have hNK_ge : si / 6 ≤ (trustBlindPullCount obs optArm260 : ℝ) := by
    refine hoptPull.trans ?_; dsimp only [obs]
    rw [trustBlindPullCount_obsPrefix_prefixProj hsH optArm260 ω]; exact_mod_cast le_max_right 1 _
  have hopt_ub := trustBlindUCBRawScore_upper_of_rewardDevSum_le (ucbHardEnv H) hsH optArm260 ω
    hdev
  have hbonus_le : 4 * √(Real.log (H : ℝ) / (trustBlindPullCount obs optArm260 : ℝ)) <
      10 * √(Real.log (H : ℝ) / si) := by
    have hle1 : √(Real.log (H : ℝ) / (trustBlindPullCount obs optArm260 : ℝ)) ≤
        √(6 * (Real.log (H : ℝ) / si)) := by
      refine Real.sqrt_le_sqrt ?_
      have hdiv6 : Real.log (H : ℝ) / (si / 6) = 6 * (Real.log (H : ℝ) / si) := by ring
      rw [← hdiv6]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hNK_ge
    rw [Real.sqrt_mul (by norm_num)] at hle1
    have h6 : 4 * √6 < (10 : ℝ) := by
      have h52 : √6 < (5 / 2 : ℝ) :=
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (6 : ℝ) < (5 / 2) ^ 2)).trans_eq
          (Real.sqrt_sq (by positivity))
      linarith
    have hpos_rt : 0 < √(Real.log (H : ℝ) / si) := Real.sqrt_pos.mpr (by positivity)
    linarith [mul_le_mul_of_nonneg_left hle1 (by norm_num : (0 : ℝ) ≤ 4),
      mul_lt_mul_of_pos_right h6 hpos_rt]
  have hrK_lt : (ucbHardEnv H).rewardMean optArm260 < 8 * √(Real.log (H : ℝ) / si) := by
    rw [ucbHardEnv_toTrustAwareMAB]; change ucbHardRewardMean H optArm260 < _
    rw [ucbHardRewardMean_optArm260]
    have h1 : si / (512 * Real.log (H : ℝ)) < Real.log (H : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : 1 / (3 * √(Real.log (H : ℝ) + 1)) < 1 / (3 * √(si / (512 * Real.log (H : ℝ)))) :=
      one_div_lt_one_div_of_lt (by positivity)
        (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) h1) (by norm_num))
    have h3 : 1 / (3 * √(si / (512 * Real.log (H : ℝ)))) ≤ 8 * √(Real.log (H : ℝ) / si) := by
      have hsq1 : (1 / (3 * √(si / (512 * Real.log (H : ℝ))))) ^ 2 ≤
          (8 * √(Real.log (H : ℝ) / si)) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        rw [div_le_iff₀ (by positivity)]; field_simp [hsi_pos.ne', hlog1.ne']; nlinarith
      exact le_of_sq_le_sq hsq1 (by positivity)
    exact h2.trans_le h3
  have hopt_raw : trustBlindUCBRawScore H obs optArm260 < 18 * √(Real.log (H : ℝ) / si) := by
    linarith
  have hopt_lt_one : trustBlindUCBRawScore H obs optArm260 < 1 := by
    have hrt_le : √(Real.log (H : ℝ) / si) ≤ 1 / 22 := by
      have hsq : Real.log (H : ℝ) / si ≤ (1 / 22 : ℝ) ^ 2 := by
        rw [div_le_iff₀ hsi_pos]; nlinarith
      simpa [Real.sqrt_sq] using Real.sqrt_le_sqrt hsq
    linarith
  have hraw_lt : trustBlindUCBRawScore H obs optArm260 < trustBlindUCBRawScore H obs k := by
    have hpos_rt : 0 < √(Real.log (H : ℝ) / si) := Real.sqrt_pos.mpr (by positivity)
    linarith
  refine ⟨k, hk_mem, ?_, ?_⟩
  · rw [trustBlindUCBScore_of_ne_zero H hs0, trustBlindUCBScore_of_ne_zero H hs0]; exact hraw_lt
  · rw [trustBlindUCBClippedScore_of_ne_zero H hs0, trustBlindUCBClippedScore_of_ne_zero H hs0,
      min_eq_right hopt_lt_one.le]
    exact lt_min hopt_lt_one hraw_lt

end SingleStepScoreBounds

end Papers.arxiv_2410_03651

end

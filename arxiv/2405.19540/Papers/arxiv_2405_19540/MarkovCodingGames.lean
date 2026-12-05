module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Sokota, Dylan Sam, Christian
   Schroeder de Witt, Spencer Compton, Jakob Foerster, J. Zico Kolter, "Computing Low-Entropy
   Couplings for Large-Support Distributions", arXiv:2405.19540 (v1),
   https://arxiv.org/abs/2405.19540v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy
public import Papers.arxiv_2405_19540.UnifiedIMEC

/-!
# Markov Coding Games and Multi-Step Online MEME

Formalization of finite-horizon MDPs, Markov coding games (MCGs), and multi-step online
Minimum-Entropy Matching Encoding (MEME) from Sokota, Sam, Schroeder de Witt, Compton, Foerster,
and Kolter, *Computing Low-Entropy Couplings for Large-Support Distributions*
(`arXiv:2405.19540v1`), corresponding to Section 6.1 (lines 570–602) and Appendices D.2
(`\label{app:mcg}`, lines 964–978) and D.3 (`\label{app:meme}`, lines 980–1002) of
`uai2024-template.tex`:

1. **Finite-Horizon MDPs**: `ProbabilityTheory.MDP.History`,
   `ProbabilityTheory.MDP.History.lastState`, `ProbabilityTheory.MDP.HistoryPolicy`,
   `ProbabilityTheory.MDP.StationaryPolicy.toHistoryPolicy`, `mdpHistoryStep`, `mdpTrajectoryDist`,
   `mdpTrajectoryDist_pure`, and `mdpExpectedReturn`.
2. **Markov Coding Games**: `mcgJointHistoryStep`, `mcgJointHistoryDist`, `mcgFullJointDist`,
   `mcgExpectedReturn`, `mcgDecodingAccuracy`, `mcgAccuracyObjective`, `mcgDistanceObjective`,
   `mcgAccuracyObjective_eq_expectedReturn_add`, and `mcgDistanceObjective_eq_expectedReturn_sub`.
3. **Multi-Step Online MEME**: `memeStepCouplingAt`, `memeJointHistoryDist`, `memeStepPolicy`,
   `memeJointHistoryDist_map_fst`, `meme_trajectoryMarginal_eq`, `meme_expectedReturn_eq`,
   `memeActionJointAt`, `condEntropy_memeActionJointAt_le_add_eps`,
   `condEntropy_memeActionJointAt_le`, `condMutualInfoActionGivenHistory_le_add_eps`,
   `memeMAPDecoder`, `memeMAPPolicy`, `le_posteriorPMF_memeMAPDecoder`, and
   `mcgDecodingAccuracy_le_memeMAPPolicy`.
4. **Non-Vacuity Witness**: `meme_mcg_nonvacuity_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory
open PaperLib.ProbabilityTheory

namespace Papers.arxiv_2405_19540

/-! ## Finite-Horizon Markov Decision Processes -/

section FiniteHorizonMDP

universe u

section MDPFuncs
variable {S A : Type u} (ρ₀ : PMF S) (T : S → A → PMF S)

section PolicyVar
variable (π : MDP.HistoryPolicy S A)

/-- One-step MDP history transition distribution sampling $a \sim \pi(t, h)$ and
$s' \sim T(s_t, a)$ and returning $(h, a, s')$. -/
def mdpHistoryStep (t : ℕ) (h : MDP.History S A t) : PMF (MDP.History S A (t + 1)) :=
  (π t h).bind fun a ↦ (T h.lastState a).map fun s' ↦ (h, a, s')

/-- Definitional unfolding of `mdpHistoryStep`. -/
lemma mdpHistoryStep_def (t : ℕ) (h : MDP.History S A t) :
    mdpHistoryStep T π t h =
      (π t h).bind fun a ↦ (T h.lastState a).map fun s' ↦ (h, a, s') := rfl

/-- Pointwise evaluation of `mdpHistoryStep T π t h` at `(h, a, s')`. -/
@[simp, grind =]
lemma mdpHistoryStep_apply_mk (t : ℕ) (h : MDP.History S A t) (a : A) (s' : S) :
    mdpHistoryStep T π t h (h, a, s') = π t h a * T h.lastState a s' := by
  classical
  change ((π t h).bind (β := MDP.History S A t × A × S) fun a' ↦
    (T h.lastState a').map fun s'' ↦ (h, a', s'')) (h, a, s') = π t h a * T h.lastState a s'
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single s']
    · simp
    · intro s'' hs''
      have hne : (h, a, s') ≠ (h, a, s'') :=
        fun heq ↦ hs'' (congrArg Prod.snd (congrArg Prod.snd heq)).symm
      simp [hne]
  · intro a' ha'
    rw [PMF.map_apply, (tsum_congr fun s'' ↦ ?_).trans tsum_zero, mul_zero]
    have hne : (h, a, s') ≠ (h, a', s'') :=
      fun heq ↦ ha' (congrArg Prod.fst (congrArg Prod.snd heq)).symm
    simp [hne]

/-- `mdpHistoryStep T π t h` vanishes at tuples `(h', a, s')` with $h' \ne h$. -/
lemma mdpHistoryStep_apply_of_ne (t : ℕ) (h : MDP.History S A t)
    {h' : MDP.History S A t} (hh : h' ≠ h) (a : A) (s' : S) :
    mdpHistoryStep T π t h (h', a, s') = 0 := by
  classical
  change ((π t h).bind (β := MDP.History S A t × A × S) fun a' ↦
    (T h.lastState a').map fun s'' ↦ (h, a', s'')) (h', a, s') = 0
  rw [PMF.bind_apply]
  refine (tsum_congr fun a' ↦ ?_).trans tsum_zero
  rw [PMF.map_apply, (tsum_congr fun s'' ↦ ?_).trans tsum_zero, mul_zero]
  have hne : (h', a, s') ≠ (h, a', s'') :=
    fun heq ↦ hh (congrArg Prod.fst heq)
  simp [hne]

/-- Pointwise evaluation of `mdpHistoryStep T π t h` at a general history `z`. -/
@[simp, grind =]
lemma mdpHistoryStep_apply
    (t : ℕ) (h : MDP.History S A t) (z : MDP.History S A (t + 1)) :
    mdpHistoryStep T π t h z =
      @ite _ (z.1 = h) (Classical.propDecidable _)
        (π t h z.2.1 * T h.lastState z.2.1 z.2.2) 0 := by
  classical
  rcases z with ⟨h', a, s'⟩
  split_ifs with hh
  · have hh' : h' = h := hh
    subst hh'
    exact mdpHistoryStep_apply_mk T π t h' a s'
  · exact mdpHistoryStep_apply_of_ne T π t h hh a s'

/-- Finite-horizon MDP trajectory distribution over `MDP.History S A t` induced by $\rho_0$, $T$,
and history-dependent policy $\pi$. -/
def mdpTrajectoryDist : ∀ t : ℕ, PMF (MDP.History S A t)
  | 0 => ρ₀
  | t + 1 => (mdpTrajectoryDist t).bind (mdpHistoryStep T π t)

/-- At $t = 0$, `mdpTrajectoryDist` is the initial state distribution $\rho_0$. -/
@[simp, grind =]
lemma mdpTrajectoryDist_zero : mdpTrajectoryDist ρ₀ T π 0 = ρ₀ := rfl

/-- At step $t + 1$, `mdpTrajectoryDist` extends step $t$ by `mdpHistoryStep T π t`. -/
@[simp, grind =]
lemma mdpTrajectoryDist_succ (t : ℕ) :
    mdpTrajectoryDist ρ₀ T π (t + 1) =
      (mdpTrajectoryDist ρ₀ T π t).bind (mdpHistoryStep T π t) := rfl

/-- For a deterministic initial state $x_0 \in S$, `mdpTrajectoryDist (PMF.pure x₀) T π t`
coincides with `ProbabilityTheory.MDP.prefixPMF T π x₀ t`. -/
theorem mdpTrajectoryDist_pure (x₀ : S) :
    ∀ t : ℕ, mdpTrajectoryDist (PMF.pure x₀) T π t = MDP.prefixPMF T π x₀ t
  | 0 => rfl
  | t + 1 => by
      rw [mdpTrajectoryDist_succ, MDP.prefixPMF_succ, mdpTrajectoryDist_pure x₀ t]
      rfl

end PolicyVar

/-- Expected return $\mathbb{E}_{Z \sim (\rho_0, T, \pi)}[\mathcal{R}(Z)]$ over `horizon` steps. -/
def mdpExpectedReturn [Fintype S] [Fintype A]
    (horizon : ℕ) (π : MDP.HistoryPolicy S A) (R : MDP.History S A horizon → ℝ) : ℝ :=
  ∑ z : MDP.History S A horizon, (mdpTrajectoryDist ρ₀ T π horizon z).toReal * R z

/-- Definitional unfolding of `mdpExpectedReturn`. -/
lemma mdpExpectedReturn_def [Fintype S] [Fintype A]
    (horizon : ℕ) (π : MDP.HistoryPolicy S A) (R : MDP.History S A horizon → ℝ) :
    mdpExpectedReturn ρ₀ T horizon π R =
      ∑ z : MDP.History S A horizon, (mdpTrajectoryDist ρ₀ T π horizon z).toReal * R z := rfl

end MDPFuncs
end FiniteHorizonMDP

/-! ## Markov Coding Games -/

section MarkovCodingGames

universe u w

section MCGFuncs
variable {S A : Type u} {M : Type w}
variable (ρ₀ : PMF S) (T : S → A → PMF S) (μ : PMF M)

section MCGSenderPolicy
variable (π_M : ∀ t, MDP.History S A t → M → PMF A)

/-- One-step MCG joint transition kernel on $M \times H_t$: given $(m, h)$, sample
$a \sim \pi_{\mid M}(t, h, m)$ and $s' \sim T(s_t, a)$ independently of $m$, returning
$(m, (h, a, s'))$. -/
def mcgJointHistoryStep (t : ℕ) (mh : M × MDP.History S A t) :
    PMF (M × MDP.History S A (t + 1)) :=
  (π_M t mh.2 mh.1).bind fun a ↦
    (T mh.2.lastState a).map fun s' ↦ (mh.1, (mh.2, a, s'))

/-- Definitional unfolding of `mcgJointHistoryStep`. -/
lemma mcgJointHistoryStep_def (t : ℕ) (mh : M × MDP.History S A t) :
    mcgJointHistoryStep T π_M t mh =
      (π_M t mh.2 mh.1).bind fun a ↦
        (T mh.2.lastState a).map fun s' ↦ (mh.1, (mh.2, a, s')) := rfl

/-- `mcgJointHistoryStep` equals the message-tagged pushforward of `mdpHistoryStep` under the
message-specialized policy `fun t' h' ↦ π_M t' h' mh.1`. -/
lemma mcgJointHistoryStep_eq_map_mdpHistoryStep (t : ℕ) (mh : M × MDP.History S A t) :
    mcgJointHistoryStep T π_M t mh =
      (mdpHistoryStep T (fun t' h' ↦ π_M t' h' mh.1) t mh.2).map fun h' ↦ (mh.1, h') := by
  change ((π_M t mh.2 mh.1).bind (β := M × (MDP.History S A t × A × S)) fun a ↦
      (T mh.2.lastState a).map fun s' ↦ (mh.1, (mh.2, a, s'))) =
    ((π_M t mh.2 mh.1).bind (β := MDP.History S A t × A × S) fun a ↦
      (T mh.2.lastState a).map fun s' ↦ (mh.2, a, s')).map fun h' ↦ (mh.1, h')
  rw [PMF.map_bind]
  refine congrArg ((π_M t mh.2 mh.1).bind) (funext fun a ↦ ?_)
  rw [PMF.map_comp]; rfl

/-- The first marginal of `mcgJointHistoryStep T π_M t mh` is `PMF.pure mh.1`. -/
@[simp]
lemma map_fst_mcgJointHistoryStep (t : ℕ) (mh : M × MDP.History S A t) :
    (mcgJointHistoryStep T π_M t mh).map Prod.fst = PMF.pure mh.1 := by
  rw [mcgJointHistoryStep_eq_map_mdpHistoryStep, PMF.map_comp]; exact PMF.map_const _ mh.1

/-- Joint distribution over $(M, H_t)$ in a Markov coding game with initial state distribution
$\rho_0$, transition kernel $T$, message prior $\mu$, and sender policy $\pi_{\mid M}$. -/
def mcgJointHistoryDist : ∀ t : ℕ, PMF (M × MDP.History S A t)
  | 0 => indepCoupling μ ρ₀
  | t + 1 => (mcgJointHistoryDist t).bind (mcgJointHistoryStep T π_M t)

/-- At $t = 0$, `mcgJointHistoryDist` is the independent product `indepCoupling μ ρ₀`. -/
@[simp, grind =]
lemma mcgJointHistoryDist_zero :
    mcgJointHistoryDist ρ₀ T μ π_M 0 = indepCoupling μ ρ₀ := rfl

/-- At step $t + 1$, `mcgJointHistoryDist` advances by `mcgJointHistoryStep T π_M t`. -/
@[simp, grind =]
lemma mcgJointHistoryDist_succ (t : ℕ) :
    mcgJointHistoryDist ρ₀ T μ π_M (t + 1) =
      (mcgJointHistoryDist ρ₀ T μ π_M t).bind (mcgJointHistoryStep T π_M t) := rfl

/-- The message marginal of `mcgJointHistoryDist` equals $\mu$ at all times $t$. -/
@[simp]
theorem mcgJointHistoryDist_map_fst :
    ∀ t : ℕ, (mcgJointHistoryDist ρ₀ T μ π_M t).map Prod.fst = μ
  | 0 => (isPMFCoupling_indepCoupling μ ρ₀).map_fst
  | t + 1 => by
    rw [mcgJointHistoryDist_succ, PMF.map_bind]; simp_rw [map_fst_mcgJointHistoryStep]
    change (mcgJointHistoryDist ρ₀ T μ π_M t).bind (PMF.pure ∘ Prod.fst) = μ
    rw [PMF.bind_pure_comp]; exact mcgJointHistoryDist_map_fst t

end MCGSenderPolicy

/-- Full MCG joint distribution over $(M, Z, \hat{M})$ combining sender trajectory generation
`mcgJointHistoryDist` and stochastic receiver decoding $\hat{M} \sim \pi_{\mid Z}(Z)$. -/
def mcgFullJointDist (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (π_Z : MDP.History S A horizon → PMF M) : PMF (M × MDP.History S A horizon × M) :=
  (mcgJointHistoryDist ρ₀ T μ π_M horizon).bind fun mz ↦
    (π_Z mz.2).map fun mHat ↦ (mz.1, mz.2, mHat)

/-- Definitional unfolding of `mcgFullJointDist`. -/
lemma mcgFullJointDist_def (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (π_Z : MDP.History S A horizon → PMF M) :
    mcgFullJointDist ρ₀ T μ horizon π_M π_Z =
      (mcgJointHistoryDist ρ₀ T μ π_M horizon).bind fun mz ↦
        (π_Z mz.2).map fun mHat ↦ (mz.1, mz.2, mHat) := rfl

/-- Pointwise evaluation of `mcgFullJointDist` at `(m, z, mHat)`. -/
@[simp, grind =]
lemma mcgFullJointDist_apply (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (π_Z : MDP.History S A horizon → PMF M) (w : M × MDP.History S A horizon × M) :
    mcgFullJointDist ρ₀ T μ horizon π_M π_Z w =
      mcgJointHistoryDist ρ₀ T μ π_M horizon (w.1, w.2.1) * π_Z w.2.1 w.2.2 := by
  classical
  rcases w with ⟨m, z, mHat⟩
  rw [mcgFullJointDist_def, PMF.bind_apply, tsum_eq_single (m, z)]
  · rw [PMF.map_apply, tsum_eq_single mHat]
    · simp
    · intro m' hm'
      have hne : (m, z, mHat) ≠ (m, z, m') :=
        fun heq ↦ hm' (congrArg Prod.snd (congrArg Prod.snd heq)).symm
      simp [hne]
  · rintro ⟨m', z'⟩ hne
    rw [PMF.map_apply, (tsum_congr fun m'' ↦ ?_).trans tsum_zero, mul_zero]
    have hne' : (m, z, mHat) ≠ (m', z', m'') := fun heq ↦
      hne (Prod.ext (congrArg Prod.fst heq).symm (congrArg Prod.fst (congrArg Prod.snd heq)).symm)
    simp [hne']

section FiniteMCG
variable [Fintype S] [Fintype A] [Fintype M]

/-- Expected MDP return $\mathbb{E}[\mathcal{R}(Z)]$ achieved by sender policy $\pi_{\mid M}$
in an MCG. -/
def mcgExpectedReturn (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (R : MDP.History S A horizon → ℝ) : ℝ :=
  ∑ mz : M × MDP.History S A horizon,
    (mcgJointHistoryDist ρ₀ T μ π_M horizon mz).toReal * R mz.2

/-- Definitional unfolding of `mcgExpectedReturn`. -/
lemma mcgExpectedReturn_def (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (R : MDP.History S A horizon → ℝ) :
    mcgExpectedReturn ρ₀ T μ horizon π_M R = ∑ mz : M × MDP.History S A horizon,
      (mcgJointHistoryDist ρ₀ T μ π_M horizon mz).toReal * R mz.2 := rfl

/-- `mcgExpectedReturn` depends on `mcgJointHistoryDist` only through its terminal-trajectory
marginal. -/
theorem mcgExpectedReturn_eq_sum_trajectoryMarginal
    (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (R : MDP.History S A horizon → ℝ) :
    mcgExpectedReturn ρ₀ T μ horizon π_M R =
      ∑ z : MDP.History S A horizon,
        ((mcgJointHistoryDist ρ₀ T μ π_M horizon).map Prod.snd z).toReal * R z := by
  rw [mcgExpectedReturn, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul,
    ← ENNReal.toReal_sum fun m _ ↦ (mcgJointHistoryDist ρ₀ T μ π_M horizon).apply_ne_top (m, z),
    ← PMF.map_snd_apply_fintype]

/-- Receiver decoding accuracy $\mathbb{E}[\mathbb{I}[M = \hat{M}]]$ under sender policy
$\pi_{\mid M}$ and stochastic receiver policy $\pi_{\mid Z}$. -/
def mcgDecodingAccuracy [DecidableEq M] (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M) : ℝ :=
  ∑ w : M × MDP.History S A horizon × M,
    (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * if w.1 = w.2.2 then 1 else 0

/-- Definitional unfolding of `mcgDecodingAccuracy`. -/
lemma mcgDecodingAccuracy_def [DecidableEq M] (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M) :
    mcgDecodingAccuracy ρ₀ T μ horizon π_M π_Z =
      ∑ w : M × MDP.History S A horizon × M,
        (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * if w.1 = w.2.2 then 1 else 0 := rfl

/-- MCG accuracy objective
$\mathbb{E}[\mathcal{R}(Z) + \zeta\,\mathbb{I}[M = \hat{M}] \mid \pi_{\mid M}, \pi_{\mid Z}]$.
-/
def mcgAccuracyObjective [DecidableEq M] (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M)
    (R : MDP.History S A horizon → ℝ) (ζ : ℝ) : ℝ :=
  ∑ w : M × MDP.History S A horizon × M,
    (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal *
      (R w.2.1 + ζ * if w.1 = w.2.2 then 1 else 0)

/-- Definitional unfolding of `mcgAccuracyObjective`. -/
lemma mcgAccuracyObjective_def [DecidableEq M] (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M)
    (R : MDP.History S A horizon → ℝ) (ζ : ℝ) :
    mcgAccuracyObjective ρ₀ T μ horizon π_M π_Z R ζ =
      ∑ w : M × MDP.History S A horizon × M,
        (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal *
          (R w.2.1 + ζ * if w.1 = w.2.2 then 1 else 0) := rfl

/-- MCG distance objective
$\mathbb{E}[\mathcal{R}(Z) - \zeta\, d(M, \hat{M}) \mid \pi_{\mid M}, \pi_{\mid Z}]$. -/
def mcgDistanceObjective (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (π_Z : MDP.History S A horizon → PMF M) (R : MDP.History S A horizon → ℝ)
    (d : M → M → ℝ) (ζ : ℝ) : ℝ :=
  ∑ w : M × MDP.History S A horizon × M,
    (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * (R w.2.1 - ζ * d w.1 w.2.2)

/-- Definitional unfolding of `mcgDistanceObjective`. -/
lemma mcgDistanceObjective_def (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (π_Z : MDP.History S A horizon → PMF M) (R : MDP.History S A horizon → ℝ)
    (d : M → M → ℝ) (ζ : ℝ) :
    mcgDistanceObjective ρ₀ T μ horizon π_M π_Z R d ζ =
      ∑ w : M × MDP.History S A horizon × M,
        (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * (R w.2.1 - ζ * d w.1 w.2.2) := rfl

private lemma sum_fullJoint_mul_reward (horizon : ℕ) (π_M : ∀ t, MDP.History S A t → M → PMF A)
    (π_Z : MDP.History S A horizon → PMF M) (R : MDP.History S A horizon → ℝ) :
    (∑ w : M × MDP.History S A horizon × M,
      (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * R w.2.1) =
      mcgExpectedReturn ρ₀ T μ horizon π_M R := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [mcgExpectedReturn, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hterm : ∀ mHat : M, (mcgFullJointDist ρ₀ T μ horizon π_M π_Z (m, z, mHat)).toReal * R z =
      (mcgJointHistoryDist ρ₀ T μ π_M horizon (m, z)).toReal * R z * (π_Z z mHat).toReal :=
    fun mHat ↦ by rw [mcgFullJointDist_apply, ENNReal.toReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, (π_Z z).sum_toReal_eq_one, mul_one]

/-- Decomposition of the MCG accuracy objective into expected MDP return plus $\zeta$ times
decoding accuracy. -/
theorem mcgAccuracyObjective_eq_expectedReturn_add [DecidableEq M] (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M)
    (R : MDP.History S A horizon → ℝ) (ζ : ℝ) :
    mcgAccuracyObjective ρ₀ T μ horizon π_M π_Z R ζ =
      mcgExpectedReturn ρ₀ T μ horizon π_M R +
        ζ * mcgDecodingAccuracy ρ₀ T μ horizon π_M π_Z := by
  have hpoint : ∀ w : M × MDP.History S A horizon × M,
      (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal *
          (R w.2.1 + ζ * if w.1 = w.2.2 then 1 else 0) =
        (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * R w.2.1 +
          ζ * ((mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal *
            if w.1 = w.2.2 then 1 else 0) := fun w ↦ by ring
  rw [mcgAccuracyObjective]; simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_fullJoint_mul_reward, mcgDecodingAccuracy]

/-- Decomposition of the MCG distance objective into expected MDP return minus $\zeta$ times
expected decoding distortion. -/
theorem mcgDistanceObjective_eq_expectedReturn_sub (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M)
    (R : MDP.History S A horizon → ℝ) (d : M → M → ℝ) (ζ : ℝ) :
    mcgDistanceObjective ρ₀ T μ horizon π_M π_Z R d ζ =
      mcgExpectedReturn ρ₀ T μ horizon π_M R -
        ζ * ∑ w : M × MDP.History S A horizon × M,
          (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * d w.1 w.2.2 := by
  have hpoint : ∀ w : M × MDP.History S A horizon × M,
      (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * (R w.2.1 - ζ * d w.1 w.2.2) =
        (mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * R w.2.1 -
          ζ * ((mcgFullJointDist ρ₀ T μ horizon π_M π_Z w).toReal * d w.1 w.2.2) :=
    fun w ↦ by ring
  rw [mcgDistanceObjective]; simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fullJoint_mul_reward]

end FiniteMCG
end MCGFuncs
end MarkovCodingGames

/-! ## Multi-Step Online MEME -/

section OnlineMEME

universe u w

section Core
variable {S A : Type u} {M : Type w} [Fintype M]

/-- Coupling $\nu = \mathrm{mec}(b^t, \pi(s^t)) \in \Gamma(b^t, \pi(s^t))$ computed by MEME at
history $h \in H_t$ from a joint history distribution $\gamma_t : \mathrm{PMF}(M \times H_t)$. -/
def memeStepCouplingAt (π : MDP.StationaryPolicy S A)
    (mec : ∀ (b : PMF M) (πs : PMF A), {ν : PMF (M × A) // IsPMFCoupling ν b πs})
    {t : ℕ} (γt : PMF (M × MDP.History S A t)) (h : MDP.History S A t) : PMF (M × A) :=
  (mec (posteriorPMF γt h) (π h.lastState)).1

/-- Definitional unfolding of `memeStepCouplingAt`. -/
lemma memeStepCouplingAt_def (π : MDP.StationaryPolicy S A)
    (mec : ∀ (b : PMF M) (πs : PMF A), {ν : PMF (M × A) // IsPMFCoupling ν b πs})
    {t : ℕ} (γt : PMF (M × MDP.History S A t)) (h : MDP.History S A t) :
    memeStepCouplingAt π mec γt h = (mec (posteriorPMF γt h) (π h.lastState)).1 := rfl

/-- Coupling validity of `memeStepCouplingAt`. -/
lemma isPMFCoupling_memeStepCouplingAt (π : MDP.StationaryPolicy S A)
    (mec : ∀ (b : PMF M) (πs : PMF A), {ν : PMF (M × A) // IsPMFCoupling ν b πs})
    {t : ℕ} (γt : PMF (M × MDP.History S A t)) (h : MDP.History S A t) :
    IsPMFCoupling (memeStepCouplingAt π mec γt h) (posteriorPMF γt h) (π h.lastState) :=
  (mec (posteriorPMF γt h) (π h.lastState)).2

variable [Fintype A]
variable (ρ₀ : PMF S) (T : S → A → PMF S) (μ : PMF M) (π : MDP.StationaryPolicy S A)
variable (mec : ∀ (b : PMF M) (πs : PMF A), {ν : PMF (M × A) // IsPMFCoupling ν b πs})

/-- Joint distribution over $(M, H_t)$ induced inductively by multi-step online MEME given initial
distribution $\rho_0$, transition kernel $T$, message prior $\mu$, Markov MDP policy $\pi$, and
coupling subroutine `mec`. -/
def memeJointHistoryDist : ∀ t : ℕ, PMF (M × MDP.History S A t)
  | 0 => indepCoupling μ ρ₀
  | t + 1 =>
    let γt := memeJointHistoryDist t
    let πt : MDP.History S A t → M → PMF A := fun h m ↦
      posteriorPMF ((memeStepCouplingAt π mec γt h).map Prod.swap) m
    γt.bind fun mh ↦
      (πt mh.2 mh.1).bind fun a ↦ (T mh.2.lastState a).map fun s' ↦
        (mh.1, (mh.2, a, s'))

/-- Online MEME message-conditional action policy
$\pi^t_{\mid M}(h, m) = \nu(A^t \mid M = m)$ at time step $t$ and history $h \in H_t$. -/
def memeStepPolicy (t : ℕ) (h : MDP.History S A t) (m : M) : PMF A :=
  posteriorPMF ((memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h).map Prod.swap) m

/-- Definitional unfolding of `memeStepPolicy`. -/
lemma memeStepPolicy_def (t : ℕ) (h : MDP.History S A t) (m : M) :
    memeStepPolicy ρ₀ T μ π mec t h m =
      posteriorPMF
        ((memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h).map Prod.swap) m :=
  rfl

/-- At $t = 0$, `memeJointHistoryDist` equals `indepCoupling μ ρ₀`. -/
@[simp, grind =]
lemma memeJointHistoryDist_zero : memeJointHistoryDist ρ₀ T μ π mec 0 = indepCoupling μ ρ₀ := rfl

/-- At step $t + 1$, `memeJointHistoryDist` advances by `mcgJointHistoryStep` under
`memeStepPolicy`. -/
@[simp, grind =]
lemma memeJointHistoryDist_succ (t : ℕ) :
    memeJointHistoryDist ρ₀ T μ π mec (t + 1) =
      (memeJointHistoryDist ρ₀ T μ π mec t).bind
        (mcgJointHistoryStep T (memeStepPolicy ρ₀ T μ π mec) t) := rfl

/-- `memeJointHistoryDist` coincides with `mcgJointHistoryDist` under `memeStepPolicy` at every
step $t$. -/
theorem memeJointHistoryDist_eq_mcgJointHistoryDist :
    ∀ t : ℕ, memeJointHistoryDist ρ₀ T μ π mec t =
      mcgJointHistoryDist ρ₀ T μ (memeStepPolicy ρ₀ T μ π mec) t
  | 0 => rfl
  | t + 1 => by
    rw [memeJointHistoryDist_succ, mcgJointHistoryDist_succ,
      memeJointHistoryDist_eq_mcgJointHistoryDist t]

/-- **Message-marginal preservation of online MEME**: for every step $t$, the $M$-marginal of
`memeJointHistoryDist` equals the prior $\mu$. -/
@[simp]
theorem memeJointHistoryDist_map_fst (t : ℕ) :
    (memeJointHistoryDist ρ₀ T μ π mec t).map Prod.fst = μ := by
  rw [memeJointHistoryDist_eq_mcgJointHistoryDist, mcgJointHistoryDist_map_fst]

private lemma bind_memeStepPolicy_eq (t : ℕ) (h : MDP.History S A t) :
    (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h).bind
      (fun m ↦ (memeStepPolicy ρ₀ T μ π mec t h m).map fun a ↦ (m, a)) =
      memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h := by
  have hcoup := isPMFCoupling_memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h
  simpa [memeStepPolicy_def, hcoup.map_fst] using
    bind_posteriorPMF_swap_eq (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)

/-- **Trajectory-marginal preservation of online MEME**: for every step $t$, the history
marginal of `memeJointHistoryDist` matches the trajectory distribution of the underlying Markov
MDP policy $\pi$. -/
theorem meme_trajectoryMarginal_eq :
    ∀ t : ℕ, (memeJointHistoryDist ρ₀ T μ π mec t).map Prod.snd =
      mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t
  | 0 => (isPMFCoupling_indepCoupling μ ρ₀).map_snd
  | t + 1 => by
    let γt := memeJointHistoryDist ρ₀ T μ π mec t
    let νt := mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t
    have ih : γt.map Prod.snd = νt := meme_trajectoryMarginal_eq t
    rw [memeJointHistoryDist_succ, PMF.map_bind]
    have hstep_snd : ∀ mh : M × MDP.History S A t,
        (mcgJointHistoryStep T (memeStepPolicy ρ₀ T μ π mec) t mh).map Prod.snd =
          mdpHistoryStep T (fun t' h' ↦ memeStepPolicy ρ₀ T μ π mec t' h' mh.1) t mh.2 :=
      fun mh ↦ by
        rw [mcgJointHistoryStep_eq_map_mdpHistoryStep, PMF.map_comp]; exact PMF.map_id _
    simp_rw [hstep_snd]
    conv_lhs => arg 1; rw [← bind_posteriorPMF_eq (memeJointHistoryDist ρ₀ T μ π mec t), ih]
    rw [PMF.bind_bind]; simp_rw [PMF.bind_map]; rw [mdpTrajectoryDist_succ]
    refine congrArg (νt.bind) (funext fun h ↦ ?_)
    have hact : (posteriorPMF γt h).bind (memeStepPolicy ρ₀ T μ π mec t h) = π h.lastState := by
      have hmap := congrArg (fun p : PMF (M × A) ↦ p.map Prod.snd)
        (bind_memeStepPolicy_eq ρ₀ T μ π mec t h)
      rw [PMF.map_bind] at hmap
      have hinner : ∀ m : M,
          ((memeStepPolicy ρ₀ T μ π mec t h m).map fun a ↦ (m, a)).map Prod.snd =
            memeStepPolicy ρ₀ T μ π mec t h m := fun m ↦ by rw [PMF.map_comp]; exact PMF.map_id _
      simp_rw [hinner] at hmap
      exact hmap.trans (isPMFCoupling_memeStepCouplingAt π mec γt h).map_snd
    simp_rw [Function.comp_def, mdpHistoryStep_def]
    change ((posteriorPMF γt h).bind (β := MDP.History S A t × A × S) fun m ↦
        (memeStepPolicy ρ₀ T μ π mec t h m).bind (β := MDP.History S A t × A × S) fun a ↦
          (T h.lastState a).map fun s' ↦ (h, a, s')) =
      (π.toHistoryPolicy t h).bind (β := MDP.History S A t × A × S) fun a ↦
        (T h.lastState a).map fun s' ↦ (h, a, s')
    rw [← PMF.bind_bind, hact]; rfl

/-- **MEME coupling validity**: at every time step $t$, `memeJointHistoryDist` is a coupling of
$\mu$ and `mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t`. -/
theorem isPMFCoupling_memeJointHistoryDist (t : ℕ) :
    IsPMFCoupling (memeJointHistoryDist ρ₀ T μ π mec t) μ
      (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t) :=
  ⟨memeJointHistoryDist_map_fst ρ₀ T μ π mec t, meme_trajectoryMarginal_eq ρ₀ T μ π mec t⟩

/-- **Expected return invariance of MEME**: the expected MDP return achieved in the MCG by
online MEME equals the expected return of the underlying Markov policy $\pi$ in the MDP. -/
theorem meme_expectedReturn_eq [Fintype S] (horizon : ℕ) (R : MDP.History S A horizon → ℝ) :
    mcgExpectedReturn ρ₀ T μ horizon (memeStepPolicy ρ₀ T μ π mec) R =
      mdpExpectedReturn ρ₀ T horizon π.toHistoryPolicy R := by
  rw [mcgExpectedReturn_eq_sum_trajectoryMarginal]
  simp_rw [← memeJointHistoryDist_eq_mcgJointHistoryDist ρ₀ T μ π mec horizon,
    meme_trajectoryMarginal_eq ρ₀ T μ π mec horizon, mdpExpectedReturn_def]

/-! ### Stepwise Greedy Information Maximization -/

/-- Joint distribution over $(M, (H_t, A_t))$ produced by online MEME at step $t$ before the
environment transition $T$. -/
def memeActionJointAt (t : ℕ) : PMF (M × (MDP.History S A t × A)) :=
  (memeJointHistoryDist ρ₀ T μ π mec t).bind fun mh ↦
    (memeStepPolicy ρ₀ T μ π mec t mh.2 mh.1).map fun a ↦ (mh.1, (mh.2, a))

/-- Definitional unfolding of `memeActionJointAt`. -/
lemma memeActionJointAt_def (t : ℕ) :
    memeActionJointAt ρ₀ T μ π mec t =
      (memeJointHistoryDist ρ₀ T μ π mec t).bind fun mh ↦
        (memeStepPolicy ρ₀ T μ π mec t mh.2 mh.1).map fun a ↦ (mh.1, (mh.2, a)) := rfl

/-- `memeActionJointAt` is generated by sampling $h \sim \nu_t$ and $(m, a) \sim
\mathrm{mec}(b^t(h), \pi(s_t))$. -/
theorem memeActionJointAt_eq_bind_mec (t : ℕ) :
    memeActionJointAt ρ₀ T μ π mec t =
      (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t).bind fun h ↦
        (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h).map
          fun ma ↦ (ma.1, (h, ma.2)) := by
  let γt := memeJointHistoryDist ρ₀ T μ π mec t
  rw [memeActionJointAt_def]
  conv_lhs =>
    arg 1
    rw [← bind_posteriorPMF_eq (memeJointHistoryDist ρ₀ T μ π mec t),
      meme_trajectoryMarginal_eq ρ₀ T μ π mec t]
  rw [PMF.bind_bind]
  refine congrArg ((mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t).bind) (funext fun h ↦ ?_)
  rw [PMF.bind_map, ← bind_memeStepPolicy_eq ρ₀ T μ π mec t h, PMF.map_bind]
  refine congrArg ((posteriorPMF γt h).bind) (funext fun m ↦ ?_)
  rw [PMF.map_comp]; rfl

/-- Pointwise evaluation of `memeActionJointAt` at `(m, (h, a))`. -/
@[simp, grind =]
lemma memeActionJointAt_apply (t : ℕ) (m : M) (h : MDP.History S A t) (a : A) :
    memeActionJointAt ρ₀ T μ π mec t (m, (h, a)) =
      mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t h *
        memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h (m, a) := by
  classical
  rw [memeActionJointAt_eq_bind_mec, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply, tsum_eq_single (m, a)]
    · simp
    · rintro ⟨m', a'⟩ hne
      have hne' : (m, (h, a)) ≠ (m', (h, a')) := fun heq ↦
        hne (Prod.ext (congrArg Prod.fst heq).symm
          (congrArg Prod.snd (congrArg Prod.snd heq)).symm)
      simp [hne']
  · intro h' hh'
    have h0 :
        ((memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h').map
          fun ma ↦ (ma.1, (h', ma.2))) (m, (h, a)) = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun ma ↦ ?_).trans tsum_zero
      have hne : (m, (h, a)) ≠ (ma.1, (h', ma.2)) := fun heq ↦
        hh' (congrArg Prod.fst (congrArg Prod.snd heq)).symm
      simp [hne]
    rw [h0, mul_zero]

/-- Projecting `memeActionJointAt` onto $(M, H_t)$ recovers `memeJointHistoryDist` at time $t$.
-/
theorem map_prefix_memeActionJointAt (t : ℕ) :
    (memeActionJointAt ρ₀ T μ π mec t).map (fun z ↦ (z.1, z.2.1)) =
      memeJointHistoryDist ρ₀ T μ π mec t := by
  rw [memeActionJointAt_def, PMF.map_bind]
  have hinner : ∀ mh : M × MDP.History S A t,
      ((memeStepPolicy ρ₀ T μ π mec t mh.2 mh.1).map fun a ↦ (mh.1, (mh.2, a))).map
          (fun z ↦ (z.1, z.2.1)) = PMF.pure mh := fun mh ↦ by
    rw [PMF.map_comp]; exact PMF.map_const _ mh
  simp_rw [hinner]
  exact PMF.bind_pure _

/-- `memeActionJointAt` is a coupling of $\mu$ and the autoregressive $(H_t, A_t)$-marginal
`autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t) (fun h ↦ π h.lastState)`. -/
theorem isPMFCoupling_memeActionJointAt (t : ℕ) :
    IsPMFCoupling (memeActionJointAt ρ₀ T μ π mec t) μ
      (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
        (fun h ↦ π h.lastState)) := by
  refine ⟨?_, ?_⟩
  · have hcomp : (Prod.fst : M × (MDP.History S A t × A) → M) =
        Prod.fst ∘ fun z : M × (MDP.History S A t × A) ↦ (z.1, z.2.1) := rfl
    rw [hcomp, ← PMF.map_comp, map_prefix_memeActionJointAt, memeJointHistoryDist_map_fst]
  · rw [memeActionJointAt_eq_bind_mec, PMF.map_bind, autoregressiveExtend_def]
    refine congrArg ((mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t).bind) (funext fun h ↦ ?_)
    rw [PMF.map_comp,
      show (Prod.snd ∘ fun ma : M × A ↦ (ma.1, (h, ma.2))) = fun ma ↦ (h, ma.2) from rfl,
      show (fun ma : M × A ↦ (h, ma.2)) = (fun a ↦ (h, a)) ∘ Prod.snd from rfl,
      ← PMF.map_comp, (isPMFCoupling_memeStepCouplingAt π mec _ h).map_snd]

private lemma map_history_of_eq_autoregressiveExtend {M H A : Type*}
    {γ : PMF (M × (H × A))} {νH : PMF H} {νCond : H → PMF A}
    (hγ : γ.map Prod.snd = autoregressiveExtend νH νCond) :
    γ.map (fun z ↦ z.2.1) = νH := by
  have hcomp : (fun z : M × (H × A) ↦ z.2.1) =
      Prod.fst ∘ (Prod.snd : M × (H × A) → H × A) := rfl
  rw [hcomp, ← PMF.map_comp, hγ, map_fst_autoregressiveExtend]

private lemma sliceCoupling_memeActionJointAt_of_ne_zero (t : ℕ) {h : MDP.History S A t}
    (hh : mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t h ≠ 0) :
    sliceCoupling (memeActionJointAt ρ₀ T μ π mec t) h =
      memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h := by
  let νt := mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t
  have hH : (memeActionJointAt ρ₀ T μ π mec t).map (fun z ↦ z.2.1) = νt :=
    map_history_of_eq_autoregressiveExtend (isPMFCoupling_memeActionJointAt ρ₀ T μ π mec t).map_snd
  ext ⟨m, a⟩
  have hmul : νt h * sliceCoupling (memeActionJointAt ρ₀ T μ π mec t) h (m, a) =
      νt h * memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h (m, a) := by
    rw [mul_sliceCoupling_eq hH, memeActionJointAt_apply]
  have hinv := congrArg ((νt h)⁻¹ * ·) hmul
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hh (νt.apply_ne_top h),
    one_mul, one_mul] at hinv

/-- **Greedy stepwise approximate optimality of online MEME (joint entropy)**: if `mec` produces
$\varepsilon$-approximate minimum-entropy couplings at each reachable history $h \in H_t$, then
`memeActionJointAt` achieves joint entropy $\mathcal{H}(M, H_t, A_t)$ within $\varepsilon$ of
every coupling $\tilde{\gamma}$ extending `memeJointHistoryDist ... t` whose conditional
$A_t$-marginal given $H_t$ matches $\pi(s_t)$. -/
theorem jointEntropy_memeActionJointAt_le_add_eps [Fintype S] {ε : ℝ} (t : ℕ)
    (hMEC : ∀ h : MDP.History S A t,
      IsApproxMEC ε (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState))
    {γ_tilde : PMF (M × (MDP.History S A t × A))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ
      (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
        (fun h ↦ π h.lastState)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = memeJointHistoryDist ρ₀ T μ π mec t) :
    jointEntropy (memeActionJointAt ρ₀ T μ π mec t) ≤ jointEntropy γ_tilde + ε := by
  let νt := mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t
  have hγt := isPMFCoupling_memeJointHistoryDist ρ₀ T μ π mec t
  have hH_meme : (memeActionJointAt ρ₀ T μ π mec t).map (fun z ↦ z.2.1) = νt :=
    map_history_of_eq_autoregressiveExtend (isPMFCoupling_memeActionJointAt ρ₀ T μ π mec t).map_snd
  have hH_tilde : γ_tilde.map (fun z ↦ z.2.1) = νt :=
    map_history_of_eq_autoregressiveExtend hγ_tilde.map_snd
  rw [jointEntropy_eq_add_sum_sliceCoupling hH_meme,
    jointEntropy_eq_add_sum_sliceCoupling hH_tilde]
  have hε_sum : ε = ∑ h : MDP.History S A t, (νt h).toReal * ε := by
    rw [← Finset.sum_mul, νt.sum_toReal_eq_one, one_mul]
  rw [add_assoc, hε_sum, ← Finset.sum_add_distrib]
  have hsum_le :
      (∑ h : MDP.History S A t,
          (νt h).toReal * jointEntropy (sliceCoupling (memeActionJointAt ρ₀ T μ π mec t) h)) ≤
        ∑ h : MDP.History S A t,
          ((νt h).toReal * jointEntropy (sliceCoupling γ_tilde h) + (νt h).toReal * ε) := by
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases hh : νt h = 0
    · simp [hh]
    · rw [sliceCoupling_memeActionJointAt_of_ne_zero ρ₀ T μ π mec t hh, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((hMEC h).2 (sliceCoupling γ_tilde h)
        (isPMFCoupling_sliceCoupling_of_extends hγt hγ_tilde hpref hh)) ENNReal.toReal_nonneg
  linarith

/-- **Greedy stepwise approximate optimality of online MEME (conditional entropy)**: if `mec`
produces $\varepsilon$-approximate minimum-entropy couplings, then `memeActionJointAt` achieves
conditional entropy $\mathcal{H}(H_t, A_t \mid M)$ within $\varepsilon$ of every coupling
$\tilde{\gamma}$ extending `memeJointHistoryDist ... t` with conditional $A_t$-marginal $\pi(s_t)$.
-/
theorem condEntropy_memeActionJointAt_le_add_eps [Fintype S] {ε : ℝ} (t : ℕ)
    (hMEC : ∀ h : MDP.History S A t,
      IsApproxMEC ε (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState))
    {γ_tilde : PMF (M × (MDP.History S A t × A))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ
      (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
        (fun h ↦ π h.lastState)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = memeJointHistoryDist ρ₀ T μ π mec t) :
    condEntropy (memeActionJointAt ρ₀ T μ π mec t) ≤ condEntropy γ_tilde + ε := by
  have hjoint := jointEntropy_memeActionJointAt_le_add_eps ρ₀ T μ π mec t hMEC hγ_tilde hpref
  have hfst := (isPMFCoupling_memeActionJointAt ρ₀ T μ π mec t).map_fst
  rw [condEntropy_def, condEntropy_def, hfst, hγ_tilde.map_fst]; linarith

/-- **Greedy stepwise exact optimality of online MEME (joint entropy)**: when `mec` produces exact
minimum-entropy couplings, `memeActionJointAt` minimizes $\mathcal{H}(M, H_t, A_t)$ among all
extensions $\tilde{\gamma}$ matching $\pi(s_t)$. -/
theorem jointEntropy_memeActionJointAt_le [Fintype S] (t : ℕ)
    (hMEC : ∀ h : MDP.History S A t,
      IsMinimumEntropyCoupling (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState))
    {γ_tilde : PMF (M × (MDP.History S A t × A))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ
      (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
        (fun h ↦ π h.lastState)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = memeJointHistoryDist ρ₀ T μ π mec t) :
    jointEntropy (memeActionJointAt ρ₀ T μ π mec t) ≤ jointEntropy γ_tilde := by
  have h0 : ∀ h : MDP.History S A t,
      IsApproxMEC 0 (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState) :=
    fun h ↦ (isApproxMEC_zero_iff _ _ _).2 (hMEC h)
  simpa only [add_zero] using
    jointEntropy_memeActionJointAt_le_add_eps ρ₀ T μ π mec t h0 hγ_tilde hpref

/-- **Greedy stepwise exact optimality of online MEME (conditional entropy)**: when `mec`
produces exact minimum-entropy couplings, `memeActionJointAt` minimizes $\mathcal{H}(H_t, A_t \mid
M)$ among all extensions $\tilde{\gamma}$ matching $\pi(s_t)$. -/
theorem condEntropy_memeActionJointAt_le [Fintype S] (t : ℕ)
    (hMEC : ∀ h : MDP.History S A t,
      IsMinimumEntropyCoupling (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState))
    {γ_tilde : PMF (M × (MDP.History S A t × A))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ
      (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
        (fun h ↦ π h.lastState)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = memeJointHistoryDist ρ₀ T μ π mec t) :
    condEntropy (memeActionJointAt ρ₀ T μ π mec t) ≤ condEntropy γ_tilde := by
  have h0 : ∀ h : MDP.History S A t,
      IsApproxMEC 0 (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState) :=
    fun h ↦ (isApproxMEC_zero_iff _ _ _).2 (hMEC h)
  simpa only [add_zero] using
    condEntropy_memeActionJointAt_le_add_eps ρ₀ T μ π mec t h0 hγ_tilde hpref

/-- Conditional mutual information $\mathcal{I}(M; A_t \mid H_t) = (\mathcal{H}(H_t, A_t) -
\mathcal{H}(H_t)) - (\mathcal{H}(H_t, A_t \mid M) - \mathcal{H}(H_t \mid M))$ of a joint
distribution $\gamma : \mathrm{PMF}(M \times (H_t \times A))$. -/
def condMutualInfoActionGivenHistory {M' H' A' : Type*} [Fintype M'] [Fintype H'] [Fintype A']
    (γ : PMF (M' × (H' × A'))) : ℝ :=
  (pmfShannonEntropyReal (γ.map Prod.snd) - pmfShannonEntropyReal (γ.map fun z ↦ z.2.1)) -
    (condEntropy γ - condEntropy (γ.map fun z ↦ (z.1, z.2.1)))

/-- Definitional unfolding of `condMutualInfoActionGivenHistory`. -/
lemma condMutualInfoActionGivenHistory_def {M' H' A' : Type*}
    [Fintype M'] [Fintype H'] [Fintype A'] (γ : PMF (M' × (H' × A'))) :
    condMutualInfoActionGivenHistory γ =
      (pmfShannonEntropyReal (γ.map Prod.snd) - pmfShannonEntropyReal (γ.map fun z ↦ z.2.1)) -
        (condEntropy γ - condEntropy (γ.map fun z ↦ (z.1, z.2.1))) := rfl

/-- **Greedy stepwise information maximization of online MEME**: if `mec` produces
$\varepsilon$-approximate minimum-entropy couplings, then `memeActionJointAt` maximizes
$\mathcal{I}(M; A_t \mid H_t)$ within $\varepsilon$ among all extensions $\tilde{\gamma}$ matching
$\pi(s_t)$. -/
theorem condMutualInfoActionGivenHistory_le_add_eps [Fintype S] {ε : ℝ} (t : ℕ)
    (hMEC : ∀ h : MDP.History S A t,
      IsApproxMEC ε (memeStepCouplingAt π mec (memeJointHistoryDist ρ₀ T μ π mec t) h)
        (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec t) h) (π h.lastState))
    {γ_tilde : PMF (M × (MDP.History S A t × A))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ
      (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
        (fun h ↦ π h.lastState)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = memeJointHistoryDist ρ₀ T μ π mec t) :
    condMutualInfoActionGivenHistory γ_tilde ≤
      condMutualInfoActionGivenHistory (memeActionJointAt ρ₀ T μ π mec t) + ε := by
  have hcond := condEntropy_memeActionJointAt_le_add_eps ρ₀ T μ π mec t hMEC hγ_tilde hpref
  have hsnd : γ_tilde.map Prod.snd = (memeActionJointAt ρ₀ T μ π mec t).map Prod.snd :=
    hγ_tilde.map_snd.trans (isPMFCoupling_memeActionJointAt ρ₀ T μ π mec t).map_snd.symm
  have hpref_meme := map_prefix_memeActionJointAt ρ₀ T μ π mec t
  have hH : γ_tilde.map (fun z ↦ z.2.1) =
      (memeActionJointAt ρ₀ T μ π mec t).map (fun z ↦ z.2.1) := by
    have hcomp : (fun z : M × (MDP.History S A t × A) ↦ z.2.1) =
        Prod.snd ∘ (fun z : M × (MDP.History S A t × A) ↦ (z.1, z.2.1)) := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, hpref, hpref_meme]
  rw [condMutualInfoActionGivenHistory, condMutualInfoActionGivenHistory, hsnd, hH, hpref,
    hpref_meme]
  linarith

/-! ### Receiver MAP Decoder -/

/-- MEME maximum a posteriori (MAP) receiver decoder selecting a maximizer of
`posteriorPMF (memeJointHistoryDist ... horizon) z` over $M$. -/
def memeMAPDecoder [Nonempty M] (horizon : ℕ) (z : MDP.History S A horizon) : M :=
  (Finset.univ.exists_max_image
    (fun m : M ↦ (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec horizon) z m).toReal)
    Finset.univ_nonempty).choose

/-- Definitional unfolding of `memeMAPDecoder`. -/
lemma memeMAPDecoder_def [Nonempty M] (horizon : ℕ) (z : MDP.History S A horizon) :
    memeMAPDecoder ρ₀ T μ π mec horizon z = (Finset.univ.exists_max_image
      (fun m : M ↦ (posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec horizon) z m).toReal)
      Finset.univ_nonempty).choose := rfl

/-- Stochastic receiver policy wrapping the deterministic MEME MAP decoder as a point mass. -/
def memeMAPPolicy [Nonempty M] (horizon : ℕ) (z : MDP.History S A horizon) : PMF M :=
  PMF.pure (memeMAPDecoder ρ₀ T μ π mec horizon z)

/-- Definitional unfolding of `memeMAPPolicy`. -/
lemma memeMAPPolicy_def [Nonempty M] (horizon : ℕ) (z : MDP.History S A horizon) :
    memeMAPPolicy ρ₀ T μ π mec horizon z =
      PMF.pure (memeMAPDecoder ρ₀ T μ π mec horizon z) := rfl

/-- Pointwise evaluation of `memeMAPPolicy`. -/
@[simp, grind =]
lemma memeMAPPolicy_apply [DecidableEq M] [Nonempty M]
    (horizon : ℕ) (z : MDP.History S A horizon) (m : M) :
    memeMAPPolicy ρ₀ T μ π mec horizon z m =
      if m = memeMAPDecoder ρ₀ T μ π mec horizon z then 1 else 0 := by
  rw [memeMAPPolicy_def, PMF.pure_apply]
  split_ifs <;> rfl

/-- Every message $m \in M$ has posterior probability at most that of `memeMAPDecoder` under
`memeJointHistoryDist`. -/
theorem le_posteriorPMF_memeMAPDecoder [Nonempty M]
    (horizon : ℕ) (z : MDP.History S A horizon) (m : M) :
    posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec horizon) z m ≤
      posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec horizon) z
        (memeMAPDecoder ρ₀ T μ π mec horizon z) := by
  let post := posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec horizon) z
  have hmax := (Finset.univ.exists_max_image (fun m' : M ↦ (post m').toReal)
    Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)
  exact (ENNReal.toReal_le_toReal (post.apply_ne_top m)
    (post.apply_ne_top (memeMAPDecoder ρ₀ T μ π mec horizon z))).1 hmax

end Core

private lemma mcgDecodingAccuracy_eq_sum_posterior {S A : Type u} {M : Type w}
    [Fintype S] [Fintype A] [Fintype M] [DecidableEq M]
    (ρ₀ : PMF S) (T : S → A → PMF S) (μ : PMF M) (horizon : ℕ)
    (π_M : ∀ t, MDP.History S A t → M → PMF A) (π_Z : MDP.History S A horizon → PMF M) :
    mcgDecodingAccuracy ρ₀ T μ horizon π_M π_Z = ∑ z : MDP.History S A horizon,
      ((mcgJointHistoryDist ρ₀ T μ π_M horizon).map Prod.snd z).toReal *
        ∑ m : M, (posteriorPMF (mcgJointHistoryDist ρ₀ T μ π_M horizon) z m).toReal *
          (π_Z z m).toReal := by
  let γ := mcgJointHistoryDist ρ₀ T μ π_M horizon
  rw [mcgDecodingAccuracy, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · rw [mcgFullJointDist_apply, ENNReal.toReal_mul, ite_eq_left rfl, mul_one]
    by_cases hz : γ.map Prod.snd z = 0
    · have hle : γ (m, z) ≤ γ.map Prod.snd z := by
        rw [γ.map_snd_apply_fintype z]
        exact Finset.single_le_sum (f := fun m' ↦ γ (m', z)) (fun _ _ ↦ zero_le) (Finset.mem_univ m)
      have hγ0 : γ (m, z) = 0 := le_antisymm (hle.trans_eq hz) zero_le
      change (γ (m, z)).toReal * (π_Z z m).toReal =
        (γ.map Prod.snd z).toReal * ((posteriorPMF γ z m).toReal * (π_Z z m).toReal)
      rw [hz, hγ0]; simp
    · have hmul : γ.map Prod.snd z * posteriorPMF γ z m = γ (m, z) := by
        rw [posteriorPMF_apply_of_ne_zero hz, mul_comm (γ (m, z)), ← mul_assoc,
          ENNReal.mul_inv_cancel hz ((γ.map Prod.snd).apply_ne_top z), one_mul]
      change (γ (m, z)).toReal * (π_Z z m).toReal =
        (γ.map Prod.snd z).toReal * ((posteriorPMF γ z m).toReal * (π_Z z m).toReal)
      rw [← hmul, ENNReal.toReal_mul, mul_assoc]
  · intro m' _ hm'; rw [ite_eq_right hm', mul_zero]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- **Bayes optimality of the MEME MAP decoder**: among all stochastic receiver decoders
$\pi_{\mid Z}$, the deterministic MAP policy `memeMAPPolicy` maximizes decoding accuracy. -/
theorem mcgDecodingAccuracy_le_memeMAPPolicy {S A : Type u} {M : Type w}
    [Fintype S] [Fintype A] [Fintype M] [DecidableEq M] [Nonempty M]
    (ρ₀ : PMF S) (T : S → A → PMF S) (μ : PMF M) (π : MDP.StationaryPolicy S A)
    (mec : ∀ (b : PMF M) (πs : PMF A), {ν : PMF (M × A) // IsPMFCoupling ν b πs})
    (horizon : ℕ) (π_Z : MDP.History S A horizon → PMF M) :
    mcgDecodingAccuracy ρ₀ T μ horizon (memeStepPolicy ρ₀ T μ π mec) π_Z ≤
      mcgDecodingAccuracy ρ₀ T μ horizon (memeStepPolicy ρ₀ T μ π mec)
        (memeMAPPolicy ρ₀ T μ π mec horizon) := by
  rw [mcgDecodingAccuracy_eq_sum_posterior, mcgDecodingAccuracy_eq_sum_posterior]
  refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let γ := mcgJointHistoryDist ρ₀ T μ (memeStepPolicy ρ₀ T μ π mec) horizon
  let post := posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec horizon) z
  have hγ : γ = memeJointHistoryDist ρ₀ T μ π mec horizon :=
    (memeJointHistoryDist_eq_mcgJointHistoryDist ρ₀ T μ π mec horizon).symm
  have hbound : ∑ m : M, (posteriorPMF γ z m).toReal * (π_Z z m).toReal ≤
      (post (memeMAPDecoder ρ₀ T μ π mec horizon z)).toReal := by
    have hterm : ∀ m : M, (posteriorPMF γ z m).toReal * (π_Z z m).toReal ≤
        (post (memeMAPDecoder ρ₀ T μ π mec horizon z)).toReal * (π_Z z m).toReal := fun m ↦ by
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      rw [hγ]
      exact ENNReal.toReal_mono (post.apply_ne_top _)
        (le_posteriorPMF_memeMAPDecoder ρ₀ T μ π mec horizon z m)
    exact (Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq (by
      rw [← Finset.mul_sum, (π_Z z).sum_toReal_eq_one, mul_one])
  refine hbound.trans_eq ?_
  rw [Finset.sum_eq_single (memeMAPDecoder ρ₀ T μ π mec horizon z)]
  · rw [memeMAPPolicy, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, mul_one,
      ← memeJointHistoryDist_eq_mcgJointHistoryDist]
  · intro m _ hm; rw [memeMAPPolicy, PMF.pure_apply, ite_eq_right hm, ENNReal.toReal_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end OnlineMEME

/-! ## Non-Vacuity Witness -/

section NonVacuityWitness

private lemma quarter_add_three_quarters : (4⁻¹ : ℝ≥0∞) + (3 : ℝ≥0∞) * 4⁻¹ = 1 := by
  have h : (4⁻¹ : ℝ≥0∞) + (3 : ℝ≥0∞) * 4⁻¹ = (1 + 3) * 4⁻¹ := by ring
  rw [h, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private def witnessBernoulli (p0 p1 : ℝ≥0∞) (hsum : p0 + p1 = 1) : PMF (Fin 2) :=
  PMF.ofFintype ![p0, p1] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hsum)

@[simp]
private lemma witnessBernoulli_zero (p0 p1 : ℝ≥0∞) (hsum : p0 + p1 = 1) :
    witnessBernoulli p0 p1 hsum 0 = p0 := rfl

@[simp]
private lemma witnessBernoulli_one (p0 p1 : ℝ≥0∞) (hsum : p0 + p1 = 1) :
    witnessBernoulli p0 p1 hsum 1 = p1 := rfl

private lemma three_quarters_add_quarter : (3 : ℝ≥0∞) * 4⁻¹ + 4⁻¹ = 1 :=
  (add_comm _ _).trans quarter_add_three_quarters

/-- **Joint non-vacuity witness** for finite-horizon MDPs, Markov coding games, and multi-step
online MEME: constructs a concrete 2-state, 2-action, horizon-2 MDP with nontrivial stochastic
transitions, nontrivial Markov policy, nonuniform binary message prior, exact MEC subroutine,
nontrivial reward, and Bayes-optimal MAP decoder satisfying all coupling, marginal, return,
greedy conditional-entropy, and MAP-optimality invariants simultaneously. -/
theorem meme_mcg_nonvacuity_witness :
    ∃ (ρ₀ : PMF (Fin 2)) (T : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : PMF (Fin 2))
      (π : MDP.StationaryPolicy (Fin 2) (Fin 2))
      (mec : ∀ (b : PMF (Fin 2)) (πs : PMF (Fin 2)),
        {ν : PMF (Fin 2 × Fin 2) // IsPMFCoupling ν b πs})
      (R : MDP.History (Fin 2) (Fin 2) 2 → ℝ) (π_Z : MDP.History (Fin 2) (Fin 2) 2 → PMF (Fin 2))
      (ζ : ℝ),
      μ 0 ≠ μ 1 ∧
      (π 0 ≠ π 1 ∧ ∀ s a, π s a ≠ 0) ∧
      ((∀ s a s', T s a s' ≠ 0) ∧ T 0 0 ≠ T 0 1) ∧
      (∃ z₁ z₂, R z₁ ≠ R z₂) ∧
      0 < ζ ∧
      (∀ t, (memeJointHistoryDist ρ₀ T μ π mec t).map Prod.fst = μ) ∧
      (∀ t, (memeJointHistoryDist ρ₀ T μ π mec t).map Prod.snd =
        mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t) ∧
      mcgExpectedReturn ρ₀ T μ 2 (memeStepPolicy ρ₀ T μ π mec) R =
        mdpExpectedReturn ρ₀ T 2 π.toHistoryPolicy R ∧
      mcgAccuracyObjective ρ₀ T μ 2 (memeStepPolicy ρ₀ T μ π mec) π_Z R ζ =
        mcgExpectedReturn ρ₀ T μ 2 (memeStepPolicy ρ₀ T μ π mec) R +
          ζ * mcgDecodingAccuracy ρ₀ T μ 2 (memeStepPolicy ρ₀ T μ π mec) π_Z ∧
      (∀ t γ_tilde,
        IsPMFCoupling γ_tilde μ
          (autoregressiveExtend (mdpTrajectoryDist ρ₀ T π.toHistoryPolicy t)
            (fun h ↦ π h.lastState)) →
        γ_tilde.map (fun z ↦ (z.1, z.2.1)) = memeJointHistoryDist ρ₀ T μ π mec t →
        condEntropy (memeActionJointAt ρ₀ T μ π mec t) ≤ condEntropy γ_tilde) ∧
      (∀ z m,
        posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec 2) z m ≤
          posteriorPMF (memeJointHistoryDist ρ₀ T μ π mec 2) z
            (memeMAPDecoder ρ₀ T μ π mec 2 z)) ∧
      (∀ π_Z',
        mcgDecodingAccuracy ρ₀ T μ 2 (memeStepPolicy ρ₀ T μ π mec) π_Z' ≤
          mcgDecodingAccuracy ρ₀ T μ 2 (memeStepPolicy ρ₀ T μ π mec) π_Z) := by
  let ρ₀ : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  let pQuarter : PMF (Fin 2) := witnessBernoulli 4⁻¹ (3 * 4⁻¹) quarter_add_three_quarters
  let pThreeQuarters : PMF (Fin 2) := witnessBernoulli (3 * 4⁻¹) 4⁻¹ three_quarters_add_quarter
  let T : Fin 2 → Fin 2 → PMF (Fin 2) :=
    fun s a ↦ if s = a then pThreeQuarters else pQuarter
  let μ : PMF (Fin 2) := pQuarter
  let π : MDP.StationaryPolicy (Fin 2) (Fin 2) :=
    fun s ↦ if s = 0 then pThreeQuarters else pQuarter
  let mec : ∀ (b : PMF (Fin 2)) (πs : PMF (Fin 2)),
      {ν : PMF (Fin 2 × Fin 2) // IsPMFCoupling ν b πs} :=
    fun b πs ↦ ⟨exactMEC b πs, isPMFCoupling_exactMEC b πs⟩
  let R : MDP.History (Fin 2) (Fin 2) 2 → ℝ := fun z ↦ if z.lastState = 0 then 1 else 0
  let π_Z : MDP.History (Fin 2) (Fin 2) 2 → PMF (Fin 2) := memeMAPPolicy ρ₀ T μ π mec 2
  have hq_ne_3q : (4⁻¹ : ℝ≥0∞) ≠ 3 * 4⁻¹ := by
    intro h
    have hreal := congrArg ENNReal.toReal h
    norm_num at hreal
  refine ⟨ρ₀, T, μ, π, mec, R, π_Z, 1, ?_, ?_, ?_, ?_, one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq_ne_3q
  · refine ⟨fun h ↦ ?_, fun s a ↦ ?_⟩
    · have h0 := congrArg (fun p : PMF (Fin 2) ↦ p 0) h
      simp [π, pThreeQuarters, pQuarter] at h0
      exact hq_ne_3q h0.symm
    · fin_cases s <;> fin_cases a <;> simp [π, pThreeQuarters, pQuarter]
  · refine ⟨fun s a s' ↦ ?_, fun h ↦ ?_⟩
    · fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp [T, pThreeQuarters, pQuarter]
    · have h0 := congrArg (fun p : PMF (Fin 2) ↦ p 0) h
      simp [T, pThreeQuarters, pQuarter] at h0
      exact hq_ne_3q h0.symm
  · refine ⟨(((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)), (0 : Fin 2), (0 : Fin 2)),
      (((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)), (0 : Fin 2), (1 : Fin 2)), ?_⟩
    change (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) ≠ if (1 : Fin 2) = 0 then 1 else 0
    simp
  · exact memeJointHistoryDist_map_fst ρ₀ T μ π mec
  · exact meme_trajectoryMarginal_eq ρ₀ T μ π mec
  · exact meme_expectedReturn_eq ρ₀ T μ π mec 2 R
  · exact mcgAccuracyObjective_eq_expectedReturn_add ρ₀ T μ 2
      (memeStepPolicy ρ₀ T μ π mec) π_Z R 1
  · exact fun t γ_tilde hγ_tilde hpref ↦
      condEntropy_memeActionJointAt_le ρ₀ T μ π mec t
        (fun h ↦ isMinimumEntropyCoupling_exactMEC _ _) hγ_tilde hpref
  · exact le_posteriorPMF_memeMAPDecoder ρ₀ T μ π mec 2
  · exact mcgDecodingAccuracy_le_memeMAPPolicy ρ₀ T μ π mec 2

end NonVacuityWitness

end Papers.arxiv_2405_19540

end

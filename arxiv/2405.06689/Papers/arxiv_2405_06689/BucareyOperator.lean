module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoto Kudo, Youhei Akimoto, "Policy
   Iteration for Two-Player General-Sum Stochastic Stackelberg Games", arXiv:2405.06689 (v2),
   https://arxiv.org/abs/2405.06689v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06689.Defs

import Mathlib.Tactic.Linarith

/-!
# One-Step Stackelberg Dynamic Programming Operator and Fixed-Point Characterization

Formalization of Section 5 and Appendix A of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v2`):

- **One-step Stackelberg dynamic programming operator**: stage Q-functions `oneStepQValueA` and
  `oneStepQValueB`, one-step follower best-response correspondence `oneStepFollowerBestResponse`,
  tie-broken follower best response `oneStepFollowerBR`, induced policy `oneStepFollowerBRPolicy`,
  one-step leader objective `oneStepLeaderValue`, leader Stackelberg correspondence
  `oneStepLeaderBestResponse`, the operator `bucareyOp`, and
  fixed-point equilibria `IsBucareyFPE`.
- **Fixed-point characterization**: for any fixed point
  $V = (V_A, V_B)$ of $T$, $V_A(s) = \max_{f \in \mathcal{W}_A} V_A^{f R_B(f, V_B)}(s)$ is
  attained by $\bar{f} = R_A(V)$, $V_B(s) = \max_{g \in \mathcal{W}_B} V_B^{\bar{f} g}(s)$ is
  attained by $\bar{g} = R_B(\bar{f}, V_B)$, $\bar{g} = R_B^*(\bar{f})$,
  and $V_A^{\bar{f}\dag} = V_A$.
- **Sufficient conditions for FPE-SSE coincidence (Section 5, lines 690–693)**: whenever the
  follower is myopic ($\gamma_B = 0$) or the transition kernel $\hat{p}$ is independent of the
  follower's action, $R_B(f, V_B) = R_B^*(f)$ for all $f \in \mathcal{W}_A$ and every Bucarey FPE
  policy is an SSE policy (`IsSSEPolicy`).

## Main declarations

- `Papers.arxiv_2405_06689.oneStepQValueA`, `Papers.arxiv_2405_06689.oneStepQValueB`,
  `Papers.arxiv_2405_06689.oneStepFollowerBestResponse`,
  `Papers.arxiv_2405_06689.oneStepFollowerBR`,
  `Papers.arxiv_2405_06689.oneStepFollowerBRPolicy`,
  `Papers.arxiv_2405_06689.oneStepLeaderValue`,
  `Papers.arxiv_2405_06689.oneStepLeaderBestResponse`,
  `Papers.arxiv_2405_06689.bucareyOp`, `Papers.arxiv_2405_06689.IsBucareyFPE`.
- `Papers.arxiv_2405_06689.bucarey_fpe_leader_value_eq`,
  `Papers.arxiv_2405_06689.bucarey_fpe_follower_value_eq`,
  `Papers.arxiv_2405_06689.bucarey_fpe_characterization`,
  `Papers.arxiv_2405_06689.bucarey_fpe_leaderBestResponseValue_eq`.
- `Papers.arxiv_2405_06689.bucarey_fpe_isSSEPolicy_of_myopic_follower`,
  `Papers.arxiv_2405_06689.bucarey_fpe_isSSEPolicy_of_follower_indep_trans`.

## Source correspondence

- `arvix_submission.tex`, Section 5
  and Appendix A:
  - `\label{eq:quasi-SEeq_Bucarey}`: `bucareyOp`
  - `\label{thrm:thrm_Bucarey}`, `\label{eq:Bucarey_FPE_value_A}`:
    `bucarey_fpe_leader_value_eq`, `bucarey_fpe_follower_value_eq`, `bucarey_fpe_characterization`,
    `bucarey_fpe_leaderBestResponseValue_eq`
  - Section 5 lines 690–693: `bucarey_fpe_isSSEPolicy_of_myopic_follower`,
    `bucarey_fpe_isSSEPolicy_of_follower_indep_trans`

## Formalization Notes

None for Section 5 or Appendix A. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory

/-! ### One-Step Stackelberg Dynamic Programming Operator (Section 5) -/

section BucareyDefs

section OneStepQDefs

variable {S A B : Type*} [Fintype S] [Fintype A]
  (G : StochasticStackelbergGame S A B)

/-- Leader's one-step continuation payoff
$q_A(s, f_s, b) = r_A(s, f_s, b) + \gamma_A \sum_{s' \in \mathcal{S}}
p(s' \mid s, f_s, b)\,v_A(s')$ (Section 5). -/
def oneStepQValueA (s : S) (fs : PMF A) (b : B) (vA : ValueFn S) : ℝ :=
  marginalRewardA G s fs b + G.γA * ∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s'

lemma oneStepQValueA_def (s : S) (fs : PMF A) (b : B) (vA : ValueFn S) :
    oneStepQValueA G s fs b vA =
      marginalRewardA G s fs b +
        G.γA * ∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s' := (rfl)

@[simp]
lemma oneStepQValueA_pure (s : S) (a : A) (b : B) (vA : ValueFn S) :
    oneStepQValueA G s (PMF.pure a) b vA =
      G.rA s a b + G.γA * ∑ s' : S, ((G.p s a b) s').toReal * vA s' := by
  simp [oneStepQValueA_def]

/-- Follower's one-step continuation payoff
$q_B(s, f_s, b) = r_B(s, f_s, b) + \gamma_B \sum_{s' \in \mathcal{S}}
p(s' \mid s, f_s, b)\,v_B(s')$ (Section 5). -/
def oneStepQValueB (s : S) (fs : PMF A) (b : B) (vB : ValueFn S) : ℝ :=
  marginalRewardB G s fs b + G.γB * ∑ s' : S, ((marginalTrans G s fs b) s').toReal * vB s'

lemma oneStepQValueB_def (s : S) (fs : PMF A) (b : B) (vB : ValueFn S) :
    oneStepQValueB G s fs b vB =
      marginalRewardB G s fs b +
        G.γB * ∑ s' : S, ((marginalTrans G s fs b) s').toReal * vB s' := (rfl)

@[simp]
lemma oneStepQValueB_pure (s : S) (a : A) (b : B) (vB : ValueFn S) :
    oneStepQValueB G s (PMF.pure a) b vB =
      G.rB s a b + G.γB * ∑ s' : S, ((G.p s a b) s').toReal * vB s' := by
  simp [oneStepQValueB_def]

end OneStepQDefs

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  (G : StochasticStackelbergGame S A B)

lemma abs_oneStepQValueA_le (s : S) (fs : PMF A) (b : B) (vA : ValueFn S) :
    |oneStepQValueA G s fs b vA| ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ + G.γA * ‖vA‖ := by
  rw [oneStepQValueA_def]
  have hr : |marginalRewardA G s fs b| ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ :=
    abs_marginalRewardA_le G (fun s' a b' ↦
      norm_le_pi_norm (fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2) (s', a, b')) s fs b
  have hsum : |∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s'| ≤ ‖vA‖ := by
    calc
      |∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s'|
        ≤ ∑ s' : S, |((marginalTrans G s fs b) s').toReal * vA s'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, ((marginalTrans G s fs b) s').toReal * |vA s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s' : S, ((marginalTrans G s fs b) s').toReal * ‖vA‖ :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (Real.norm_eq_abs (vA s') ▸ norm_le_pi_norm vA s') ENNReal.toReal_nonneg
      _ = ‖vA‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc
    |marginalRewardA G s fs b + G.γA * ∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s'|
      ≤ |marginalRewardA G s fs b| +
          |G.γA * ∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s'| := abs_add_le _ _
    _ = |marginalRewardA G s fs b| +
          G.γA * |∑ s' : S, ((marginalTrans G s fs b) s').toReal * vA s'| := by
        rw [abs_mul, abs_of_nonneg G.hγA₀]
    _ ≤ ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ + G.γA * ‖vA‖ := by
      gcongr
      exact G.hγA₀

section NonemptyFollowerActions

variable [Nonempty B]

/-- One-step follower best-response action set $R_B(s, f_s, v_B) = \argmax_{b \in \mathcal{B}}
q_B(s, f_s, b)$ at state $s$ for mixed leader action $f_s$ and value vector $v_B$. -/
def oneStepFollowerBestResponse (s : S) (fs : PMF A) (vB : ValueFn S) : Finset B := by
  classical
  exact Finset.univ.filter (fun b ↦
    oneStepQValueB G s fs b vB =
      Finset.univ.sup' Finset.univ_nonempty (fun b' ↦ oneStepQValueB G s fs b' vB))

@[simp, grind =]
lemma mem_oneStepFollowerBestResponse {s : S} {fs : PMF A} {vB : ValueFn S} {b : B} :
    b ∈ oneStepFollowerBestResponse G s fs vB ↔
      ∀ b' : B, oneStepQValueB G s fs b' vB ≤ oneStepQValueB G s fs b vB := by
  classical
  rw [oneStepFollowerBestResponse, Finset.mem_filter]
  refine ⟨fun ⟨_, hb⟩ b' ↦ ?_, fun h ↦ ⟨Finset.mem_univ b, le_antisymm ?_ ?_⟩⟩
  · rw [hb]
    exact Finset.le_sup' (fun b' ↦ oneStepQValueB G s fs b' vB) (Finset.mem_univ b')
  · exact Finset.le_sup' (fun b' ↦ oneStepQValueB G s fs b' vB) (Finset.mem_univ b)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun b' _ ↦ h b'

/-- Nonemptiness of $R_B(s, f_s, v_B)$ for every $s$, $f_s$, and $v_B$ (Section 5). -/
theorem oneStepFollowerBestResponse_nonempty (s : S) (fs : PMF A) (vB : ValueFn S) :
    (oneStepFollowerBestResponse G s fs vB).Nonempty := by
  classical
  obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ oneStepQValueB G s fs b vB)
  exact ⟨b, by rw [oneStepFollowerBestResponse, Finset.mem_filter]; exact ⟨hb, hsup.symm⟩⟩

/-- Deterministically tie-broken one-step follower best response $R_B(s, f_s, v_B) \in \mathcal{B}$
using the game's tie-breaker `G.tieBreak`. -/
def oneStepFollowerBR (s : S) (fs : PMF A) (vB : ValueFn S) : B :=
  G.tieBreak s ⟨oneStepFollowerBestResponse G s fs vB,
    oneStepFollowerBestResponse_nonempty G s fs vB⟩

lemma oneStepFollowerBR_def (s : S) (fs : PMF A) (vB : ValueFn S) :
    oneStepFollowerBR G s fs vB =
      G.tieBreak s ⟨oneStepFollowerBestResponse G s fs vB,
        oneStepFollowerBestResponse_nonempty G s fs vB⟩ := (rfl)

lemma oneStepFollowerBR_mem (s : S) (fs : PMF A) (vB : ValueFn S) :
    oneStepFollowerBR G s fs vB ∈ oneStepFollowerBestResponse G s fs vB :=
  G.tieBreak_mem s ⟨oneStepFollowerBestResponse G s fs vB,
    oneStepFollowerBestResponse_nonempty G s fs vB⟩

lemma oneStepQValueB_le_oneStepFollowerBR (s : S) (fs : PMF A) (vB : ValueFn S) (b : B) :
    oneStepQValueB G s fs b vB ≤
      oneStepQValueB G s fs (oneStepFollowerBR G s fs vB) vB :=
  (mem_oneStepFollowerBestResponse G).mp (oneStepFollowerBR_mem G s fs vB) b

/-- Deterministic stationary policy $R_B(f, v_B) \in \mathcal{W}_B^d$ induced by one-step
follower best responses against $f \in \mathcal{W}_A$ and continuation value $v_B \in
\mathcal{F}_{\mathcal{S}}$. -/
def oneStepFollowerBRPolicy (f : LeaderPolicy S A) (vB : ValueFn S) : DetFollowerPolicy S B :=
  fun s ↦ oneStepFollowerBR G s (f s) vB

lemma oneStepFollowerBRPolicy_def (f : LeaderPolicy S A) (vB : ValueFn S) :
    oneStepFollowerBRPolicy G f vB = fun s ↦ oneStepFollowerBR G s (f s) vB := (rfl)

@[simp]
lemma oneStepFollowerBRPolicy_apply (f : LeaderPolicy S A) (vB : ValueFn S) (s : S) :
    oneStepFollowerBRPolicy G f vB s = oneStepFollowerBR G s (f s) vB := (rfl)

/-- When $v_B$ equals `followerOptValue G f`, the one-step follower best-response set coincides
with `bestResponseActions G s f`. -/
lemma oneStepFollowerBestResponse_followerOptValue_eq (s : S) (f : LeaderPolicy S A) :
    oneStepFollowerBestResponse G s (f s) (followerOptValue G f) =
      bestResponseActions G s f := by
  ext b
  simp only [mem_oneStepFollowerBestResponse, mem_bestResponseActions,
    followerBestResponseQVal_apply, oneStepQValueB_def]

/-- When $v_B$ equals `followerOptValue G f`, the tie-broken one-step follower policy coincides
with `bestResponse G f`. -/
lemma oneStepFollowerBRPolicy_followerOptValue_eq (f : LeaderPolicy S A) :
    oneStepFollowerBRPolicy G f (followerOptValue G f) = bestResponse G f := by
  ext s
  rw [oneStepFollowerBRPolicy_apply, bestResponse_apply, oneStepFollowerBR_def,
    bestResponseAction_def]
  congr 1
  exact Subtype.ext (oneStepFollowerBestResponse_followerOptValue_eq G s f)

/-- Leader's one-step Stackelberg objective
$q_A(s, f_s, R_B(s, f_s, v_B))$ at state $s$ for mixed leader action $f_s$ and continuation pair
$v = (v_A, v_B)$. -/
def oneStepLeaderValue (v : ValueFn S × ValueFn S) (s : S) (fs : PMF A) : ℝ :=
  oneStepQValueA G s fs (oneStepFollowerBR G s fs v.2) v.1

lemma oneStepLeaderValue_def (v : ValueFn S × ValueFn S) (s : S) (fs : PMF A) :
    oneStepLeaderValue G v s fs =
      oneStepQValueA G s fs (oneStepFollowerBR G s fs v.2) v.1 := (rfl)

lemma bddAbove_oneStepLeaderValue (v : ValueFn S × ValueFn S) (s : S) :
    BddAbove (Set.range (oneStepLeaderValue G v s)) := by
  refine ⟨‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ + G.γA * ‖v.1‖, ?_⟩
  rintro y ⟨fs, rfl⟩
  rw [oneStepLeaderValue_def]
  exact (le_abs_self _).trans (abs_oneStepQValueA_le G s fs (oneStepFollowerBR G s fs v.2) v.1)

/-- Leader's one-step Stackelberg best-response set
$R_A(s, v) = \argmax_{f_s \in \Delta(\mathcal{A})} q_A(s, f_s, R_B(s, f_s, v_B))$. -/
def oneStepLeaderBestResponse (s : S) (v : ValueFn S × ValueFn S) : Set (PMF A) :=
  {fs : PMF A | ∀ fs' : PMF A, oneStepLeaderValue G v s fs' ≤ oneStepLeaderValue G v s fs}

@[simp]
lemma mem_oneStepLeaderBestResponse {s : S} {v : ValueFn S × ValueFn S} {fs : PMF A} :
    fs ∈ oneStepLeaderBestResponse G s v ↔
      ∀ fs' : PMF A, oneStepLeaderValue G v s fs' ≤ oneStepLeaderValue G v s fs :=
  (Iff.rfl)

/-- One-step Stackelberg dynamic programming operator $T : \mathcal{F}_{\mathcal{S}} \times
\mathcal{F}_{\mathcal{S}} \to \mathcal{F}_{\mathcal{S}} \times \mathcal{F}_{\mathcal{S}}$:
$(Tv)_i(s) = r_i(s, R_A(s, v), R_B(s, R_A(s, v), v_B)) +
\gamma_i \mathbb{E}_{s'}[v_i(s')]$ for $i \in \{A, B\}$. -/
def bucareyOp (RA : S → ValueFn S × ValueFn S → PMF A)
    (v : ValueFn S × ValueFn S) : ValueFn S × ValueFn S :=
  (fun s ↦ oneStepQValueA G s (RA s v) (oneStepFollowerBR G s (RA s v) v.2) v.1,
   fun s ↦ oneStepQValueB G s (RA s v) (oneStepFollowerBR G s (RA s v) v.2) v.2)

lemma bucareyOp_def (RA : S → ValueFn S × ValueFn S → PMF A)
    (v : ValueFn S × ValueFn S) :
    bucareyOp G RA v =
      (fun s ↦ oneStepQValueA G s (RA s v) (oneStepFollowerBR G s (RA s v) v.2) v.1,
       fun s ↦ oneStepQValueB G s (RA s v) (oneStepFollowerBR G s (RA s v) v.2) v.2) := (rfl)

@[simp]
lemma bucareyOp_fst (RA : S → ValueFn S × ValueFn S → PMF A)
    (v : ValueFn S × ValueFn S) (s : S) :
    (bucareyOp G RA v).1 s =
      oneStepQValueA G s (RA s v) (oneStepFollowerBR G s (RA s v) v.2) v.1 := (rfl)

@[simp]
lemma bucareyOp_snd (RA : S → ValueFn S × ValueFn S → PMF A)
    (v : ValueFn S × ValueFn S) (s : S) :
    (bucareyOp G RA v).2 s =
      oneStepQValueB G s (RA s v) (oneStepFollowerBR G s (RA s v) v.2) v.2 := (rfl)

/-- Supremum identity for `(Tv)_A(s)` (Appendix A, line 1142): whenever $R_A(s, v) \in
\argmax_{f_s \in \Delta(\mathcal{A})} q_A(s, f_s, R_B(s, f_s, v_B))$, `(bucareyOp G RA v).1 s`
equals $\sup_{f_s \in \Delta(\mathcal{A})} q_A(s, f_s, R_B(s, f_s, v_B))$. -/
lemma bucareyOp_fst_eq_sSup {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} {s : S}
    (hRA : RA s v ∈ oneStepLeaderBestResponse G s v) :
    (bucareyOp G RA v).1 s = sSup (Set.range (oneStepLeaderValue G v s)) := by
  rw [bucareyOp_fst, ← oneStepLeaderValue_def]
  refine le_antisymm (le_csSup (bddAbove_oneStepLeaderValue G v s) ⟨RA s v, rfl⟩) ?_
  refine csSup_le ⟨oneStepLeaderValue G v s (RA s v), ⟨RA s v, rfl⟩⟩ ?_
  rintro y ⟨fs, rfl⟩
  exact (mem_oneStepLeaderBestResponse G).mp hRA fs

/-- Fixed-point equilibrium (FPE) condition for `bucareyOp` (Section 5): $(TV)_i(s) = V_i(s)$
for $i \in \{A, B\}$ and $s \in \mathcal{S}$, with $R_A(s, V) \in \argmax_{f_s} q_A(s, f_s,
R_B(s, f_s, V_B))$. -/
def IsBucareyFPE (RA : S → ValueFn S × ValueFn S → PMF A)
    (v : ValueFn S × ValueFn S) : Prop :=
  (∀ s : S, RA s v ∈ oneStepLeaderBestResponse G s v) ∧ bucareyOp G RA v = v

lemma isBucareyFPE_def (RA : S → ValueFn S × ValueFn S → PMF A)
    (v : ValueFn S × ValueFn S) :
    IsBucareyFPE G RA v =
      ((∀ s : S, RA s v ∈ oneStepLeaderBestResponse G s v) ∧ bucareyOp G RA v = v) := (rfl)

@[simp]
lemma isBucareyFPE_iff {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} :
    IsBucareyFPE G RA v ↔
      (∀ s : S, RA s v ∈ oneStepLeaderBestResponse G s v) ∧ bucareyOp G RA v = v := (Iff.rfl)

end NonemptyFollowerActions

end BucareyDefs

/-! ### Fixed-Point Characterization Theorem -/

section BucareyTheorem

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Leader part of `\label{thrm:thrm_Bucarey}` and `\label{eq:Bucarey_FPE_value_A}`:
if $(TV)_A = V_A$ and $\bar{f}(s) \in R_A(s, V)$, then $V_A(s) =
\max_{f \in \mathcal{W}_A} V_A^{f R_B(f, V_B)}(s)$, attained at $\bar{f}$. -/
theorem bucarey_fpe_leader_value_eq {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} (hfpe : IsBucareyFPE G RA v) :
    (∀ (f : LeaderPolicy S A) (s : S),
      leaderValue G f (detFollowerPolicy (oneStepFollowerBRPolicy G f v.2)) s ≤ v.1 s) ∧
      leaderValue G (fun s ↦ RA s v)
        (detFollowerPolicy (oneStepFollowerBRPolicy G (fun s ↦ RA s v) v.2)) = v.1 := by
  obtain ⟨hRA, hfix⟩ := (isBucareyFPE_iff G).mp hfpe
  have hfixA : ∀ s : S, oneStepLeaderValue G v s (RA s v) = v.1 s := fun s ↦ by
    have h := congr_fun (congr_arg Prod.fst hfix) s
    rwa [bucareyOp_fst, ← oneStepLeaderValue_def] at h
  refine ⟨fun f s ↦ ?_, ?_⟩
  · have hsub : policyBellmanOp (fun s' b ↦ marginalTrans G s' (f s') b)
        (fun s' b ↦ marginalRewardA G s' (f s') b) G.γA
        (oneStepFollowerBRPolicy G f v.2) v.1 ≤ v.1 := by
      intro s'
      rw [policyBellmanOp_apply, bellmanActionVal_def, oneStepFollowerBRPolicy_apply,
        ← oneStepQValueA_def, ← oneStepLeaderValue_def, ← hfixA s']
      exact (mem_oneStepLeaderBestResponse G).mp (hRA s') (f s')
    rw [leaderValue_detFollower]
    exact policyValue_le_of_policyBellmanOp_le _ _ G.hγA₀ G.hγA₁ _ hsub s
  · symm
    rw [leaderValue_detFollower]
    refine policyValue_unique _ _ G.hγA₀ G.hγA₁ _ ?_
    ext s
    rw [policyBellmanOp_apply, bellmanActionVal_def, oneStepFollowerBRPolicy_apply,
      ← oneStepQValueA_def, ← oneStepLeaderValue_def]
    exact hfixA s

/-- Follower part of `\label{thrm:thrm_Bucarey}` and `\label{eq:Bucarey_FPE_value_B}`:
if $V$ is a fixed point of $T$ with $\bar{f}(s) = R_A(s, V)$ and $\bar{g}(s) =
R_B(s, \bar{f}(s), V_B)$, then $V_B = V_B^*(\bar{f})$, $V_B(s) = \max_{g \in \mathcal{W}_B}
V_B^{\bar{f} g}(s) = V_B^{\bar{f} \bar{g}}(s)$, and $\bar{g} = R_B^*(\bar{f})$. -/
theorem bucarey_fpe_follower_value_eq {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} (hfpe : IsBucareyFPE G RA v) :
    (∀ (g : FollowerPolicy S B) (s : S),
      followerValue G (fun s' ↦ RA s' v) g s ≤ v.2 s) ∧
      followerValue G (fun s' ↦ RA s' v)
        (detFollowerPolicy (oneStepFollowerBRPolicy G (fun s' ↦ RA s' v) v.2)) = v.2 ∧
      oneStepFollowerBRPolicy G (fun s' ↦ RA s' v) v.2 =
        bestResponse G (fun s' ↦ RA s' v) ∧
      oneStepFollowerBRPolicy G (fun s' ↦ RA s' v) v.2 ∈
        bestResponseSet G (fun s' ↦ RA s' v) := by
  obtain ⟨_, hfix⟩ := (isBucareyFPE_iff G).mp hfpe
  let fBar : LeaderPolicy S A := fun s ↦ RA s v
  let gBar : DetFollowerPolicy S B := oneStepFollowerBRPolicy G fBar v.2
  have hfixB : ∀ s : S, oneStepQValueB G s (fBar s) (gBar s) v.2 = v.2 s := fun s ↦ by
    have h := congr_fun (congr_arg Prod.snd hfix) s
    rwa [bucareyOp_snd] at h
  have hgreedy : IsGreedyPolicy (fun s b ↦ marginalTrans G s (fBar s) b)
      (fun s b ↦ marginalRewardB G s (fBar s) b) G.γB v.2 gBar := by
    rw [isGreedyPolicy_iff_forall]
    intro s b
    simp_rw [bellmanActionVal_def, ← oneStepQValueB_def]
    exact oneStepQValueB_le_oneStepFollowerBR G s (fBar s) v.2 b
  have hopt : optBellmanOp (fun s b ↦ marginalTrans G s (fBar s) b)
      (fun s b ↦ marginalRewardB G s (fBar s) b) G.γB v.2 = v.2 := by
    rw [← isGreedyPolicy_iff.mp hgreedy]
    ext s
    rw [policyBellmanOp_apply, bellmanActionVal_def, ← oneStepQValueB_def]
    exact hfixB s
  have hvB_eq_opt : v.2 = followerOptValue G fBar :=
    followerOptValue_unique G fBar hopt
  have hgBar_eq_br : gBar = bestResponse G fBar := by
    dsimp only [gBar]
    rw [hvB_eq_opt]
    exact oneStepFollowerBRPolicy_followerOptValue_eq G fBar
  have hgBar_val : followerValue G fBar (detFollowerPolicy gBar) = v.2 := by
    rw [hgBar_eq_br, bestResponse_attains_followerOptValue, ← hvB_eq_opt]
  have hgBar_mem : gBar ∈ bestResponseSet G fBar := by
    rw [hgBar_eq_br]
    exact bestResponse_mem G fBar
  refine ⟨fun g s ↦ ?_, hgBar_val, hgBar_eq_br, hgBar_mem⟩
  exact (followerValue_le_followerOptValue G fBar g s).trans_eq (congr_fun hvB_eq_opt.symm s)

/-- Complete statement of `\label{thrm:thrm_Bucarey}`
(`\label{eq:Bucarey_FPE_value_B}`–`\label{eq:Bucarey_FPE_value_A}`):
if $V = (V_A, V_B)$ satisfies $(TV)_i = V_i$ for $i \in \{A, B\}$, then for every
$s \in \mathcal{S}$, $V_A(s) = \max_{f \in \mathcal{W}_A} V_A^{f R_B(f, V_B)}(s)$
and $V_B(s) = \max_{g \in \mathcal{W}_B} V_B^{R_A(V) g}(s)$. -/
theorem bucarey_fpe_characterization {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} (hfpe : IsBucareyFPE G RA v) :
    (∀ s : S, IsGreatest
      (Set.range fun f : LeaderPolicy S A ↦
        leaderValue G f (detFollowerPolicy (oneStepFollowerBRPolicy G f v.2)) s) (v.1 s)) ∧
    (∀ s : S, IsGreatest
      (Set.range fun g : FollowerPolicy S B ↦
        followerValue G (fun s' ↦ RA s' v) g s) (v.2 s)) := by
  obtain ⟨hA_le, hA_att⟩ := bucarey_fpe_leader_value_eq G hfpe
  obtain ⟨hB_le, hB_att, _, _⟩ := bucarey_fpe_follower_value_eq G hfpe
  refine ⟨fun s ↦ ⟨⟨fun s' ↦ RA s' v, congr_fun hA_att s⟩, ?_⟩,
    fun s ↦ ⟨⟨detFollowerPolicy (oneStepFollowerBRPolicy G (fun s' ↦ RA s' v) v.2),
      congr_fun hB_att s⟩, ?_⟩⟩
  · rintro y ⟨f, rfl⟩
    exact hA_le f s
  · rintro y ⟨g, rfl⟩
    exact hB_le g s

/-- FPE leader value equals leader value under best-response follower `leaderBestResponseValue`:
$V_A^{\bar{f}\dag} = V_A$. -/
theorem bucarey_fpe_leaderBestResponseValue_eq
    {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} (hfpe : IsBucareyFPE G RA v) :
    leaderBestResponseValue G (fun s' ↦ RA s' v) = v.1 := by
  obtain ⟨_, hA_att⟩ := bucarey_fpe_leader_value_eq G hfpe
  obtain ⟨_, _, hg_eq, _⟩ := bucarey_fpe_follower_value_eq G hfpe
  rw [leaderBestResponseValue_def, ← hg_eq, hA_att]

/-! ### Sufficient Conditions for FPE-SSE Coincidence (Section 5, lines 690–693) -/

/-- When the follower is myopic ($\gamma_B = 0$), the one-step follower response $R_B(f, v_B)$
coincides with the true best response $R_B^*(f)$ for every $f \in \mathcal{W}_A$ and every $v_B$,
so every Bucarey FPE policy is an SSE policy (`IsSSEPolicy`). -/
theorem bucarey_fpe_isSSEPolicy_of_myopic_follower [Nonempty A] (hγB : G.γB = 0)
    {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} (hfpe : IsBucareyFPE G RA v) :
    IsSSEPolicy G (fun s' ↦ RA s' v) := by
  have hbr_eq : ∀ f : LeaderPolicy S A, oneStepFollowerBRPolicy G f v.2 = bestResponse G f := by
    intro f
    ext s
    rw [oneStepFollowerBRPolicy_apply, bestResponse_apply, oneStepFollowerBR_def,
      bestResponseAction_def]
    congr 1
    refine Subtype.ext ?_
    ext b
    simp only [mem_oneStepFollowerBestResponse, mem_bestResponseActions,
      followerBestResponseQVal_apply, oneStepQValueB_def, hγB, zero_mul, add_zero]
  rw [isSSEPolicy_iff_forall_le]
  intro f s
  rw [bucarey_fpe_leaderBestResponseValue_eq G hfpe, leaderBestResponseValue_def, ← hbr_eq f]
  exact (bucarey_fpe_leader_value_eq G hfpe).1 f s

/-- When the transition kernel $\hat{p}$ does not depend on the follower's action $b$, the
one-step follower response $R_B(f, v_B)$ coincides with $R_B^*(f)$ for every $f \in \mathcal{W}_A$
and every $v_B$, so every Bucarey FPE policy is an SSE policy (`IsSSEPolicy`, Section 5,
line 692). -/
theorem bucarey_fpe_isSSEPolicy_of_follower_indep_trans [Nonempty A]
    (hindep : ∀ (s : S) (a : A) (b₁ b₂ : B), G.p s a b₁ = G.p s a b₂)
    {RA : S → ValueFn S × ValueFn S → PMF A}
    {v : ValueFn S × ValueFn S} (hfpe : IsBucareyFPE G RA v) :
    IsSSEPolicy G (fun s' ↦ RA s' v) := by
  have hmtrans : ∀ (s : S) (fs : PMF A) (b₁ b₂ : B),
      marginalTrans G s fs b₁ = marginalTrans G s fs b₂ := by
    intro s fs b₁ b₂
    rw [marginalTrans_def, marginalTrans_def]
    congr 1
    funext a
    exact hindep s a b₁ b₂
  have hbr_eq : ∀ f : LeaderPolicy S A, oneStepFollowerBRPolicy G f v.2 = bestResponse G f := by
    intro f
    ext s
    rw [oneStepFollowerBRPolicy_apply, bestResponse_apply, oneStepFollowerBR_def,
      bestResponseAction_def]
    congr 1
    refine Subtype.ext ?_
    ext b
    simp only [mem_oneStepFollowerBestResponse, mem_bestResponseActions,
      followerBestResponseQVal_apply, oneStepQValueB_def]
    refine forall_congr' fun b' ↦ ?_
    rw [hmtrans s (f s) b' b]
    constructor <;> intro h <;> linarith
  rw [isSSEPolicy_iff_forall_le]
  intro f s
  rw [bucarey_fpe_leaderBestResponseValue_eq G hfpe, leaderBestResponseValue_def, ← hbr_eq f]
  exact (bucarey_fpe_leader_value_eq G hfpe).1 f s

end BucareyTheorem

end Papers.arxiv_2405_06689

end

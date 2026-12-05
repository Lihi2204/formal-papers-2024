module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2409_04351.Model

/-!
# Finite-Window Belief Reduction and Approximate Belief MDP

Formalizes the finite-window information variables $I_n^N = (y_{n-N}, \dots, y_n, u_{n-N}, \dots,
u_{n-1})$, the extended state space $\hat{\mathcal{Z}} = \mathcal{Z} \times \mathbb{Y}^{N+1}
\times \mathbb{U}^N$, the recursive Bayesian window belief map $\psi(z^-, I^N)$, and the
approximate finite-window MDP with fixed reference predictor $z^* \in \mathcal{P}(\mathbb{X})$
together with its Bellman fixed-point value functions $J_\beta^N$, $\tilde{J}_\beta^N$, $J_\beta^*$,
and stationary finite-window optimal policy $\tilde{\phi}^N$.

## Main declarations

- `Papers.arxiv_2409_04351.InfoWindow`, `Papers.arxiv_2409_04351.ExtWindowState`:
  finite-window information tuple $I_n^N$ and extended state $\hat{z}_n = (z_{n-N}^-, I_n^N)$.
- `Papers.arxiv_2409_04351.shiftInfoWindow`, `Papers.arxiv_2409_04351.oldestAction`,
  `Papers.arxiv_2409_04351.windowBelief`, `Papers.arxiv_2409_04351.windowBelief_shift`:
  window shift and exact recursive Bayesian filter consistency identity.
- `Papers.arxiv_2409_04351.approxWindowCost`, `Papers.arxiv_2409_04351.approxWindowObsProb`,
  `Papers.arxiv_2409_04351.approxBellmanOp`, `Papers.arxiv_2409_04351.approxOptimalValue`,
  `Papers.arxiv_2409_04351.approxOptimalPolicy`, `Papers.arxiv_2409_04351.extApproxValue`,
  `Papers.arxiv_2409_04351.extApproxPolicy`: approximate finite-window Bellman operator, optimal
  value function, greedy policy, and extensions to $\hat{\mathcal{Z}}$.
- `Papers.arxiv_2409_04351.optimalBeliefValue`, `Papers.arxiv_2409_04351.extOptimalValue`,
  `Papers.arxiv_2409_04351.extWindowPolicyValue`: true belief optimal value function $J_\beta^*$
  and value of the extended finite-window policy $\tilde{\phi}^N$.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Equations `\label{zhat}`–`\label{Z_set}` (`L428–491`): `InfoWindow`, `ExtWindowState`,
  `windowBelief`, `approxWindowCost`, `approxWindowObsProb`.
- Equations `L504`–`\label{optimalfinite}` (`L504–519`): `approxBellmanOp`,
  `approxOptimalValue`, `approxOptimalPolicy`, `extApproxValue`, `extApproxPolicy`.
- Equation `L684` and `L749`: `optimalBeliefValue`, `extOptimalValue`, `extWindowPolicyValue`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2409_04351

/-! ### Finite-Window Information Tuples and Recursive Bayesian Posterior -/

/-- Finite-window information tuple $I_n^N = (y_{n-N}, \dots, y_n, u_{n-N}, \dots, u_{n-1}) \in
\mathbb{Y}^{N+1} \times \mathbb{U}^N$ ordered chronologically from index `0` (oldest) to index `N`
(newest observation) and index `N - 1` (newest past action). -/
abbrev InfoWindow (Y U : Type*) (N : ℕ) := (Fin (N + 1) → Y) × (Fin N → U)

/-- Extended state space $\hat{\mathcal{Z}} = \mathcal{Z} \times \mathbb{Y}^{N+1} \times
\mathbb{U}^N$ pairing the predictor belief $z_{n-N}^-$ with the window $I_n^N$. -/
abbrev ExtWindowState (X Y U : Type*) [MeasurableSpace X] (N : ℕ) :=
  BeliefSpace X × InfoWindow Y U N

/-- Sliding-window shift appending action `u` and observation `y'` at the right end of `I`. -/
def shiftInfoWindow {Y U : Type*} {N : ℕ} (I : InfoWindow Y U N) (u : U) (y' : Y) :
    InfoWindow Y U N :=
  (fun i : Fin (N + 1) ↦
      if h : i.val < N then I.1 ⟨i.val + 1, Nat.succ_lt_succ h⟩ else y',
   fun j : Fin N ↦
      if h : j.val + 1 < N then I.2 ⟨j.val + 1, h⟩ else u)

/-- Oldest action exiting the window upon shifting by `u`: equals `I.2 ⟨0, _⟩` when `0 < N`, and
equals `u` when `N = 0`. -/
def oldestAction {Y U : Type*} {N : ℕ} (I : InfoWindow Y U N) (u : U) : U :=
  if h : 0 < N then I.2 ⟨0, h⟩ else u

/-- Truncation of an `(N + 1)`-step window to its first `N` steps `(y_{n-N-1}, ..., y_{n-1};
u_{n-N-1}, ..., u_{n-2})`. -/
def initInfoWindow {Y U : Type*} {N : ℕ} (I : InfoWindow Y U (N + 1)) : InfoWindow Y U N :=
  (fun i : Fin (N + 1) ↦ I.1 i.castSucc, fun j : Fin N ↦ I.2 j.castSucc)

@[simp] lemma initInfoWindow_obs_zero {Y U : Type*} {N : ℕ} (I : InfoWindow Y U (N + 1)) :
    (initInfoWindow I).1 0 = I.1 0 := rfl

lemma oldestAction_initInfoWindow {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U (N + 1)) (u : U) :
    oldestAction (initInfoWindow I) (I.2 (Fin.last N)) = oldestAction I u := by
  unfold oldestAction initInfoWindow
  by_cases hN : 0 < N
  · simp [hN]
  · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    simp

lemma initInfoWindow_shiftInfoWindow {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U (N + 1)) (u : U) (y' : Y) :
    initInfoWindow (shiftInfoWindow I u y') =
      shiftInfoWindow (initInfoWindow I) (I.2 (Fin.last N)) (I.1 (Fin.last (N + 1))) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · dsimp [initInfoWindow, shiftInfoWindow]
    have hi_lt : i.val < N + 1 := i.isLt
    by_cases hi : i.val < N
    · have hi' : i.val < N + 1 := Nat.lt_succ_of_lt hi
      simp [hi, hi']
    · simp only [hi, ↓reduceDIte, hi_lt, Fin.last]
      exact congrArg I.1 (Fin.ext (by dsimp; omega))
  · dsimp [initInfoWindow, shiftInfoWindow]
    have hj_lt : j.val < N := j.isLt
    by_cases hj : j.val + 1 < N
    · have hj' : j.val + 1 < N + 1 := Nat.lt_succ_of_lt hj
      simp [hj, hj']
    · have hj' : j.val + 1 < N + 1 := by omega
      simp only [hj, ↓reduceDIte, hj', Fin.last]
      exact congrArg I.2 (Fin.ext (by dsimp; omega))

@[simp] lemma shiftInfoWindow_obs_last {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) :
    (shiftInfoWindow I u y').1 (Fin.last N) = y' := by
  dsimp [shiftInfoWindow, Fin.last]
  simp

@[simp] lemma shiftInfoWindow_act_last {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U (N + 1)) (u : U) (y' : Y) :
    (shiftInfoWindow I u y').2 (Fin.last N) = u := by
  dsimp [shiftInfoWindow, Fin.last]
  simp

section WindowBelief

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
variable [MeasurableSingletonClass Y]

/-- Recursive Bayesian belief map $\psi(z^-, I^N) = \mathbb{P}^{z^-}(X_n \in \cdot \mid
y_{n-N}, \dots, y_n, u_{n-N}, \dots, u_{n-1})$ mapping an extended window state $(z^-, I^N)$
to the true posterior belief in $\mathcal{P}(\mathbb{X})$. -/
noncomputable def windowBelief (m : POMDPModel X Y U) :
    {N : ℕ} → BeliefSpace X → InfoWindow Y U N → BeliefSpace X
  | 0, zMinus, I => bayesFilter0 m zMinus (I.1 0)
  | _ + 1, zMinus, I =>
      bayesFilter m (windowBelief m zMinus (initInfoWindow I))
        (I.2 (Fin.last _)) (I.1 (Fin.last _))

@[simp] lemma windowBelief_zero (m : POMDPModel X Y U)
    (zMinus : BeliefSpace X) (I : InfoWindow Y U 0) :
    windowBelief m zMinus I = bayesFilter0 m zMinus (I.1 0) := rfl

@[simp] lemma windowBelief_succ (m : POMDPModel X Y U) {N : ℕ}
    (zMinus : BeliefSpace X) (I : InfoWindow Y U (N + 1)) :
    windowBelief m zMinus I =
      bayesFilter m (windowBelief m zMinus (initInfoWindow I))
        (I.2 (Fin.last N)) (I.1 (Fin.last (N + 1))) := rfl

/-- Exact recursive Bayes consistency under a sliding window transition:
advancing the predictor $z^-$ by one step via `predictorUpdate` and shifting the window $I$ by
$(u, y')$ yields the exact Bayesian filter update `bayesFilter m (windowBelief m zMinus I) u y'`. -/
theorem windowBelief_shift (m : POMDPModel X Y U) :
    ∀ (N : ℕ) (zMinus : BeliefSpace X) (I : InfoWindow Y U N) (u : U) (y' : Y),
      windowBelief m (predictorUpdate m zMinus (I.1 0) (oldestAction I u))
          (shiftInfoWindow I u y') =
        bayesFilter m (windowBelief m zMinus I) u y'
  | 0, zMinus, I, u, y' => by
      simp only [windowBelief_zero, oldestAction, Nat.not_lt_zero, ↓reduceDIte]
      exact bayesFilter0_predictorUpdate_eq_bayesFilter m zMinus (I.1 0) y' u
  | N + 1, zMinus, I, u, y' => by
      rw [windowBelief_succ, initInfoWindow_shiftInfoWindow, shiftInfoWindow_obs_last,
        shiftInfoWindow_act_last, ← initInfoWindow_obs_zero I,
        ← oldestAction_initInfoWindow I u,
        windowBelief_shift m N zMinus (initInfoWindow I) (I.2 (Fin.last N))
          (I.1 (Fin.last (N + 1))),
        ← windowBelief_succ]

/-- Approximate finite-window one-stage cost $\hat{c}(z^*, I, u) = \tilde{c}(\psi(z^*, I), u)$
evaluated using the fixed reference predictor $z^* \in \mathcal{P}(\mathbb{X})$. -/
noncomputable def approxWindowCost (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) (u : U) : ℝ :=
  beliefCost m (windowBelief m zStar I) u

/-- Approximate finite-window observation transition probability
$P^{z^*}(y' \mid I, u) = P(\{y'\} \mid \psi(z^*, I), u)$. -/
noncomputable def approxWindowObsProb (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) (u : U) (y' : Y) : ℝ :=
  obsProb m (windowBelief m zStar I) u y'

lemma approxWindowObsProb_nonneg (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) (u : U) (y' : Y) :
    0 ≤ approxWindowObsProb m zStar I u y' :=
  obsProb_nonneg m (windowBelief m zStar I) u y'

lemma sum_approxWindowObsProb [Fintype Y] (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) (u : U) :
    ∑ y' : Y, approxWindowObsProb m zStar I u y' = 1 :=
  sum_obsProb m (windowBelief m zStar I) u

end WindowBelief

/-! ### Approximate Finite-Window MDP and True Belief Value Function -/

/-- Discrete-topology wrapper around `BeliefSpace X` with zero competing topology so
`DiscreteBelief X →ᵇ ℝ` is the Banach space of all bounded real-valued functions on
$\mathcal{P}(\mathbb{X})$. -/
@[ext] structure DiscreteBelief (X : Type*) [MeasurableSpace X] where
  /-- Underlying probability measure in $\mathcal{P}(\mathbb{X})$. -/
  val : BeliefSpace X

instance instDiscreteBeliefTop {X : Type*} [MeasurableSpace X] :
    TopologicalSpace (DiscreteBelief X) := ⊥

instance instDiscreteBeliefDisc {X : Type*} [MeasurableSpace X] :
    DiscreteTopology (DiscreteBelief X) := ⟨rfl⟩

/-- Discrete-topology wrapper around `ExtWindowState X Y U N` with zero competing topology so
`DiscreteExtWindow X Y U N →ᵇ ℝ` models all bounded real-valued functions on
$\hat{\mathcal{Z}}$. -/
@[ext] structure DiscreteExtWindow (X Y U : Type*) [MeasurableSpace X] (N : ℕ) where
  /-- Underlying extended window state $(z^-, I^N)$. -/
  val : ExtWindowState X Y U N

instance instDiscreteExtWindowTop {X Y U : Type*} [MeasurableSpace X] {N : ℕ} :
    TopologicalSpace (DiscreteExtWindow X Y U N) := ⊥

instance instDiscreteExtWindowDisc {X Y U : Type*} [MeasurableSpace X] {N : ℕ} :
    DiscreteTopology (DiscreteExtWindow X Y U N) := ⟨rfl⟩

section ApproxBellman

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
variable [Fintype Y] [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]

/-- Bellman optimality operator $T^N$ for the finite-window approximate MDP on
`InfoWindow Y U N → ℝ`. -/
noncomputable def approxBellmanOp (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) {N : ℕ} (V : InfoWindow Y U N → ℝ) (I : InfoWindow Y U N) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun u ↦
    approxWindowCost m zStar I u +
      β * ∑ y' : Y, V (shiftInfoWindow I u y') * approxWindowObsProb m zStar I u y'

private lemma inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.inf' hs f - s.inf' hs g| ≤ s.sup' hs fun i ↦ |f i - g i| := by
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    suffices h : s.inf' hs g - (s.sup' hs fun i ↦ |f i - g i|) ≤ s.inf' hs f by linarith
    refine Finset.le_inf' hs f fun i hi ↦ ?_
    have hgi : s.inf' hs g ≤ g i := Finset.inf'_le g hi
    have hdiff : g i - f i ≤ s.sup' hs fun j ↦ |f j - g j| :=
      (le_abs_self (g i - f i)).trans
        (by simpa only [abs_sub_comm] using Finset.le_sup' (fun j ↦ |f j - g j|) hi)
    linarith
  · rw [sub_le_iff_le_add]
    suffices h : s.inf' hs f - (s.sup' hs fun i ↦ |f i - g i|) ≤ s.inf' hs g by linarith
    refine Finset.le_inf' hs g fun i hi ↦ ?_
    have hfi : s.inf' hs f ≤ f i := Finset.inf'_le f hi
    have hdiff : f i - g i ≤ s.sup' hs fun j ↦ |f j - g j| :=
      (le_abs_self (f i - g i)).trans (Finset.le_sup' (fun j ↦ |f j - g j|) hi)
    linarith

/-- Contraction property of `approxBellmanOp` with Lipschitz constant $\beta \in [0, 1)$. -/
theorem contractingWith_approxBellmanOp (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) :
    ContractingWith ⟨β, hβ₀⟩ (approxBellmanOp m zStar β (N := N)) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (approxBellmanOp m zStar β V) (approxBellmanOp m zStar β W) ≤ β * dist V W
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]
  intro I
  rw [Real.dist_eq]
  calc
    |approxBellmanOp m zStar β V I - approxBellmanOp m zStar β W I|
        ≤ Finset.univ.sup' Finset.univ_nonempty fun u ↦
            |(approxWindowCost m zStar I u +
                β * ∑ y' : Y, V (shiftInfoWindow I u y') * approxWindowObsProb m zStar I u y') -
              (approxWindowCost m zStar I u +
                β * ∑ y' : Y, W (shiftInfoWindow I u y') * approxWindowObsProb m zStar I u y')| :=
          inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _
    _ ≤ β * dist V W := by
          refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
          rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
          refine mul_le_mul_of_nonneg_left ?_ hβ₀
          calc
            |∑ y' : Y, V (shiftInfoWindow I u y') * approxWindowObsProb m zStar I u y' -
                ∑ y' : Y, W (shiftInfoWindow I u y') * approxWindowObsProb m zStar I u y'|
                = |∑ y' : Y, (V (shiftInfoWindow I u y') - W (shiftInfoWindow I u y')) *
                    approxWindowObsProb m zStar I u y'| := by
                  rw [← Finset.sum_sub_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun y' _ ↦ by ring
            _ ≤ ∑ y' : Y, |(V (shiftInfoWindow I u y') - W (shiftInfoWindow I u y')) *
                  approxWindowObsProb m zStar I u y'| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ y' : Y, dist V W * approxWindowObsProb m zStar I u y' := by
                  refine Finset.sum_le_sum fun y' _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (approxWindowObsProb_nonneg m zStar I u y')]
                  refine mul_le_mul_of_nonneg_right ?_ (approxWindowObsProb_nonneg m zStar I u y')
                  rw [← Real.dist_eq]
                  exact dist_le_pi_dist V W (shiftInfoWindow I u y')
            _ = dist V W * ∑ y' : Y, approxWindowObsProb m zStar I u y' :=
                  (Finset.mul_sum _ _ _).symm
            _ = dist V W := by rw [sum_approxWindowObsProb, mul_one]

/-- Optimal discounted value function $J_\beta^N : \mathbb{Y}^{N+1} \times \mathbb{U}^N \to
\mathbb{R}$ of the approximate finite-window MDP, obtained as the unique Banach fixed point of
`approxBellmanOp`. -/
noncomputable def approxOptimalValue (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) (N : ℕ) : InfoWindow Y U N → ℝ :=
  if h : 0 ≤ β ∧ β < 1 then
    ContractingWith.fixedPoint (approxBellmanOp m zStar β (N := N))
      (contractingWith_approxBellmanOp m zStar h.1 h.2 N)
  else 0

theorem approxOptimalValue_fixedPt (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) :
    approxBellmanOp m zStar β (approxOptimalValue m zStar β N) =
      approxOptimalValue m zStar β N := by
  have h : 0 ≤ β ∧ β < 1 := ⟨hβ₀, hβ₁⟩
  simp only [approxOptimalValue, h, and_self, ↓reduceDIte]
  exact ContractingWith.fixedPoint_isFixedPt
    (contractingWith_approxBellmanOp m zStar hβ₀ hβ₁ N)

theorem abs_approxOptimalValue_le (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (N : ℕ) (I : InfoWindow Y U N) :
    |approxOptimalValue m zStar β N I| ≤ C / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set V := approxOptimalValue m zStar β N
  have hfp := approxOptimalValue_fixedPt m zStar hβ₀ hβ₁ N
  have hne : (Finset.univ : Finset (InfoWindow Y U N)).Nonempty :=
    ⟨I, Finset.mem_univ I⟩
  set M : ℝ := Finset.univ.sup' hne fun J ↦ |V J|
  have hleM : ∀ J, |V J| ≤ M := fun J ↦ Finset.le_sup' (fun J ↦ |V J|) (Finset.mem_univ J)
  have hM_bound : M ≤ C + β * M := by
    refine Finset.sup'_le hne _ fun J _ ↦ ?_
    change |approxOptimalValue m zStar β N J| ≤ C + β * M
    rw [← congrFun hfp J]
    have hsub := inf'_sub_inf'_le Finset.univ Finset.univ_nonempty
      (fun u ↦ approxWindowCost m zStar J u +
        β * ∑ y' : Y, V (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y')
      (fun _ ↦ 0)
    have hzero : (Finset.univ.inf' Finset.univ_nonempty fun _ : U ↦ (0 : ℝ)) = 0 :=
      Finset.inf'_const Finset.univ_nonempty 0
    rw [hzero, sub_zero] at hsub
    refine hsub.trans (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
    rw [sub_zero]
    calc
      |approxWindowCost m zStar J u +
          β * ∑ y' : Y, V (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y'|
          ≤ |approxWindowCost m zStar J u| +
              |β * ∑ y' : Y, V (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y'| :=
            abs_add_le _ _
      _ ≤ C + β * M := by
            refine add_le_add (abs_beliefCost_le m _ u fun x ↦ hbound x u) ?_
            rw [abs_mul, abs_of_nonneg hβ₀]
            refine mul_le_mul_of_nonneg_left ?_ hβ₀
            calc
              |∑ y' : Y, V (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y'|
                  ≤ ∑ y' : Y, |V (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y'| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ y' : Y, M * approxWindowObsProb m zStar J u y' := by
                    refine Finset.sum_le_sum fun y' _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg (approxWindowObsProb_nonneg m zStar J u y')]
                    exact mul_le_mul_of_nonneg_right (hleM _)
                      (approxWindowObsProb_nonneg m zStar J u y')
              _ = M * ∑ y' : Y, approxWindowObsProb m zStar J u y' :=
                    (Finset.mul_sum _ _ _).symm
              _ = M := by rw [sum_approxWindowObsProb, mul_one]
  exact (hleM I).trans ((le_div_iff₀ h1β).mpr (by linarith))

/-- Optimal stationary policy $\phi^N : \mathbb{Y}^{N+1} \times \mathbb{U}^N \to \mathbb{U}$
selecting a greedy minimizer in the approximate finite-window Bellman equation. -/
noncomputable def approxOptimalPolicy (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) (N : ℕ) (I : InfoWindow Y U N) : U :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun u : U ↦
    approxWindowCost m zStar I u +
      β * ∑ y' : Y, approxOptimalValue m zStar β N (shiftInfoWindow I u y') *
        approxWindowObsProb m zStar I u y') Finset.univ_nonempty)

theorem approxOptimalValue_eq_policy (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) (I : InfoWindow Y U N) :
    approxOptimalValue m zStar β N I =
      approxWindowCost m zStar I (approxOptimalPolicy m zStar β N I) +
        β * ∑ y' : Y,
          approxOptimalValue m zStar β N
            (shiftInfoWindow I (approxOptimalPolicy m zStar β N I) y') *
            approxWindowObsProb m zStar I (approxOptimalPolicy m zStar β N I) y' := by
  have hspec := (Classical.choose_spec (Finset.exists_min_image Finset.univ (fun u : U ↦
    approxWindowCost m zStar I u +
      β * ∑ y' : Y, approxOptimalValue m zStar β N (shiftInfoWindow I u y') *
        approxWindowObsProb m zStar I u y') Finset.univ_nonempty)).2
  have hfp := congrFun (approxOptimalValue_fixedPt m zStar hβ₀ hβ₁ N) I
  rw [← hfp]
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le _ (Finset.mem_univ _)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun u hu ↦ hspec u hu

/-- Extended approximate value function $\tilde{J}_\beta^N(\hat{z}) = J_\beta^N(I)$ on
$\hat{\mathcal{Z}}$. -/
noncomputable def extApproxValue (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) {N : ℕ} (zHat : ExtWindowState X Y U N) : ℝ :=
  approxOptimalValue m zStar β N zHat.2

/-- Extended finite-window stationary policy $\tilde{\phi}^N(\hat{z}) = \phi^N(I)$ on
$\hat{\mathcal{Z}}$. -/
noncomputable def extApproxPolicy (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) {N : ℕ} (zHat : ExtWindowState X Y U N) : U :=
  approxOptimalPolicy m zStar β N zHat.2

/-! ### True Belief-MDP Optimal Value and Policy Value Functions -/

/-- Bounded belief-MDP Bellman operator on bounded functions `DiscreteBelief X →ᵇ ℝ`. -/
noncomputable def beliefBellmanBoundedOp (m : POMDPModel X Y U)
    {β C : ℝ} (hbound : ∀ x u, |m.cost x u| ≤ C)
    (V : DiscreteBelief X →ᵇ ℝ) : DiscreteBelief X →ᵇ ℝ where
  toFun z := Finset.univ.inf' Finset.univ_nonempty fun u ↦
    beliefCost m z.val u + β * ∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := by
    refine ⟨2 * (max C 0 + |β| * ‖V‖), fun z₁ z₂ ↦ ?_⟩
    have hsingle : ∀ z : DiscreteBelief X,
        |Finset.univ.inf' Finset.univ_nonempty fun u ↦
          beliefCost m z.val u +
            β * ∑ y' : Y,
              V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'| ≤
          max C 0 + |β| * ‖V‖ := by
      intro z
      have hsub := inf'_sub_inf'_le Finset.univ Finset.univ_nonempty
        (fun u ↦ beliefCost m z.val u +
          β * ∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y')
        (fun _ ↦ 0)
      rw [Finset.inf'_const Finset.univ_nonempty 0, sub_zero] at hsub
      refine hsub.trans (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
      rw [sub_zero]
      calc
        |beliefCost m z.val u +
            β * ∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'|
            ≤ |beliefCost m z.val u| +
                |β * ∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'| :=
              abs_add_le _ _
        _ ≤ max C 0 + |β| * ‖V‖ := by
              refine add_le_add
                ((abs_beliefCost_le m z.val u fun x ↦ hbound x u).trans (le_max_left C 0)) ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
              calc
                |∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'|
                    ≤ ∑ y' : Y, |V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ y' : Y, ‖V‖ * obsProb m z.val u y' := by
                      refine Finset.sum_le_sum fun y' _ ↦ ?_
                      rw [abs_mul, abs_of_nonneg (obsProb_nonneg m z.val u y')]
                      exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm _)
                        (obsProb_nonneg m z.val u y')
                _ = ‖V‖ := by rw [← Finset.mul_sum, sum_obsProb, mul_one]
    rw [Real.dist_eq]
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ (max C 0 + |β| * ‖V‖) + (max C 0 + |β| * ‖V‖) := add_le_add (hsingle z₁) (hsingle z₂)
      _ = 2 * (max C 0 + |β| * ‖V‖) := by ring

theorem contractingWith_beliefBellmanBoundedOp (m : POMDPModel X Y U)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) :
    ContractingWith ⟨β, hβ₀⟩ (beliefBellmanBoundedOp m (β := β) hbound) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (beliefBellmanBoundedOp m hbound V) (beliefBellmanBoundedOp m hbound W) ≤ β * dist V W
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]
  intro z
  rw [Real.dist_eq]
  calc
    |beliefBellmanBoundedOp m hbound V z - beliefBellmanBoundedOp m hbound W z|
        ≤ Finset.univ.sup' Finset.univ_nonempty fun u ↦
            |(beliefCost m z.val u +
                β * ∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y') -
              (beliefCost m z.val u +
                β * ∑ y' : Y, W ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y')| :=
          inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _
    _ ≤ β * dist V W := by
          refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
          rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
          refine mul_le_mul_of_nonneg_left ?_ hβ₀
          calc
            |∑ y' : Y, V ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y' -
                ∑ y' : Y, W ⟨bayesFilter m z.val u y'⟩ * obsProb m z.val u y'|
                = |∑ y' : Y, (V ⟨bayesFilter m z.val u y'⟩ - W ⟨bayesFilter m z.val u y'⟩) *
                    obsProb m z.val u y'| := by
                  rw [← Finset.sum_sub_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun y' _ ↦ by ring
            _ ≤ ∑ y' : Y, |(V ⟨bayesFilter m z.val u y'⟩ - W ⟨bayesFilter m z.val u y'⟩) *
                  obsProb m z.val u y'| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ y' : Y, dist V W * obsProb m z.val u y' := by
                  refine Finset.sum_le_sum fun y' _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (obsProb_nonneg m z.val u y')]
                  refine mul_le_mul_of_nonneg_right ?_ (obsProb_nonneg m z.val u y')
                  rw [← Real.dist_eq]
                  exact BoundedContinuousFunction.dist_coe_le_dist _
            _ = dist V W := by rw [← Finset.mul_sum, sum_obsProb, mul_one]

/-- Optimal infinite-horizon discounted belief value function $J_\beta^* : \mathcal{P}(\mathbb{X})
\to \mathbb{R}$, constructed as the unique bounded fixed point of the belief Bellman optimality
operator when $0 \le \beta < 1$ and $|c(x, u)| \le C$. -/
noncomputable def optimalBeliefValue (m : POMDPModel X Y U) (β C : ℝ) (z : BeliefSpace X) : ℝ := by
  classical
  exact if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
    have : Nonempty (DiscreteBelief X) := ⟨⟨z⟩⟩
    (ContractingWith.fixedPoint (beliefBellmanBoundedOp m (β := β) h.2)
      (contractingWith_beliefBellmanBoundedOp m h.1.1 h.1.2 h.2)) ⟨z⟩
  else 0

theorem optimalBeliefValue_eq_inf (m : POMDPModel X Y U) {β C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) (z : BeliefSpace X) :
    optimalBeliefValue m β C z =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        beliefCost m z u +
          β * ∑ y' : Y, optimalBeliefValue m β C (bayesFilter m z u y') * obsProb m z u y' := by
  have h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C := ⟨⟨hβ₀, hβ₁⟩, hbound⟩
  have : Nonempty (DiscreteBelief X) := ⟨⟨z⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound)
  have hval : ∀ w : BeliefSpace X, optimalBeliefValue m β C w =
      (ContractingWith.fixedPoint (beliefBellmanBoundedOp m (β := β) hbound)
        (contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound)) ⟨w⟩ := by
    intro w
    unfold optimalBeliefValue
    split_ifs
    rfl
  rw [hval z]
  conv_lhs => rw [← hfp]
  simp only [beliefBellmanBoundedOp, BoundedContinuousFunction.coe_mk, hval]

/-- True optimal value $J_\beta^*(\hat{z}_0) = J_\beta^*(\psi(z_0^-, I_0^N))$ evaluated at an
extended window state $\hat{z}_0 = (z_0^-, I_0^N)$. -/
noncomputable def extOptimalValue (m : POMDPModel X Y U) (β C : ℝ)
    {N : ℕ} (zHat : ExtWindowState X Y U N) : ℝ :=
  optimalBeliefValue m β C (windowBelief m zHat.1 zHat.2)

/-- Linear policy-evaluation Bellman operator on bounded functions
`DiscreteExtWindow X Y U N →ᵇ ℝ` induced by the extended finite-window stationary policy
$\tilde{\phi}^N$. -/
noncomputable def extWindowPolicyBoundedOp (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hbound : ∀ x u, |m.cost x u| ≤ C) (N : ℕ)
    (W : DiscreteExtWindow X Y U N →ᵇ ℝ) :
    DiscreteExtWindow X Y U N →ᵇ ℝ where
  toFun zHat :=
    let uN := extApproxPolicy m zStar β zHat.val
    beliefCost m (windowBelief m zHat.val.1 zHat.val.2) uN +
      β * ∑ y' : Y,
        W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
              shiftInfoWindow zHat.val.2 uN y')⟩ *
          obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := by
    refine ⟨2 * (max C 0 + |β| * ‖W‖), fun z₁ z₂ ↦ ?_⟩
    have hsingle : ∀ zHat : DiscreteExtWindow X Y U N,
        |let uN := extApproxPolicy m zStar β zHat.val
         beliefCost m (windowBelief m zHat.val.1 zHat.val.2) uN +
           β * ∑ y' : Y,
             W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                   shiftInfoWindow zHat.val.2 uN y')⟩ *
               obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'| ≤
          max C 0 + |β| * ‖W‖ := by
      intro zHat
      dsimp only
      set uN := extApproxPolicy m zStar β zHat.val
      calc
        |beliefCost m (windowBelief m zHat.val.1 zHat.val.2) uN +
            β * ∑ y' : Y,
              W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                    shiftInfoWindow zHat.val.2 uN y')⟩ *
                obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'|
            ≤ |beliefCost m (windowBelief m zHat.val.1 zHat.val.2) uN| +
                |β * ∑ y' : Y,
                  W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                        shiftInfoWindow zHat.val.2 uN y')⟩ *
                    obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'| := abs_add_le _ _
        _ ≤ max C 0 + |β| * ‖W‖ := by
              refine add_le_add
                ((abs_beliefCost_le m _ uN fun x ↦ hbound x uN).trans (le_max_left C 0)) ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
              calc
                |∑ y' : Y,
                    W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                          shiftInfoWindow zHat.val.2 uN y')⟩ *
                      obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'|
                    ≤ ∑ y' : Y,
                        |W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0)
                              (oldestAction zHat.val.2 uN),
                            shiftInfoWindow zHat.val.2 uN y')⟩ *
                          obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ y' : Y, ‖W‖ * obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y' := by
                      refine Finset.sum_le_sum fun y' _ ↦ ?_
                      rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ uN y')]
                      exact mul_le_mul_of_nonneg_right (W.norm_coe_le_norm _)
                        (obsProb_nonneg m _ uN y')
                _ = ‖W‖ := by rw [← Finset.mul_sum, sum_obsProb, mul_one]
    rw [Real.dist_eq]
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ (max C 0 + |β| * ‖W‖) + (max C 0 + |β| * ‖W‖) := add_le_add (hsingle z₁) (hsingle z₂)
      _ = 2 * (max C 0 + |β| * ‖W‖) := by ring

theorem contractingWith_extWindowPolicyBoundedOp (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (N : ℕ) :
    ContractingWith ⟨β, hβ₀⟩ (extWindowPolicyBoundedOp m zStar (β := β) hbound N) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (extWindowPolicyBoundedOp m zStar hbound N V)
    (extWindowPolicyBoundedOp m zStar hbound N W) ≤ β * dist V W
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]
  intro zHat
  rw [Real.dist_eq]
  dsimp only [extWindowPolicyBoundedOp, BoundedContinuousFunction.coe_mk]
  set uN := extApproxPolicy m zStar β zHat.val
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  calc
    |∑ y' : Y,
        V ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
              shiftInfoWindow zHat.val.2 uN y')⟩ *
          obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y' -
      ∑ y' : Y,
        W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
              shiftInfoWindow zHat.val.2 uN y')⟩ *
          obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'|
        = |∑ y' : Y,
            (V ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                  shiftInfoWindow zHat.val.2 uN y')⟩ -
              W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                    shiftInfoWindow zHat.val.2 uN y')⟩) *
              obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'| := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun y' _ ↦ by ring
    _ ≤ ∑ y' : Y,
          |(V ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                shiftInfoWindow zHat.val.2 uN y')⟩ -
            W ⟨(predictorUpdate m zHat.val.1 (zHat.val.2.1 0) (oldestAction zHat.val.2 uN),
                  shiftInfoWindow zHat.val.2 uN y')⟩) *
            obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y' : Y, dist V W * obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y' := by
          refine Finset.sum_le_sum fun y' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ uN y')]
          refine mul_le_mul_of_nonneg_right ?_ (obsProb_nonneg m _ uN y')
          rw [← Real.dist_eq]
          exact BoundedContinuousFunction.dist_coe_le_dist _
    _ = dist V W := by rw [← Finset.mul_sum, sum_obsProb, mul_one]

/-- Infinite-horizon discounted cost $J_\beta(\hat{z}_0, \tilde{\phi}^N)$ incurred when applying
the stationary finite-window policy $\tilde{\phi}^N$ to the true POMDP starting from extended
window state $\hat{z}_0 = (z_0^-, I_0^N)$. -/
noncomputable def extWindowPolicyValue (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β C : ℝ) {N : ℕ} (zHat : ExtWindowState X Y U N) : ℝ := by
  classical
  exact if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
    have : Nonempty (DiscreteExtWindow X Y U N) := ⟨⟨zHat⟩⟩
    (ContractingWith.fixedPoint (extWindowPolicyBoundedOp m zStar (β := β) h.2 N)
      (contractingWith_extWindowPolicyBoundedOp m zStar h.1.1 h.1.2 h.2 N)) ⟨zHat⟩
  else 0

theorem extWindowPolicyValue_eq (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    {N : ℕ} (zHat : ExtWindowState X Y U N) :
    extWindowPolicyValue m zStar β C zHat =
      let uN := extApproxPolicy m zStar β zHat
      beliefCost m (windowBelief m zHat.1 zHat.2) uN +
        β * ∑ y' : Y,
          extWindowPolicyValue m zStar β C
            (predictorUpdate m zHat.1 (zHat.2.1 0) (oldestAction zHat.2 uN),
              shiftInfoWindow zHat.2 uN y') *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y' := by
  have h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C := ⟨⟨hβ₀, hβ₁⟩, hbound⟩
  have : Nonempty (DiscreteExtWindow X Y U N) := ⟨⟨zHat⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_extWindowPolicyBoundedOp m zStar hβ₀ hβ₁ hbound N)
  have hval : ∀ w : ExtWindowState X Y U N, extWindowPolicyValue m zStar β C w =
      (ContractingWith.fixedPoint (extWindowPolicyBoundedOp m zStar (β := β) hbound N)
        (contractingWith_extWindowPolicyBoundedOp m zStar hβ₀ hβ₁ hbound N)) ⟨w⟩ := by
    intro w
    unfold extWindowPolicyValue
    split_ifs
    rfl
  rw [hval zHat]
  conv_lhs => rw [← hfp]
  simp only [extWindowPolicyBoundedOp, BoundedContinuousFunction.coe_mk, hval]

end ApproxBellman

end Papers.arxiv_2409_04351

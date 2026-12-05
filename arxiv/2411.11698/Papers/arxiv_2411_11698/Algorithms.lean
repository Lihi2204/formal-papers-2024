module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan He, Charalambos D. Charalambous,
   Photios A. Stavrou, "A New Finite-Horizon Dynamic Programming Analysis of Nonanticipative
   Rate-Distortion Function for Markov Sources", arXiv:2411.11698 (v1),
   https://arxiv.org/abs/2411.11698. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11698.StoppingCriterion
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantized Belief-State Grid, Offline Backward DP, and Online Forward DP

Formalization of the quantized belief-state grid, offline backward dynamic programming
(Algorithm 1, both fixed-iteration and tolerance-stopped variants), and online forward dynamic
programming rollout (Algorithm 2, Eq. (26)) from Section III of `arXiv:2411.11698v1`, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_11698.nearestGridBelief`, `Papers.arxiv_2411_11698.nextBeliefFromGrid`,
  `Papers.arxiv_2411_11698.gridBeliefKernels`: nearest-neighbor $\ell_1$ belief projection onto
  quantized grids `BeliefGrid` (`Defs.lean`).
- `Papers.arxiv_2411_11698.backwardAMOutputIter`,
  `Papers.arxiv_2411_11698.backwardStageEval`, `Papers.arxiv_2411_11698.backwardDPValue`,
  `Papers.arxiv_2411_11698.backwardDPStageEval`,
  `Papers.arxiv_2411_11698.stoppingStepCount`, `Papers.arxiv_2411_11698.backwardStageEvalTol`,
  `Papers.arxiv_2411_11698.backwardStageEvalTol_stoppingGap_le`,
  `Papers.arxiv_2411_11698.backwardDPValueTol`: stagewise $K$-step and tolerance-stopped
  alternating-minimization policy evaluation and finite-horizon backward recursion (Algorithm 1).
- `Papers.arxiv_2411_11698.initBayesBelief`, `Papers.arxiv_2411_11698.selectBestNextBelief`,
  `Papers.arxiv_2411_11698.forwardDP`: initial Bayes belief update, forward belief trajectory
  selection (Eq. (26)), and online trajectory rollout (Algorithm 2).

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- Algorithm 1: `nearestGridBelief`, `nextBeliefFromGrid`,
  `backwardAMOutputIter`, `backwardStageEval`, `backwardDPValue`, `backwardDPStageEval`,
  `stoppingStepCount`, `backwardStageEvalTol`, `backwardStageEvalTol_stoppingGap_le`,
  `backwardDPValueTol`.
- Algorithm 2, Eq. (26): `initBayesBelief`,
  `selectBestNextBelief`, `forwardDP`, `forwardDP_totalRate_nonneg`.

## Formalization notes

See `Papers/arxiv_2411_11698/README.md` (`## Formalization Notes`) for the sign-reversal fix in
Algorithm 1 (`stoppingStepCount`, `backwardStageEvalTol`,
`backwardStageEvalTol_stoppingGap_le`, `backwardDPValueTol`) and for the refutation of
Lemma 1 (`InformationStructureDisproof.lean`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

/-! ### 1. Quantized Belief-State Grid and Look-Ahead Transition -/

section BeliefGridSection

private lemma pmf_fintype_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 := by
  have h := p.tsum_coe
  rwa [tsum_fintype] at h

/-- Minimum element of a nonempty list `xs` with respect to objective `f : α → ℝ`. -/
def argminList {α : Type*} (f : α → ℝ) : (xs : List α) → xs ≠ [] → α
  | [], h => False.elim (h rfl)
  | [x], _ => x
  | x :: y :: ys, _ =>
      let best := argminList f (y :: ys) (List.cons_ne_nil y ys)
      if f x ≤ f best then x else best

private lemma argminList_mem {α : Type*} (f : α → ℝ) :
    ∀ (xs : List α) (hxs : xs ≠ []), argminList f xs hxs ∈ xs
  | [], h => False.elim (h rfl)
  | [_], _ => List.mem_singleton.mpr rfl
  | x :: y :: ys, _ => by
      dsimp only [argminList]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (argminList_mem f (y :: ys) (List.cons_ne_nil y ys))

private lemma argminList_le {α : Type*} (f : α → ℝ) :
    ∀ (xs : List α) (hxs : xs ≠ []) {z : α}, z ∈ xs → f (argminList f xs hxs) ≤ f z
  | [], h, _, _ => False.elim (h rfl)
  | [x], _, z, hz => by
      rw [List.mem_singleton.mp hz]
      exact le_rfl
  | x :: y :: ys, _, z, hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · dsimp only [argminList]
        split_ifs with hle
        · exact le_rfl
        · exact le_of_not_ge hle
      · have ih := argminList_le f (y :: ys) (List.cons_ne_nil y ys) hz'
        dsimp only [argminList]
        split_ifs with hle
        · exact hle.trans ih
        · exact ih

/-- Exhaustive list of maps `α → β` whose values on `xs` lie in `L` (defaulting to `b₀`). -/
def allGridMaps {α β : Type*} [DecidableEq α] (b₀ : β) (L : List β) :
    List α → List (α → β)
  | [] => [fun _ ↦ b₀]
  | a :: as =>
      L.flatMap fun b ↦
        (allGridMaps b₀ L as).map fun f ↦ fun x ↦ if x = a then b else f x

private lemma allGridMaps_ne_nil {α β : Type*} [DecidableEq α] (b₀ : β) {L : List β}
    (hL : L ≠ []) : ∀ (xs : List α), allGridMaps b₀ L xs ≠ []
  | [] => List.cons_ne_nil _ _
  | a :: as => by
      dsimp only [allGridMaps]
      rw [ne_eq, List.flatMap_eq_nil_iff]
      push Not
      rcases List.exists_mem_of_ne_nil L hL with ⟨b, hb⟩
      have ih := allGridMaps_ne_nil b₀ hL as
      rcases List.exists_mem_of_ne_nil _ ih with ⟨f, hf⟩
      exact ⟨b, hb, List.ne_nil_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)⟩

private lemma allGridMaps_mem {α β : Type*} [DecidableEq α] {b₀ : β} {L : List β}
    (hb₀ : b₀ ∈ L) :
    ∀ (xs : List α) {f : α → β}, f ∈ allGridMaps b₀ L xs → ∀ x : α, f x ∈ L
  | [], f, hf, _ => by rw [List.mem_singleton.mp hf]; exact hb₀
  | a :: as, f, hf, x => by
      dsimp only [allGridMaps] at hf
      rcases List.mem_flatMap.mp hf with ⟨b, hb, hf'⟩
      rcases List.mem_map.mp hf' with ⟨g, hg, rfl⟩
      by_cases hxa : x = a
      · simp [hxa, hb]
      · simp [hxa, allGridMaps_mem hb₀ as hg x]

private lemma exists_mem_allGridMaps {α β : Type*} [DecidableEq α] (b₀ : β) (L : List β) :
    ∀ (xs : List α) (g : α → β), (∀ x ∈ xs, g x ∈ L) →
      ∃ f ∈ allGridMaps b₀ L xs, ∀ x ∈ xs, f x = g x
  | [], _, _ => ⟨fun _ ↦ b₀, List.mem_singleton.mpr rfl, fun _ hx ↦ by simp at hx⟩
  | a :: as, g, hg => by
      have hga : g a ∈ L := hg a List.mem_cons_self
      obtain ⟨f', hf', hagree⟩ := exists_mem_allGridMaps b₀ L as g
        (fun x hx ↦ hg x (List.mem_cons_of_mem a hx))
      refine ⟨fun x ↦ if x = a then g a else f' x, ?_, ?_⟩
      · dsimp only [allGridMaps]
        exact List.mem_flatMap.mpr ⟨g a, hga, List.mem_map.mpr ⟨f', hf', rfl⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp
        · by_cases hxa : x = a
          · simp [hxa]
          · simp [hxa, hagree x hx']

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

/-- Nearest grid belief projection minimizing $\ell_1$ distance `pmfL1Dist p b` over `B.grid t`. -/
def nearestGridBelief [∀ t, Fintype (X t)]
    (B : BeliefGrid n X) (t : Fin n) (p : PMF (X t.castSucc)) : PMF (X t.castSucc) :=
  argminList (fun b ↦ pmfL1Dist p b) (B.grid t) (B.grid_ne_nil t)

theorem nearestGridBelief_mem [∀ t, Fintype (X t)]
    (B : BeliefGrid n X) (t : Fin n) (p : PMF (X t.castSucc)) :
    nearestGridBelief B t p ∈ B.grid t :=
  argminList_mem _ _ _

theorem pmfL1Dist_nearestGridBelief_le [∀ t, Fintype (X t)]
    (B : BeliefGrid n X) (t : Fin n) (p : PMF (X t.castSucc))
    {b : PMF (X t.castSucc)} (hb : b ∈ B.grid t) :
    pmfL1Dist p (nearestGridBelief B t p) ≤ pmfL1Dist p b :=
  argminList_le _ _ _ hb

/-- One-step look-ahead quantized belief transition projecting the exact Bayes posterior
`beliefBayesUpdate src t belief W yNext` onto the nearest belief in $\mathcal{B}_{t+2}$. -/
def nextBeliefFromGrid [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (B : BeliefGrid n X) (t : Fin n) (ht : t.1 + 1 < n)
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) : PMF (X t.succ) :=
  nearestGridBelief B ⟨t.1 + 1, ht⟩ (beliefBayesUpdate src t belief W yNext)

theorem nextBeliefFromGrid_mem [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (B : BeliefGrid n X) (t : Fin n) (ht : t.1 + 1 < n)
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) :
    nextBeliefFromGrid src B t ht belief W yNext ∈ B.grid ⟨t.1 + 1, ht⟩ :=
  nearestGridBelief_mem B ⟨t.1 + 1, ht⟩ _

theorem pmfL1Dist_nextBeliefFromGrid_le [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (B : BeliefGrid n X) (t : Fin n) (ht : t.1 + 1 < n)
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ))
    (yNext : Y t.succ) {bNext : PMF (X t.succ)} (hbNext : bNext ∈ B.grid ⟨t.1 + 1, ht⟩) :
    pmfL1Dist (beliefBayesUpdate src t belief W yNext)
        (nextBeliefFromGrid src B t ht belief W yNext) ≤
      pmfL1Dist (beliefBayesUpdate src t belief W yNext) bNext :=
  pmfL1Dist_nearestGridBelief_le B ⟨t.1 + 1, ht⟩ _ hbNext

/-- Finite nonempty list of observation-indexed belief kernels taking values in `B.grid t`. -/
def gridBeliefKernels (Y : Fin (n + 1) → Type*) [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)]
    (B : BeliefGrid n X) (t : Fin n) : List (Y t.castSucc → PMF (X t.castSucc)) :=
  allGridMaps ((B.grid t).head (B.grid_ne_nil t)) (B.grid t)
    (Finset.univ : Finset (Y t.castSucc)).toList

theorem gridBeliefKernels_ne_nil (Y : Fin (n + 1) → Type*)
    [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)] (B : BeliefGrid n X) (t : Fin n) :
    gridBeliefKernels Y B t ≠ [] :=
  allGridMaps_ne_nil _ (B.grid_ne_nil t) _

theorem mem_gridBeliefKernels (Y : Fin (n + 1) → Type*)
    [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)] (B : BeliefGrid n X) (t : Fin n)
    {b : Y t.castSucc → PMF (X t.castSucc)} (hb : b ∈ gridBeliefKernels Y B t)
    (y : Y t.castSucc) : b y ∈ B.grid t :=
  allGridMaps_mem (List.head_mem (B.grid_ne_nil t)) _ hb y

theorem exists_mem_gridBeliefKernels (Y : Fin (n + 1) → Type*)
    [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)] (B : BeliefGrid n X) (t : Fin n)
    (g : Y t.castSucc → PMF (X t.castSucc)) (hg : ∀ y : Y t.castSucc, g y ∈ B.grid t) :
    ∃ f ∈ gridBeliefKernels Y B t, f = g := by
  obtain ⟨f, hf, hagree⟩ := exists_mem_allGridMaps ((B.grid t).head (B.grid_ne_nil t))
    (B.grid t) (Finset.univ : Finset (Y t.castSucc)).toList g (fun y _ ↦ hg y)
  exact ⟨f, hf, funext fun y ↦ hagree y (Finset.mem_toList.mpr (Finset.mem_univ y))⟩

end BeliefGridSection

/-! ### 2. Algorithm 1: Offline Backward Dynamic Programming -/

section BackwardDP

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

/-- Output marginal iterate $P_t^{(k)}(y_t \mid y_{t-1})$ in Algorithm 1 (Eq. (21))
initialized at `PMF.uniformFintype (Y t.succ)`. -/
def backwardAMOutputIter (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ) :
    ℕ → PMF (Y t.succ)
  | 0 => PMF.uniformFintype (Y t.succ)
  | k + 1 =>
      let qk := backwardAMOutputIter src ρ t belief s_t costToGoNext k
      optimalOutputDist src t belief (optimalTestChannel ρ t s_t costToGoNext qk)

@[simp] lemma backwardAMOutputIter_zero (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ) :
    backwardAMOutputIter src ρ t belief s_t costToGoNext 0 = PMF.uniformFintype (Y t.succ) := rfl

@[simp] lemma backwardAMOutputIter_succ (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ) (k : ℕ) :
    backwardAMOutputIter src ρ t belief s_t costToGoNext (k + 1) =
      optimalOutputDist src t belief
        (optimalTestChannel ρ t s_t costToGoNext
          (backwardAMOutputIter src ρ t belief s_t costToGoNext k)) := rfl

/-- Stagewise cost-to-go functional $\mathbb{I}_t[y_{t-1}, P_t^o, W]$
(Eq. (22)) evaluated at `belief`, `costToGoNext`, and policy `W`. -/
def backwardStageCostToGo (src : MarkovSource n X) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  beliefCondMutualInfo src t belief W +
    ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
      (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
        costToGoNext yNext

/-- Stagewise $K$-step alternating-minimization policy evaluation in Algorithm 1
initialized at `PMF.uniformFintype (Y t.succ)`. -/
def backwardStageEval (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ)
    (costToGoNext : Y t.succ → ℝ) (K : ℕ) : BackwardStageResult X Y t :=
  let qK := backwardAMOutputIter src ρ t belief s_t costToGoNext K
  let pol := optimalTestChannel ρ t s_t costToGoNext qK
  { policy := pol
    outputDist := optimalOutputDist src t belief pol
    costToGo := backwardStageCostToGo src t belief costToGoNext pol }

theorem backwardStageEval_policy_sum_eq_one (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ)
    (costToGoNext : Y t.succ → ℝ) (K : ℕ) (xNext : X t.succ) :
    ∑ yNext : Y t.succ,
      (backwardStageEval src ρ t belief s_t costToGoNext K).policy xNext yNext = 1 :=
  pmf_fintype_sum_eq_one _

theorem backwardStageEval_outputDist_sum_eq_one
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ)
    (costToGoNext : Y t.succ → ℝ) (K : ℕ) :
    ∑ yNext : Y t.succ,
      (backwardStageEval src ρ t belief s_t costToGoNext K).outputDist yNext = 1 :=
  pmf_fintype_sum_eq_one _

theorem backwardStageEval_costToGo_eq_stageLagrangian
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ)
    (costToGoNext : Y t.succ → ℝ) (K : ℕ) :
    let res := backwardStageEval src ρ t belief s_t costToGoNext K
    res.costToGo =
      stageLagrangian src ρ t belief s_t
        (beliefCondDistortion src ρ t belief res.policy) costToGoNext res.policy := by
  dsimp only [backwardStageEval, backwardStageCostToGo]
  rw [stageLagrangian_def]
  ring

/-- Reverse stage index $n - 1 - \mathrm{rem} \in \mathrm{Fin}\,n$ for backward DP recursion. -/
def backwardIdx (n rem : ℕ) (hrem : rem < n) : Fin n :=
  ⟨n - 1 - rem, by omega⟩

lemma backwardIdx_step {n rem : ℕ} (hrem1 : rem + 1 < n) :
    (backwardIdx n (rem + 1) hrem1).1 + 1 < n := by
  dsimp only [backwardIdx]; omega

lemma backwardIdx_succ_eq {n rem : ℕ} (hrem1 : rem + 1 < n) :
    (⟨(backwardIdx n (rem + 1) hrem1).1 + 1, backwardIdx_step hrem1⟩ : Fin n) =
      backwardIdx n rem (Nat.lt_of_succ_lt hrem1) := by
  ext; dsimp only [backwardIdx]; omega

/-- Backward DP value function parameterized by remaining steps `rem` from terminal stage `0`. -/
def backwardDPValueByRem [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ) :
    (rem : ℕ) → (hrem : rem < n) → PMF (X (backwardIdx n rem hrem).castSucc) → ℝ
  | 0, hrem, bCurr =>
      let t := backwardIdx n 0 hrem
      (backwardStageEval src ρ t bCurr (s t) (fun _ ↦ 0) K).costToGo
  | rem + 1, hrem1, bCurr =>
      let t := backwardIdx n (rem + 1) hrem1
      let ht := backwardIdx_step hrem1
      let tNext : Fin n := ⟨t.1 + 1, ht⟩
      let vNext : PMF (X tNext.castSucc) → ℝ := fun b ↦
        backwardDPValueByRem src ρ B s K rem (Nat.lt_of_succ_lt hrem1)
          ((backwardIdx_succ_eq hrem1) ▸ b)
      let cands := (gridBeliefKernels Y B tNext).map fun bNextKernel ↦
        (backwardStageEval src ρ t bCurr (s t)
          (fun yNext ↦ vNext (bNextKernel yNext)) K).costToGo
      argminList id cands (by
        intro h
        exact gridBeliefKernels_ne_nil Y B tNext (List.map_eq_nil_iff.mp h))

/-- Backward dynamic programming value function $R_{t+1}(D_{s_{t+1}}[y_t, P_{t+1}^o])$ computed
from $t = n - 1$ down to $t = 0$ with terminal value $0$ (Algorithm 1). -/
def backwardDPValue [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (bCurr : PMF (X t.castSucc)) : ℝ :=
  have hrem : n - 1 - t.1 < n := by omega
  have hidx : backwardIdx n (n - 1 - t.1) hrem = t := by
    ext; dsimp only [backwardIdx]; omega
  backwardDPValueByRem src ρ B s K (n - 1 - t.1) hrem (hidx.symm ▸ bCurr)

/-- Stagewise backward DP policy evaluation at stage $t < n - 1$ given current belief `bCurr` and
one-step look-ahead belief kernel `bNextKernel : Y t.succ → PMF (X t.succ)`. -/
def backwardDPStageEval [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (ht : t.1 + 1 < n)
    (bCurr : PMF (X t.castSucc))
    (bNextKernel : Y t.succ → PMF (X t.succ)) : BackwardStageResult X Y t :=
  let tNext : Fin n := ⟨t.1 + 1, ht⟩
  backwardStageEval src ρ t bCurr (s t)
    (fun yNext ↦ backwardDPValue src ρ B s K tNext (bNextKernel yNext)) K

/-- At the terminal stage $t = n - 1$, `backwardDPValue` evaluates `backwardStageEval` with
terminal cost-to-go `0`. -/
theorem backwardDPValue_terminal [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (ht : ¬(t.1 + 1 < n)) (bCurr : PMF (X t.castSucc)) :
    backwardDPValue src ρ B s K t bCurr =
      (backwardStageEval src ρ t bCurr (s t) (fun _ ↦ 0) K).costToGo := by
  have hrem0 : n - 1 - t.1 = 0 := by omega
  dsimp only [backwardDPValue]
  have hgen : ∀ (m : ℕ) (hm : m = 0) (hr : m < n) (hi : backwardIdx n m hr = t),
      backwardDPValueByRem src ρ B s K m hr (hi.symm ▸ bCurr) =
        (backwardStageEval src ρ t bCurr (s t) (fun _ ↦ 0) K).costToGo := by
    rintro _ rfl hr hi
    dsimp only [backwardDPValueByRem]
    subst hi
    rfl
  exact hgen (n - 1 - t.1) hrem0 (by omega) (by ext; dsimp only [backwardIdx]; omega)

/-- Equivalence between `backwardAMOutputIter` and `stageAMOutputIter` initialized at
`PMF.uniformFintype (Y t.succ)`. -/
theorem backwardAMOutputIter_eq_stageAMOutputIter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ) (k : ℕ) :
    backwardAMOutputIter src ρ t belief s_t costToGoNext k =
      stageAMOutputIter src ρ t belief s_t costToGoNext (PMF.uniformFintype (Y t.succ)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [backwardAMOutputIter_succ, stageAMOutputIter_succ, ih]

/-- First iteration index `k` at which the corrected stagewise stopping gap `stoppingGap`
($T_{L_t} - T_{U_t}$) drops to at most `ε` (`0 < ε`), modeling the
`while T_{L_t} - T_{U_t} > ε` termination loop of Algorithm 1. -/
def stoppingStepCount (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) : ℕ :=
  @Nat.find
    (fun k ↦ stoppingGap src ρ t belief s_t costToGoNext
      (stageAMOutputIter src ρ t belief s_t costToGoNext
        (PMF.uniformFintype (Y t.succ)) k) ≤ ε)
    (Classical.decPred _)
    (exists_stoppingGap_le src ρ t belief s_t costToGoNext
      (q₀ := PMF.uniformFintype (Y t.succ))
      (fun y ↦ by
        rw [PMF.uniformFintype_apply, ne_eq, ENNReal.inv_eq_zero]
        exact ENNReal.natCast_ne_top (Fintype.card (Y t.succ)))
      hε)

theorem stoppingStepCount_spec (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    stoppingGap src ρ t belief s_t costToGoNext
      (backwardAMOutputIter src ρ t belief s_t costToGoNext
        (stoppingStepCount src ρ t belief s_t costToGoNext ε hε)) ≤ ε := by
  rw [backwardAMOutputIter_eq_stageAMOutputIter]
  dsimp only [stoppingStepCount]
  exact @Nat.find_spec
    (fun k ↦ stoppingGap src ρ t belief s_t costToGoNext
      (stageAMOutputIter src ρ t belief s_t costToGoNext
        (PMF.uniformFintype (Y t.succ)) k) ≤ ε)
    (Classical.decPred _) _

theorem stoppingStepCount_min (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) {k : ℕ}
    (hk : k < stoppingStepCount src ρ t belief s_t costToGoNext ε hε) :
    ε < stoppingGap src ρ t belief s_t costToGoNext
      (backwardAMOutputIter src ρ t belief s_t costToGoNext k) := by
  rw [backwardAMOutputIter_eq_stageAMOutputIter]
  dsimp only [stoppingStepCount] at hk
  exact lt_of_not_ge (@Nat.find_min
    (fun k ↦ stoppingGap src ρ t belief s_t costToGoNext
      (stageAMOutputIter src ρ t belief s_t costToGoNext
        (PMF.uniformFintype (Y t.succ)) k) ≤ ε)
    (Classical.decPred _) _ _ hk)

/-- Tolerance-stopped stagewise policy evaluation in Algorithm 1,
iterating until `stoppingGap ≤ ε`. -/
def backwardStageEvalTol (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) : BackwardStageResult X Y t :=
  backwardStageEval src ρ t belief s_t costToGoNext
    (stoppingStepCount src ρ t belief s_t costToGoNext ε hε)

lemma backwardStageEvalTol_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    backwardStageEvalTol src ρ t belief s_t costToGoNext ε hε =
      backwardStageEval src ρ t belief s_t costToGoNext
        (stoppingStepCount src ρ t belief s_t costToGoNext ε hε) := rfl

/-- At the iteration index selected by `backwardStageEvalTol`, the stagewise stopping gap
`stoppingGap` is bounded by `ε`. -/
theorem backwardStageEvalTol_stoppingGap_le (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s_t : ℝ) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    let K := stoppingStepCount src ρ t belief s_t costToGoNext ε hε
    let qK := backwardAMOutputIter src ρ t belief s_t costToGoNext K
    backwardStageEvalTol src ρ t belief s_t costToGoNext ε hε =
        backwardStageEval src ρ t belief s_t costToGoNext K ∧
      stoppingGap src ρ t belief s_t costToGoNext qK ≤ ε :=
  ⟨rfl, stoppingStepCount_spec src ρ t belief s_t costToGoNext ε hε⟩

/-- For `s_t ≤ 0`, the Theorem 6 lower and upper bounds at the tolerance-stopped iterate `qK`
sandwich `stageRateDistortion` at the achieved distortion `Dq` with gap at most `ε`. -/
theorem backwardStageEvalTol_rateDistortion_bounds (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s_t : ℝ} (hs : s_t ≤ 0) (costToGoNext : Y t.succ → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    let res := backwardStageEvalTol src ρ t belief s_t costToGoNext ε hε
    let K := stoppingStepCount src ρ t belief s_t costToGoNext ε hε
    let qK := backwardAMOutputIter src ρ t belief s_t costToGoNext K
    let Dq := beliefCondDistortion src ρ t belief res.policy
    let base := s_t * Dq - ∑ xNext : X t.succ,
      (beliefPredictedInput src t belief xNext).toReal *
        Real.log (boltzmannPartition ρ t s_t costToGoNext qK xNext)
    let lo := base - stoppingLowerTerm src ρ t belief s_t costToGoNext qK
    let hi := base - stoppingUpperTerm src ρ t belief s_t costToGoNext qK
    lo ≤ stageRateDistortion src ρ t belief costToGoNext Dq ∧
      stageRateDistortion src ρ t belief costToGoNext Dq ≤ hi ∧
      hi - lo ≤ ε := by
  intro res K qK Dq base lo hi
  have hpol : res.policy = optimalTestChannel ρ t s_t costToGoNext qK := rfl
  have hDq : Dq = beliefCondDistortion src ρ t belief
      (optimalTestChannel ρ t s_t costToGoNext qK) := by
    dsimp only [Dq]; rw [hpol]
  have htb := stoppingBounds_at_optimalDistortion src ρ t belief hs costToGoNext qK
  have hgap := stoppingStepCount_spec src ρ t belief s_t costToGoNext ε hε
  dsimp only at htb
  rw [← hDq] at htb
  refine ⟨htb.1, htb.2, ?_⟩
  dsimp only [hi, lo]
  have hsub :
      (base - stoppingUpperTerm src ρ t belief s_t costToGoNext qK) -
        (base - stoppingLowerTerm src ρ t belief s_t costToGoNext qK) =
      stoppingGap src ρ t belief s_t costToGoNext qK := by
    rw [stoppingGap_def]; ring
  linarith

/-- Tolerance-stopped backward DP value function parameterized by remaining steps `rem`. -/
def backwardDPValueTolByRem [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (rem : ℕ) → (hrem : rem < n) → PMF (X (backwardIdx n rem hrem).castSucc) → ℝ
  | 0, hrem, bCurr =>
      let t := backwardIdx n 0 hrem
      (backwardStageEvalTol src ρ t bCurr (s t) (fun _ ↦ 0) ε hε).costToGo
  | rem + 1, hrem1, bCurr =>
      let t := backwardIdx n (rem + 1) hrem1
      let ht := backwardIdx_step hrem1
      let tNext : Fin n := ⟨t.1 + 1, ht⟩
      let vNext : PMF (X tNext.castSucc) → ℝ := fun b ↦
        backwardDPValueTolByRem src ρ B s ε hε rem (Nat.lt_of_succ_lt hrem1)
          ((backwardIdx_succ_eq hrem1) ▸ b)
      let cands := (gridBeliefKernels Y B tNext).map fun bNextKernel ↦
        (backwardStageEvalTol src ρ t bCurr (s t)
          (fun yNext ↦ vNext (bNextKernel yNext)) ε hε).costToGo
      argminList id cands (by
        intro h
        exact gridBeliefKernels_ne_nil Y B tNext (List.map_eq_nil_iff.mp h))

/-- Tolerance-stopped backward dynamic programming value function computed backward from
$t = n - 1$ to $t = 0$ with terminal value $0$ using `backwardStageEvalTol` (Algorithm 1). -/
def backwardDPValueTol [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (t : Fin n) (bCurr : PMF (X t.castSucc)) : ℝ :=
  have hrem : n - 1 - t.1 < n := by omega
  have hidx : backwardIdx n (n - 1 - t.1) hrem = t := by
    ext; dsimp only [backwardIdx]; omega
  backwardDPValueTolByRem src ρ B s ε hε (n - 1 - t.1) hrem (hidx.symm ▸ bCurr)

/-- Stagewise tolerance-stopped backward DP policy evaluation at stage $t < n - 1$. -/
def backwardDPStageEvalTol [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (t : Fin n) (ht : t.1 + 1 < n)
    (bCurr : PMF (X t.castSucc))
    (bNextKernel : Y t.succ → PMF (X t.succ)) : BackwardStageResult X Y t :=
  let tNext : Fin n := ⟨t.1 + 1, ht⟩
  backwardStageEvalTol src ρ t bCurr (s t)
    (fun yNext ↦ backwardDPValueTol src ρ B s ε hε tNext (bNextKernel yNext)) ε hε

/-- At the terminal stage $t = n - 1$, `backwardDPValueTol` evaluates `backwardStageEvalTol`
with terminal cost-to-go `0`. -/
theorem backwardDPValueTol_terminal [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
    [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (t : Fin n) (ht : ¬(t.1 + 1 < n)) (bCurr : PMF (X t.castSucc)) :
    backwardDPValueTol src ρ B s ε hε t bCurr =
      (backwardStageEvalTol src ρ t bCurr (s t) (fun _ ↦ 0) ε hε).costToGo := by
  have hrem0 : n - 1 - t.1 = 0 := by omega
  dsimp only [backwardDPValueTol]
  have hgen : ∀ (m : ℕ) (hm : m = 0) (hr : m < n) (hi : backwardIdx n m hr = t),
      backwardDPValueTolByRem src ρ B s ε hε m hr (hi.symm ▸ bCurr) =
        (backwardStageEvalTol src ρ t bCurr (s t) (fun _ ↦ 0) ε hε).costToGo := by
    rintro _ rfl hr hi
    dsimp only [backwardDPValueTolByRem]
    subst hi
    rfl
  exact hgen (n - 1 - t.1) hrem0 (by omega) (by ext; dsimp only [backwardIdx]; omega)

end BackwardDP

/-! ### 3. Algorithm 2: Online Forward Dynamic Programming -/

section ForwardDP

/-- Initial posterior belief state $P_1^*(x_0 \mid y_0) = P(x_0 \mid y_0)$ at $t = 0$ computed
via Bayes' rule from `pX0 : PMF (X 0)` and `W0 : DiscreteChannel (X 0) (Y 0)`
(Algorithm 2, Line 1). -/
def initBayesBelief {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [Fintype (X 0)] [Nonempty (X 0)]
    (pX0 : PMF (X 0)) (W0 : DiscreteChannel (X 0) (Y 0)) (y0 : Y 0) : PMF (X 0) :=
  let py0 : ℝ≥0∞ := channelOutputPMF pX0 W0 y0
  if hpy0 : py0 = 0 then
    PMF.uniformFintype (X 0)
  else
    PMF.ofFintype (fun x0 ↦ pX0 x0 * W0 x0 y0 / py0) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← channelOutputPMF_apply_fintype, ← div_eq_mul_inv]
      exact ENNReal.div_self hpy0 ((channelOutputPMF pX0 W0).apply_ne_top y0))

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}
  [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
  [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)] [∀ t, DecidableEq (Y t)]

/-- Expected cost-to-go objective $\sum_{y_{t-1} \in \mathcal{Y}_{t-1}}
R_t(D_{s_t}[y_{t-1}, P_t^*]) P_t(y_{t-1})$ minimized in Eq. (26). -/
def beliefArgminObj (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (ht : t.1 + 1 < n)
    (bCurr : Y t.castSucc → PMF (X t.castSucc))
    (pYPrev : PMF (Y t.castSucc))
    (bNext : Y t.succ → PMF (X t.succ)) : ℝ :=
  ∑ yPrev : Y t.castSucc,
    (pYPrev yPrev).toReal *
      (backwardDPStageEval src ρ B s K t ht (bCurr yPrev) bNext).costToGo

/-- Forward argmin belief selection (Eq. (26)) choosing
$P_{t+1}^*(x_t \mid y_t) \in \mathcal{B}_{t+1}$ minimizing `beliefArgminObj`. -/
def selectBestNextBelief (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (ht : t.1 + 1 < n)
    (bCurr : Y t.castSucc → PMF (X t.castSucc))
    (pYPrev : PMF (Y t.castSucc)) : Y t.succ → PMF (X t.succ) :=
  argminList
    (beliefArgminObj src ρ B s K t ht bCurr pYPrev)
    (gridBeliefKernels Y B ⟨t.1 + 1, ht⟩)
    (gridBeliefKernels_ne_nil Y B ⟨t.1 + 1, ht⟩)

theorem selectBestNextBelief_mem (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (ht : t.1 + 1 < n)
    (bCurr : Y t.castSucc → PMF (X t.castSucc))
    (pYPrev : PMF (Y t.castSucc)) (yNext : Y t.succ) :
    selectBestNextBelief src ρ B s K t ht bCurr pYPrev yNext ∈ B.grid ⟨t.1 + 1, ht⟩ :=
  mem_gridBeliefKernels Y B ⟨t.1 + 1, ht⟩ (argminList_mem _ _ _) yNext

theorem selectBestNextBelief_le (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (t : Fin n) (ht : t.1 + 1 < n)
    (bCurr : Y t.castSucc → PMF (X t.castSucc))
    (pYPrev : PMF (Y t.castSucc))
    (bCand : Y t.succ → PMF (X t.succ))
    (hbCand : ∀ yNext : Y t.succ, bCand yNext ∈ B.grid ⟨t.1 + 1, ht⟩) :
    beliefArgminObj src ρ B s K t ht bCurr pYPrev
        (selectBestNextBelief src ρ B s K t ht bCurr pYPrev) ≤
      beliefArgminObj src ρ B s K t ht bCurr pYPrev bCand := by
  obtain ⟨f, hf, rfl⟩ := exists_mem_gridBeliefKernels Y B ⟨t.1 + 1, ht⟩ bCand hbCand
  exact argminList_le _ _ _ hf

/-- Forward trajectory state `(belief_k, yMarginal_k)` at step `k < n` in Algorithm 2. -/
def forwardState (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (W0 : DiscreteChannel (X 0) (Y 0)) :
    (k : ℕ) → (hk : k < n) →
      (Y (⟨k, hk⟩ : Fin n).castSucc → PMF (X (⟨k, hk⟩ : Fin n).castSucc)) ×
        PMF (Y (⟨k, hk⟩ : Fin n).castSucc)
  | 0, _ => (initBayesBelief src.init W0, channelOutputPMF src.init W0)
  | k + 1, hk1 =>
      have hk : k < n := Nat.lt_of_succ_lt hk1
      let prev := forwardState src ρ B s K W0 k hk
      let t : Fin n := ⟨k, hk⟩
      let bNext := selectBestNextBelief src ρ B s K t hk1 prev.1 prev.2
      let outStep : Y t.castSucc → PMF (Y t.succ) := fun yPrev ↦
        (backwardDPStageEval src ρ B s K t hk1 (prev.1 yPrev) bNext).outputDist
      (bNext, channelOutputPMF prev.2 outStep)

/-- Stagewise evaluation result at stage `t : Fin n` along the forward trajectory of Algorithm 2. -/
def forwardStageResult (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (W0 : DiscreteChannel (X 0) (Y 0))
    (t : Fin n) (yPrev : Y t.castSucc) : BackwardStageResult X Y t :=
  let st := forwardState src ρ B s K W0 t.1 t.2
  if ht : t.1 + 1 < n then
    let bNext := selectBestNextBelief src ρ B s K t ht st.1 st.2
    backwardDPStageEval src ρ B s K t ht (st.1 yPrev) bNext
  else
    backwardStageEval src ρ t (st.1 yPrev) (s t) (fun _ ↦ 0) K

/-- Online forward dynamic programming algorithm (Algorithm 2),
initializing $P_1^*(x_0 \mid y_0)$ via `initBayesBelief`, selecting $P_{t+1}^*(x_t \mid y_t)$ via
`selectBestNextBelief` (Eq. (26)), and rolling out the policies, output laws,
and total approximate rate. -/
def forwardDP (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (W0 : DiscreteChannel (X 0) (Y 0)) : ForwardDPResult n X Y :=
  let bTraj : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc) := fun t ↦
    (forwardState src ρ B s K W0 t.1 t.2).1
  let ch : MarkovYChannelSeq n X Y :=
    { init := W0
      step := fun t yPrev ↦ (forwardStageResult src ρ B s K W0 t yPrev).policy }
  let outStep : (t : Fin n) → Y t.castSucc → PMF (Y t.succ) := fun t yPrev ↦
    (forwardStageResult src ρ B s K W0 t yPrev).outputDist
  let yMarg : (t : Fin (n + 1)) → PMF (Y t) :=
    Fin.cases (channelOutputPMF src.init W0)
      (fun t : Fin n ↦
        let pYPrev : PMF (Y t.castSucc) := (forwardState src ρ B s K W0 t.1 t.2).2
        channelOutputPMF pYPrev (outStep t))
  { beliefs := bTraj
    channel := ch
    outputInit := channelOutputPMF src.init W0
    outputStep := outStep
    yMarginal := yMarg
    totalRate :=
      stageMutualInfoNats src.init W0 +
        ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
          ((forwardState src ρ B s K W0 t.1 t.2).2 yPrev).toReal *
            beliefCondMutualInfo src t (bTraj t yPrev) (ch.step t yPrev) }

theorem forwardDP_channel_step_sum_eq_one (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (W0 : DiscreteChannel (X 0) (Y 0))
    (t : Fin n) (yPrev : Y t.castSucc) (xNext : X t.succ) :
    ∑ yNext : Y t.succ,
      (forwardDP src ρ B s K W0).channel.step t yPrev xNext yNext = 1 :=
  pmf_fintype_sum_eq_one _

theorem forwardDP_beliefs_mem_grid (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (W0 : DiscreteChannel (X 0) (Y 0))
    (t : Fin n) (ht : 0 < t.1) (yPrev : Y t.castSucc) :
    (forwardDP src ρ B s K W0).beliefs t yPrev ∈ B.grid t := by
  rcases Nat.exists_eq_succ_of_ne_zero ht.ne' with ⟨k, hk⟩
  have ht2 : k + 1 < n := by omega
  have hteq : (⟨k + 1, ht2⟩ : Fin n) = t := Fin.ext hk.symm
  cases hteq
  dsimp only [forwardDP, forwardState]
  exact selectBestNextBelief_mem src ρ B s K ⟨k, Nat.lt_of_succ_lt ht2⟩ ht2 _ _ yPrev

/-- Nonnegativity of the total approximate rate returned by `forwardDP` (Algorithm 2). -/
theorem forwardDP_totalRate_nonneg (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (B : BeliefGrid n X) (s : Fin n → ℝ) (K : ℕ)
    (W0 : DiscreteChannel (X 0) (Y 0)) :
    0 ≤ (forwardDP src ρ B s K W0).totalRate := by
  dsimp only [forwardDP]
  refine add_nonneg (stageMutualInfoNats_nonneg src.init W0) ?_
  refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun yPrev _ ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (beliefCondMutualInfo_nonneg src t _ _)

end ForwardDP

end Papers.arxiv_2411_11698

end

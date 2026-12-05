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

public import Papers.arxiv_2411_11698.DynamicProgramming

/-!
# Full-Horizon Lagrangian and Continuous-Belief Backward Dynamic Programming

Formalization of the full-horizon Lagrangian dual reformulation
(`\eqref{NRDF-Lagrange-dual_fixed_parameters}`) and continuous-belief backward dynamic programming
value recursions (`\eqref{DP-time-n}`, `\eqref{DP-time-t}`) from Section III of
`arXiv:2411.11698v1`.

## Main declarations

- `Papers.arxiv_2411_11698.horizonLagrangian` (`_def`),
  `Papers.arxiv_2411_11698.horizonLagrangian_le_of_feasible`: full-horizon unconstrained
  Lagrangian (`\eqref{NRDF-Lagrange-dual_fixed_parameters}`).
- `Papers.arxiv_2411_11698.exactDPValue`, `Papers.arxiv_2411_11698.exactDPValue_terminal`,
  `Papers.arxiv_2411_11698.exactDPValue_step`,
  `Papers.arxiv_2411_11698.exactDPValue_le_stageLagrangian`,
  `Papers.arxiv_2411_11698.exactDPInitialValue` (`_def`): recursive continuous-belief backward
  DP (`\eqref{DP-time-n}`, `\eqref{DP-time-t}`).
- `Papers.arxiv_2411_11698.beliefInducedYMarginal`,
  `Papers.arxiv_2411_11698.weightedHorizonLagrangian` (`_def`),
  `Papers.arxiv_2411_11698.weightedHorizonLagrangian_le_of_feasible`,
  `Papers.arxiv_2411_11698.exactDPInitialValue_le_weightedHorizonLagrangian`,
  `Papers.arxiv_2411_11698.exactDPInitialValue_le_rate_of_feasible`: marginal averaging and
  global DP optimality lower bounds.

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\eqref{NRDF-Lagrange-dual_fixed_parameters}`: `horizonLagrangian`,
  `horizonLagrangian_le_of_feasible`, `weightedHorizonLagrangian`,
  `weightedHorizonLagrangian_le_of_feasible`.
- `\eqref{DP-time-n}`, `\eqref{DP-time-t}`: `exactDPValue`, `exactDPValue_terminal`,
  `exactDPValue_step`, `exactDPValue_le_stageLagrangian`, `exactDPInitialValue`,
  `exactDPInitialValue_le_weightedHorizonLagrangian`, `exactDPInitialValue_le_rate_of_feasible`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

section HorizonLagrangianAndExactDP

/-- Full-horizon unconstrained Lagrangian objective `\eqref{NRDF-Lagrange-dual_fixed_parameters}`
for a fixed posterior belief family `belief`, fixed observations `yPrev`, multipliers `s₀, s`,
distortion thresholds `D₀, D_stage`, initial channel `W₀`, and step channels `W`. -/
def horizonLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (yPrev : (t : Fin n) → Y t.castSucc)
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  (stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀)) +
    ∑ t : Fin n,
      (beliefCondMutualInfo src t (belief t (yPrev t)) (W t) -
        s t * (beliefCondDistortion src ρ t (belief t (yPrev t)) (W t) - D_stage t (yPrev t)))

/-- Definitional unfolding of `horizonLagrangian`. -/
lemma horizonLagrangian_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (yPrev : (t : Fin n) → Y t.castSucc)
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → DiscreteChannel (X t.succ) (Y t.succ)) :
    horizonLagrangian src ρ belief yPrev s₀ s D₀ D_stage W₀ W =
      (stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀)) +
        ∑ t : Fin n,
          (beliefCondMutualInfo src t (belief t (yPrev t)) (W t) -
            s t * (beliefCondDistortion src ρ t (belief t (yPrev t)) (W t) -
              D_stage t (yPrev t))) := rfl

/-- Full-horizon weak duality (`\eqref{NRDF-Lagrange-dual_fixed_parameters}`): for nonpositive
Lagrange multipliers `s₀ ≤ 0` and `∀ t, s t ≤ 0` and feasible channels `(W₀, W)`,
`horizonLagrangian` lower-bounds the sum of stagewise conditional mutual informations. -/
theorem horizonLagrangian_le_of_feasible {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (yPrev : (t : Fin n) → Y t.castSucc)
    {s₀ : ℝ} {s : Fin n → ℝ} (hs₀ : s₀ ≤ 0) (hs : ∀ t, s t ≤ 0)
    {D₀ : ℝ} {D_stage : (t : Fin n) → Y t.castSucc → ℝ}
    {W₀ : DiscreteChannel (X 0) (Y 0)}
    {W : (t : Fin n) → DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas₀ : expectedDistortion src.init W₀ (ρ 0) ≤ D₀)
    (hfeas : ∀ t, beliefCondDistortion src ρ t (belief t (yPrev t)) (W t) ≤ D_stage t (yPrev t)) :
    horizonLagrangian src ρ belief yPrev s₀ s D₀ D_stage W₀ W ≤
      stageMutualInfoNats src.init W₀ +
        ∑ t : Fin n, beliefCondMutualInfo src t (belief t (yPrev t)) (W t) := by
  rw [horizonLagrangian_def]
  have hpen₀ : 0 ≤ s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) :=
    mul_nonneg_of_nonpos_of_nonpos hs₀ (sub_nonpos.mpr hfeas₀)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
    sub_le_self (beliefCondMutualInfo src t (belief t (yPrev t)) (W t))
      (mul_nonneg_of_nonpos_of_nonpos (hs t) (sub_nonpos.mpr (hfeas t)))
  linarith

/-- Reverse stage index $n - 1 - \mathrm{rem} \in \mathrm{Fin}\,n$ for exact backward dynamic
programming. -/
def exactDPIdx (n rem : ℕ) (hrem : rem < n) : Fin n :=
  ⟨n - 1 - rem, by omega⟩

/-- Recursive backward continuous-belief DP value function parameterized by remaining steps `rem`
from the terminal stage `0` (`\eqref{DP-time-n}`, `\eqref{DP-time-t}`). -/
def exactDPValueByRem {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) :
    (rem : ℕ) → (hrem : rem < n) → Y (exactDPIdx n rem hrem).castSucc → ℝ
  | 0, hrem, yPrev =>
      let t := exactDPIdx n 0 hrem
      dpCostToGo src ρ t (belief t yPrev) (s t) (D_stage t yPrev) (fun _ ↦ 0)
  | rem + 1, hrem1, yPrev =>
      let t := exactDPIdx n (rem + 1) hrem1
      have ht : t.1 + 1 < n := by dsimp only [t, exactDPIdx]; omega
      let tNext : Fin n := ⟨t.1 + 1, ht⟩
      have hidx : tNext = exactDPIdx n rem (Nat.lt_of_succ_lt hrem1) := by
        ext; dsimp only [tNext, t, exactDPIdx]; omega
      dpCostToGo src ρ t (belief t yPrev) (s t) (D_stage t yPrev) fun yNext ↦
        exactDPValueByRem src ρ belief s D_stage rem (Nat.lt_of_succ_lt hrem1)
          (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) hidx) yNext)

/-- Exact continuous-belief backward dynamic programming value function
$R_{t+1}(D_{t+1}[y_t, P_{t+1}^o])$ for $t \in \mathrm{Fin}\,n$ (`\eqref{DP-time-n}`,
`\eqref{DP-time-t}`). -/
def exactDPValue {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (yPrev : Y t.castSucc) : ℝ :=
  have hrem : n - 1 - t.1 < n := by omega
  have hidx : exactDPIdx n (n - 1 - t.1) hrem = t := by ext; dsimp only [exactDPIdx]; omega
  exactDPValueByRem src ρ belief s D_stage (n - 1 - t.1) hrem
    (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) hidx.symm) yPrev)

private lemma exactDPValue_eq_byRem {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (rem : ℕ) (hrem : rem < n) (hm : n - 1 - t.1 = rem)
    (hi : exactDPIdx n rem hrem = t) (yPrev : Y t.castSucc) :
    exactDPValue src ρ belief s D_stage t yPrev =
      exactDPValueByRem src ρ belief s D_stage rem hrem
        (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) hi.symm) yPrev) := by
  dsimp only [exactDPValue]
  have hgen : ∀ (m : ℕ) (hm' : m = rem) (hrm : m < n) (him : exactDPIdx n m hrm = t),
      exactDPValueByRem src ρ belief s D_stage m hrm
          (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) him.symm) yPrev) =
        exactDPValueByRem src ρ belief s D_stage rem hrem
          (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) hi.symm) yPrev) := by
    rintro _ rfl hrm him; rfl
  exact hgen (n - 1 - t.1) hm (by omega) (by ext; dsimp only [exactDPIdx]; omega)

/-- Terminal Bellman equation `\eqref{DP-time-n}`: when $t = n - 1$ ($\neg(t + 1 < n)$),
`exactDPValue` reduces to `dpCostToGo` with zero terminal cost-to-go. -/
theorem exactDPValue_terminal {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (ht : ¬(t.1 + 1 < n)) (yPrev : Y t.castSucc) :
    exactDPValue src ρ belief s D_stage t yPrev =
      dpCostToGo src ρ t (belief t yPrev) (s t) (D_stage t yPrev) (fun _ ↦ 0) := by
  have hr : 0 < n := Nat.zero_lt_of_lt t.2
  have hi : exactDPIdx n 0 hr = t := by ext; dsimp only [exactDPIdx]; omega
  rw [exactDPValue_eq_byRem src ρ belief s D_stage t 0 hr (by omega) hi yPrev]
  have hgen : ∀ (t' : Fin n) (hi' : exactDPIdx n 0 hr = t') (y' : Y t'.castSucc),
      exactDPValueByRem src ρ belief s D_stage 0 hr
          (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) hi'.symm) y') =
        dpCostToGo src ρ t' (belief t' y') (s t') (D_stage t' y') (fun _ ↦ 0) := by
    intro t' hi' y'
    subst hi'
    rfl
  exact hgen t hi yPrev

/-- Backward Bellman recursion `\eqref{DP-time-t}`: when $t + 1 < n$, `exactDPValue` at stage
`t` equals `dpCostToGo` with continuation value `fun yNext ↦ exactDPValue ... ⟨t.1 + 1, ht⟩ yNext`.
-/
theorem exactDPValue_step {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (ht : t.1 + 1 < n) (yPrev : Y t.castSucc) :
    exactDPValue src ρ belief s D_stage t yPrev =
      dpCostToGo src ρ t (belief t yPrev) (s t) (D_stage t yPrev)
        (fun yNext ↦ exactDPValue src ρ belief s D_stage ⟨t.1 + 1, ht⟩ yNext) := by
  let rem := n - 1 - (t.1 + 1)
  have hr1 : rem + 1 < n := by dsimp only [rem]; omega
  have hr : rem < n := Nat.lt_of_succ_lt hr1
  have hi : exactDPIdx n (rem + 1) hr1 = t := by ext; dsimp only [exactDPIdx, rem]; omega
  rw [exactDPValue_eq_byRem src ρ belief s D_stage t (rem + 1) hr1 (by dsimp only [rem]; omega)
    hi yPrev]
  have hgen : ∀ (t' : Fin n) (ht' : t'.1 + 1 < n) (hi' : exactDPIdx n (rem + 1) hr1 = t')
      (y' : Y t'.castSucc),
      exactDPValueByRem src ρ belief s D_stage (rem + 1) hr1
          (cast (congrArg (fun j : Fin n ↦ Y j.castSucc) hi'.symm) y') =
        dpCostToGo src ρ t' (belief t' y') (s t') (D_stage t' y')
          (fun yNext ↦ exactDPValue src ρ belief s D_stage ⟨t'.1 + 1, ht'⟩ yNext) := by
    intro t' ht' hi' y'
    subst hi'
    dsimp only [exactDPValueByRem]
    congr 1
    ext yNext
    let tNext : Fin n := ⟨(exactDPIdx n (rem + 1) hr1).1 + 1, ht'⟩
    have hmNext : n - 1 - tNext.1 = rem := by dsimp only [tNext, exactDPIdx]; omega
    have hiNext : exactDPIdx n rem hr = tNext := by ext; dsimp only [tNext, exactDPIdx]; omega
    exact (exactDPValue_eq_byRem src ρ belief s D_stage tNext rem hr hmNext hiNext yNext).symm
  exact hgen t ht hi yPrev

/-- Stagewise Bellman upper bound at the terminal stage `¬(t.1 + 1 < n)`. -/
theorem exactDPValue_terminal_le_stageLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (ht : ¬(t.1 + 1 < n)) (yPrev : Y t.castSucc)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    exactDPValue src ρ belief s D_stage t yPrev ≤
      stageLagrangian src ρ t (belief t yPrev) (s t) (D_stage t yPrev) (fun _ ↦ 0) W := by
  rw [exactDPValue_terminal src ρ belief s D_stage t ht yPrev]
  exact dpCostToGo_le_stageLagrangian_univ src ρ t (belief t yPrev) (s t) (D_stage t yPrev) _ W

/-- Stagewise Bellman upper bound at an interior stage `ht : t.1 + 1 < n`. -/
theorem exactDPValue_step_le_stageLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (ht : t.1 + 1 < n) (yPrev : Y t.castSucc)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    exactDPValue src ρ belief s D_stage t yPrev ≤
      stageLagrangian src ρ t (belief t yPrev) (s t) (D_stage t yPrev)
        (fun yNext ↦ exactDPValue src ρ belief s D_stage ⟨t.1 + 1, ht⟩ yNext) W := by
  rw [exactDPValue_step src ρ belief s D_stage t ht yPrev]
  exact dpCostToGo_le_stageLagrangian_univ src ρ t (belief t yPrev) (s t) (D_stage t yPrev) _ W

/-- Unified Bellman inequality: for every stage `t : Fin n` and test channel `W`, `exactDPValue`
is upper-bounded by `stageLagrangian` evaluated with the one-step continuation value. -/
theorem exactDPValue_le_stageLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (t : Fin n) (yPrev : Y t.castSucc)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    exactDPValue src ρ belief s D_stage t yPrev ≤
      stageLagrangian src ρ t (belief t yPrev) (s t) (D_stage t yPrev)
        (fun yNext ↦
          if ht : t.1 + 1 < n then exactDPValue src ρ belief s D_stage ⟨t.1 + 1, ht⟩ yNext
          else 0) W := by
  by_cases ht : t.1 + 1 < n
  · simp only [ht, ↓reduceDIte]
    exact exactDPValue_step_le_stageLagrangian src ρ belief s D_stage t ht yPrev W
  · simp only [ht, ↓reduceDIte]
    exact exactDPValue_terminal_le_stageLagrangian src ρ belief s D_stage t ht yPrev W

/-- Initial-stage exact dynamic programming value $R_0(D_0)$ at $t = 0$ combining the initial
Lagrangian cost with expected `exactDPValue` at stage $t = 1$. -/
def exactDPInitialValue {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) : ℝ :=
  sInf (Set.range fun W₀ : DiscreteChannel (X 0) (Y 0) ↦
    stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) +
      ∑ x₀ : X 0, ∑ y₀ : Y 0,
        (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
          (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0))

/-- Definitional unfolding of `exactDPInitialValue`. -/
lemma exactDPInitialValue_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) :
    exactDPInitialValue src ρ belief s₀ s D₀ D_stage =
      sInf (Set.range fun W₀ : DiscreteChannel (X 0) (Y 0) ↦
        stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) +
          ∑ x₀ : X 0, ∑ y₀ : Y 0,
            (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
              (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0)) := rfl

private lemma bddBelow_range_initialObjective {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ) :
    BddBelow (Set.range fun W₀ : DiscreteChannel (X 0) (Y 0) ↦
      stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) +
        ∑ x₀ : X 0, ∑ y₀ : Y 0,
          (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
            (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0)) := by
  let f : X 0 → Y 0 → ℝ := fun x₀ y₀ ↦
    (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0) - s₀ * ρ 0 x₀ y₀
  refine ⟨s₀ * D₀ - ∑ x₀ : X 0, ∑ y₀ : Y 0, |f x₀ y₀|, ?_⟩
  rintro _ ⟨W₀, rfl⟩
  dsimp only
  have hmi : 0 ≤ stageMutualInfoNats src.init W₀ := stageMutualInfoNats_nonneg src.init W₀
  have hrew : stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) +
      ∑ x₀ : X 0, ∑ y₀ : Y 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
        (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0) =
      stageMutualInfoNats src.init W₀ + s₀ * D₀ +
        ∑ x₀ : X 0, ∑ y₀ : Y 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal * f x₀ y₀ := by
    rw [expectedDistortion_def, mul_sub]
    simp_rw [Finset.mul_sum, f]
    have hsub : (∑ x₀ : X 0, ∑ y₀ : Y 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
          (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0)) -
        ∑ x₀ : X 0, ∑ y₀ : Y 0, s₀ * ((src.init x₀).toReal * (W₀ x₀ y₀).toReal * ρ 0 x₀ y₀) =
        ∑ x₀ : X 0, ∑ y₀ : Y 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
          ((if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0) -
            s₀ * ρ 0 x₀ y₀) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  linarith [sum_mul_toReal_ge_neg_sum_abs src.init W₀ f]

/-- Forward marginal weight sequence $P_{t+1}(y_t)$ indexed by step $k < n$, induced by initial
channel `W₀`, observation-dependent step channels `W`, and fixed belief family `belief`. -/
def beliefInducedYMarginalByStep {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    (k : ℕ) → (hk : k < n) → PMF (Y (⟨k, hk⟩ : Fin n).castSucc)
  | 0, _ => channelOutputPMF src.init W₀
  | k + 1, hk1 =>
      have hk : k < n := Nat.lt_of_succ_lt hk1
      let t : Fin n := ⟨k, hk⟩
      let pPrev := beliefInducedYMarginalByStep src belief W₀ W k hk
      channelOutputPMF pPrev
        (fun yPrev ↦ channelOutputPMF (beliefPredictedInput src t (belief t yPrev)) (W t yPrev))

/-- Forward marginal weight distribution $P_t(y_{t-1})$ over `Y t.castSucc` induced by `W₀` and
`W` along the belief trajectory `belief`. -/
def beliefInducedYMarginal {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (t : Fin n) : PMF (Y t.castSucc) :=
  beliefInducedYMarginalByStep src belief W₀ W t.1 t.2

/-- Definitional unfolding of `beliefInducedYMarginal`. -/
lemma beliefInducedYMarginal_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (t : Fin n) :
    beliefInducedYMarginal src belief W₀ W t =
      beliefInducedYMarginalByStep src belief W₀ W t.1 t.2 := rfl

/-- Initial-stage formula for `beliefInducedYMarginal` at `t = 0`. -/
@[simp] lemma beliefInducedYMarginal_zero {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (h0 : 0 < n) :
    beliefInducedYMarginal src belief W₀ W ⟨0, h0⟩ = channelOutputPMF src.init W₀ := rfl

/-- One-step forward marginal propagation for `beliefInducedYMarginal`. -/
lemma beliefInducedYMarginal_succ {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ))
    (t : Fin n) (ht : t.1 + 1 < n) :
    beliefInducedYMarginal src belief W₀ W ⟨t.1 + 1, ht⟩ =
      channelOutputPMF (beliefInducedYMarginal src belief W₀ W t)
        (fun yPrev ↦ channelOutputPMF (beliefPredictedInput src t (belief t yPrev)) (W t yPrev)) :=
  rfl

/-- Marginal-weighted full-horizon Lagrangian averaging
`\eqref{NRDF-Lagrange-dual_fixed_parameters}` across `yPrev : Y t.castSucc` with weights
`beliefInducedYMarginal`. -/
def weightedHorizonLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  (stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀)) +
    ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
      (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
        (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
          s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) - D_stage t yPrev))

/-- Definitional unfolding of `weightedHorizonLagrangian`. -/
lemma weightedHorizonLagrangian_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    weightedHorizonLagrangian src ρ belief s₀ s D₀ D_stage W₀ W =
      (stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀)) +
        ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
            (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
              s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                D_stage t yPrev)) := rfl

/-- Weak duality for `weightedHorizonLagrangian` under nonpositive multipliers and stagewise
distortion feasibility. -/
theorem weightedHorizonLagrangian_le_of_feasible {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    {s₀ : ℝ} {s : Fin n → ℝ} (hs₀ : s₀ ≤ 0) (hs : ∀ t, s t ≤ 0)
    {D₀ : ℝ} {D_stage : (t : Fin n) → Y t.castSucc → ℝ}
    {W₀ : DiscreteChannel (X 0) (Y 0)}
    {W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas₀ : expectedDistortion src.init W₀ (ρ 0) ≤ D₀)
    (hfeas : ∀ (t : Fin n) (yPrev : Y t.castSucc),
      beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) ≤ D_stage t yPrev) :
    weightedHorizonLagrangian src ρ belief s₀ s D₀ D_stage W₀ W ≤
      stageMutualInfoNats src.init W₀ +
        ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
            beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) := by
  rw [weightedHorizonLagrangian_def]
  have hpen₀ : 0 ≤ s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) :=
    mul_nonneg_of_nonpos_of_nonpos hs₀ (sub_nonpos.mpr hfeas₀)
  have hsum :
      ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
            (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
              s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) - D_stage t yPrev)) ≤
        ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
            beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun yPrev _ ↦ ?_
    have hpent :
        0 ≤ s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) - D_stage t yPrev) :=
      mul_nonneg_of_nonpos_of_nonpos (hs t) (sub_nonpos.mpr (hfeas t yPrev))
    exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
  linarith

private lemma sum_toReal_mul_exactDPValue_le {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s : Fin n → ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    ∀ (rem : ℕ) (hrem : rem < n) (t : Fin n), exactDPIdx n rem hrem = t →
      ∑ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
            exactDPValue src ρ belief s D_stage t yPrev ≤
        ∑ j : Fin n, if t.1 ≤ j.1 then
          ∑ yPrev : Y j.castSucc,
            (beliefInducedYMarginal src belief W₀ W j yPrev).toReal *
              (beliefCondMutualInfo src j (belief j yPrev) (W j yPrev) -
                s j * (beliefCondDistortion src ρ j (belief j yPrev) (W j yPrev) -
                  D_stage j yPrev))
        else 0 := by
  intro rem
  induction rem with
  | zero =>
    rintro hrem _ rfl
    let t := exactDPIdx n 0 hrem
    have ht_not : ¬(t.1 + 1 < n) := by dsimp only [t, exactDPIdx]; omega
    have hleft :
        ∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              exactDPValue src ρ belief s D_stage t yPrev ≤
          ∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                  D_stage t yPrev)) := by
      refine Finset.sum_le_sum fun yPrev _ ↦ ?_
      have hle := exactDPValue_terminal_le_stageLagrangian src ρ belief s D_stage t ht_not yPrev
        (W t yPrev)
      rw [stageLagrangian_def] at hle
      simp only [mul_zero, Finset.sum_const_zero, add_zero] at hle
      exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    have hright :
        (∑ j : Fin n, if t.1 ≤ j.1 then
          ∑ yPrev : Y j.castSucc,
            (beliefInducedYMarginal src belief W₀ W j yPrev).toReal *
              (beliefCondMutualInfo src j (belief j yPrev) (W j yPrev) -
                s j * (beliefCondDistortion src ρ j (belief j yPrev) (W j yPrev) -
                  D_stage j yPrev))
        else 0) =
          ∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                  D_stage t yPrev)) := by
      rw [Finset.sum_eq_single t (fun j _ hjt ↦ ite_eq_right (fun hle ↦ hjt (Fin.ext (by
        dsimp only [t, exactDPIdx] at hle; omega)))) (fun hm ↦ absurd (Finset.mem_univ t) hm),
        ite_eq_left le_rfl]
    exact hleft.trans_eq hright.symm
  | succ rem ih =>
    rintro hrem1 _ rfl
    have hrem : rem < n := Nat.lt_of_succ_lt hrem1
    let t := exactDPIdx n (rem + 1) hrem1
    have ht : t.1 + 1 < n := by dsimp only [t, exactDPIdx]; omega
    let tNext : Fin n := ⟨t.1 + 1, ht⟩
    have htNext_eq : exactDPIdx n rem hrem = tNext := by
      ext; dsimp only [tNext, t, exactDPIdx]; omega
    have hstage :
        ∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              exactDPValue src ρ belief s D_stage t yPrev ≤
          (∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                  D_stage t yPrev))) +
            ∑ yNext : Y tNext.castSucc,
              (beliefInducedYMarginal src belief W₀ W tNext yNext).toReal *
                exactDPValue src ρ belief s D_stage tNext yNext := by
      have hterm : ∀ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              exactDPValue src ρ belief s D_stage t yPrev ≤
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                  D_stage t yPrev)) +
              (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
                ∑ yNext : Y t.succ,
                  (channelOutputPMF (beliefPredictedInput src t (belief t yPrev))
                    (W t yPrev) yNext).toReal *
                    exactDPValue src ρ belief s D_stage tNext yNext := fun yPrev ↦ by
        have hle := exactDPValue_step_le_stageLagrangian src ρ belief s D_stage t ht yPrev
          (W t yPrev)
        rw [stageLagrangian_def] at hle
        have hcont :
            (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
              (beliefPredictedInput src t (belief t yPrev) xNext).toReal *
                (W t yPrev xNext yNext).toReal *
                exactDPValue src ρ belief s D_stage tNext yNext) =
              ∑ yNext : Y t.succ,
                (channelOutputPMF (beliefPredictedInput src t (belief t yPrev))
                  (W t yPrev) yNext).toReal *
                  exactDPValue src ρ belief s D_stage tNext yNext := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun yNext _ ↦ ?_
          rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
        rw [hcont] at hle
        have hmul := mul_le_mul_of_nonneg_left hle
          (ENNReal.toReal_nonneg (a := beliefInducedYMarginal src belief W₀ W t yPrev))
        linarith
      calc ∑ yPrev : Y t.castSucc,
              (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
                exactDPValue src ρ belief s D_stage t yPrev
          ≤ ∑ yPrev : Y t.castSucc,
              ((beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
                (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                  s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                    D_stage t yPrev)) +
                (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
                  ∑ yNext : Y t.succ,
                    (channelOutputPMF (beliefPredictedInput src t (belief t yPrev))
                      (W t yPrev) yNext).toReal *
                      exactDPValue src ρ belief s D_stage tNext yNext) :=
            Finset.sum_le_sum fun yPrev _ ↦ hterm yPrev
        _ = (∑ yPrev : Y t.castSucc,
              (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
                (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                  s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                    D_stage t yPrev))) +
              ∑ yNext : Y tNext.castSucc,
                (beliefInducedYMarginal src belief W₀ W tNext yNext).toReal *
                  exactDPValue src ρ belief s D_stage tNext yNext := by
            rw [Finset.sum_add_distrib]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun yNext _ ↦ ?_
            rw [beliefInducedYMarginal_succ src belief W₀ W t ht, toReal_channelOutputPMF_apply,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun yPrev _ ↦ by ring
    have hsplit :
        (∑ j : Fin n, if t.1 ≤ j.1 then
          ∑ yPrev : Y j.castSucc,
            (beliefInducedYMarginal src belief W₀ W j yPrev).toReal *
              (beliefCondMutualInfo src j (belief j yPrev) (W j yPrev) -
                s j * (beliefCondDistortion src ρ j (belief j yPrev) (W j yPrev) -
                  D_stage j yPrev))
        else 0) =
          (∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                  D_stage t yPrev))) +
          ∑ j : Fin n, if tNext.1 ≤ j.1 then
            ∑ yPrev : Y j.castSucc,
              (beliefInducedYMarginal src belief W₀ W j yPrev).toReal *
                (beliefCondMutualInfo src j (belief j yPrev) (W j yPrev) -
                  s j * (beliefCondDistortion src ρ j (belief j yPrev) (W j yPrev) -
                    D_stage j yPrev))
          else 0 := by
      let g : Fin n → ℝ := fun j ↦
        ∑ yPrev : Y j.castSucc,
          (beliefInducedYMarginal src belief W₀ W j yPrev).toReal *
            (beliefCondMutualInfo src j (belief j yPrev) (W j yPrev) -
              s j * (beliefCondDistortion src ρ j (belief j yPrev) (W j yPrev) -
                D_stage j yPrev))
      change (∑ j : Fin n, if t.1 ≤ j.1 then g j else 0) =
        g t + ∑ j : Fin n, if tNext.1 ≤ j.1 then g j else 0
      have hg_t : g t = ∑ j : Fin n, if j = t then g j else 0 := by simp
      rw [hg_t, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjt : j = t
      · subst hjt
        have hnot : ¬(tNext.1 ≤ t.1) := by dsimp only [tNext]; omega
        simp [hnot]
      · have hne : j.1 ≠ t.1 := fun heq ↦ hjt (Fin.ext heq)
        by_cases hle : t.1 ≤ j.1
        · have hleNext : tNext.1 ≤ j.1 := by dsimp only [tNext]; omega
          simp [hjt, hle, hleNext]
        · have hnotNext : ¬(tNext.1 ≤ j.1) := by dsimp only [tNext]; omega
          simp [hjt, hle, hnotNext]
    calc ∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              exactDPValue src ρ belief s D_stage t yPrev
        ≤ (∑ yPrev : Y t.castSucc,
            (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
              (beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) -
                s t * (beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) -
                  D_stage t yPrev))) +
          ∑ yNext : Y tNext.castSucc,
            (beliefInducedYMarginal src belief W₀ W tNext yNext).toReal *
              exactDPValue src ρ belief s D_stage tNext yNext := hstage
      _ ≤ _ := by
          rw [hsplit]
          exact add_le_add le_rfl (ih hrem tNext htNext_eq)

/-- Backward DP global optimality upper bound: `exactDPInitialValue` lower-bounds
`weightedHorizonLagrangian` for every initial channel `W₀` and step channel family `W`. -/
theorem exactDPInitialValue_le_weightedHorizonLagrangian {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    (s₀ : ℝ) (s : Fin n → ℝ)
    (D₀ : ℝ) (D_stage : (t : Fin n) → Y t.castSucc → ℝ)
    (W₀ : DiscreteChannel (X 0) (Y 0))
    (W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)) :
    exactDPInitialValue src ρ belief s₀ s D₀ D_stage ≤
      weightedHorizonLagrangian src ρ belief s₀ s D₀ D_stage W₀ W := by
  have hinf :
      exactDPInitialValue src ρ belief s₀ s D₀ D_stage ≤
        stageMutualInfoNats src.init W₀ - s₀ * (expectedDistortion src.init W₀ (ρ 0) - D₀) +
          ∑ x₀ : X 0, ∑ y₀ : Y 0,
            (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
              (if h0 : 0 < n then exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ else 0) :=
    csInf_le (bddBelow_range_initialObjective src ρ belief s₀ s D₀ D_stage) ⟨W₀, rfl⟩
  refine hinf.trans ?_
  rw [weightedHorizonLagrangian_def]
  refine add_le_add le_rfl ?_
  by_cases h0 : 0 < n
  · simp only [h0, ↓reduceDIte]
    have hsum0 :
        (∑ x₀ : X 0, ∑ y₀ : Y 0,
            (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
              exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀) =
          ∑ y₀ : Y (⟨0, h0⟩ : Fin n).castSucc,
            (beliefInducedYMarginal src belief W₀ W ⟨0, h0⟩ y₀).toReal *
              exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
      have hpmf :
          beliefInducedYMarginal src belief W₀ W ⟨0, h0⟩ = channelOutputPMF src.init W₀ :=
        beliefInducedYMarginal_zero src belief W₀ W h0
      have hout :
          (∑ x₀ : X 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal) =
            (beliefInducedYMarginal src belief W₀ W ⟨0, h0⟩ y₀).toReal := by
        rw [← toReal_channelOutputPMF_apply src.init W₀ y₀]
        exact congrArg (fun p : PMF (Y 0) ↦ (p y₀).toReal) hpmf.symm
      calc (∑ x₀ : X 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal *
              exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀)
          = (∑ x₀ : X 0, (src.init x₀).toReal * (W₀ x₀ y₀).toReal) *
              exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ := (Finset.sum_mul _ _ _).symm
        _ = (beliefInducedYMarginal src belief W₀ W ⟨0, h0⟩ y₀).toReal *
              exactDPValue src ρ belief s D_stage ⟨0, h0⟩ y₀ := congrArg (· * _) hout
    rw [hsum0]
    have hrem : n - 1 < n := by omega
    have hidx0 : exactDPIdx n (n - 1) hrem = ⟨0, h0⟩ := by
      ext; dsimp only [exactDPIdx]; omega
    have htail := sum_toReal_mul_exactDPValue_le src ρ belief s D_stage W₀ W (n - 1) hrem
      ⟨0, h0⟩ hidx0
    exact htail.trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp)
  · simp only [h0, ↓reduceDIte, Finset.sum_const_zero, mul_zero]
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp

/-- Weak-duality rate bound for exact backward DP: for nonpositive Lagrange multipliers and any
distortion-feasible `(W₀, W)`, `exactDPInitialValue` lower-bounds the marginal-weighted total
conditional mutual information. -/
theorem exactDPInitialValue_le_rate_of_feasible {n : ℕ} {X Y : Fin (n + 1) → Type*}
    [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Nonempty (Y t)]
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (belief : (t : Fin n) → Y t.castSucc → PMF (X t.castSucc))
    {s₀ : ℝ} {s : Fin n → ℝ} (hs₀ : s₀ ≤ 0) (hs : ∀ t, s t ≤ 0)
    {D₀ : ℝ} {D_stage : (t : Fin n) → Y t.castSucc → ℝ}
    {W₀ : DiscreteChannel (X 0) (Y 0)}
    {W : (t : Fin n) → Y t.castSucc → DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas₀ : expectedDistortion src.init W₀ (ρ 0) ≤ D₀)
    (hfeas : ∀ (t : Fin n) (yPrev : Y t.castSucc),
      beliefCondDistortion src ρ t (belief t yPrev) (W t yPrev) ≤ D_stage t yPrev) :
    exactDPInitialValue src ρ belief s₀ s D₀ D_stage ≤
      stageMutualInfoNats src.init W₀ +
        ∑ t : Fin n, ∑ yPrev : Y t.castSucc,
          (beliefInducedYMarginal src belief W₀ W t yPrev).toReal *
            beliefCondMutualInfo src t (belief t yPrev) (W t yPrev) :=
  (exactDPInitialValue_le_weightedHorizonLagrangian src ρ belief s₀ s D₀ D_stage W₀ W).trans
    (weightedHorizonLagrangian_le_of_feasible src ρ belief hs₀ hs hfeas₀ hfeas)

end HorizonLagrangianAndExactDP

end Papers.arxiv_2411_11698

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.ProximalSubproblem

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# NPG Method with Average Line Search and Subsequential Convergence

This module formalizes Algorithm 3.1 (the nonmonotone proximal gradient method with Zhang–Hager
average line search), its well-definedness, basic descent and convergence properties
(Proposition 3.3), the scaled step-length vanishing lemma (Lemma 3.4), local stepsize boundedness
on closed balls (Lemma 3.5), and subsequential M-stationarity (Theorem 3.6) from Section 3 of
`NMG.tex`, proved under standard Lean axioms.

## Main declarations

- **Algorithm 3.1 and well-definedness**:
  - `Papers.«arxiv-2411.19256».AvgNPGSeq`, `AvgNPGSeq.γ`, `AvgNPGSeq.γ_def`, `AvgNPGSeq.γ_apply`,
    `AvgNPGSeq.γMin_le_γ`, `AvgNPGSeq.γ_pos`, `AvgNPGSeq.pMin_pos`, `AvgNPGSeq.p_pos`,
    `AvgNPGSeq.p_le_one`, `AvgNPGSeq.x_mem_effDom_g`, `AvgNPGSeq.x_min`,
  - `Papers.«arxiv-2411.19256».exists_avgNPGSeq`.
- **Proposition 3.3 (descent, sublevel set, value limits, vanishing step lengths)**:
  - `AvgNPGSeq.phi_descent_sandwich`, `AvgNPGSeq.phi_antitone`, `AvgNPGSeq.q_le_phi`,
    `AvgNPGSeq.mem_sublevelSet`, `AvgNPGSeq.exists_limit_q_and_phi`,
    `AvgNPGSeq.tendsto_norm_sub_zero`.
- **Lemmas 3.4–3.5 and Theorem 3.6 (subsequential M-stationarity)**:
  - `AvgNPGSeq.tendsto_gamma_mul_norm_sub_zero`,
  - `AvgNPGSeq.exists_gamma_bound_on_ball`,
  - `AvgNPGSeq.isMStationaryPoint_and_limit_of_subseq`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Section 3, Algorithm 3.1 (`\label{Alg:NonMonotoneProxGrad}`, lines 393–421) and well-definedness
  (line 438): `AvgNPGSeq`, `exists_avgNPGSeq`.
- Proposition 3.3 (`\label{Prof:Nonresults}`, lines 476–510): `phi_descent_sandwich`,
  `phi_antitone`, `q_le_phi`, `mem_sublevelSet`, `exists_limit_q_and_phi`,
  `tendsto_norm_sub_zero`.
- Lemma 3.4 (`\label{Lem:tools}`, lines 541–614): `tendsto_gamma_mul_norm_sub_zero`.
- Lemma 3.5 (`\label{Lem:stepsize is bounded somewhere}`, lines 616–618):
  `exists_gamma_bound_on_ball`.
- Theorem 3.6 (`\label{Thm:M-sta}`, lines 636–654): `isMStationaryPoint_and_limit_of_subseq`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Algorithm 3.1: Nonmonotone Proximal Gradient Sequence with Average Line Search -/

/-- An execution sequence of the nonmonotone proximal gradient method with Zhang–Hager average
line search for minimizing `compositeObj f g`. -/
structure AvgNPGSeq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (f : X → ℝ) (g : X → EReal) where
  /-- Backtracking growth factor `τ > 1`. -/
  τ : ℝ
  /-- Positivity/growth condition `1 < τ`. -/
  hτ : 1 < τ
  /-- Lower bound `γMin > 0` for the initial trial proximal parameters `γ0 k`. -/
  γMin : ℝ
  /-- Upper bound `γMax` for the initial trial proximal parameters `γ0 k`. -/
  γMax : ℝ
  /-- Strict positivity of `γMin`. -/
  hγMin : 0 < γMin
  /-- Ordering `γMin ≤ γMax`. -/
  hγLe : γMin ≤ γMax
  /-- Sufficient decrease constant `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Range constraint `δ ∈ Set.Ioo 0 1`. -/
  hδ : δ ∈ Set.Ioo 0 1
  /-- Lower bound `pMin ∈ [4/5, 1]` on the averaging weights `p k`. -/
  pMin : ℝ
  /-- Range constraint `pMin ∈ Set.Icc (4 / 5) 1`. -/
  hpMin : pMin ∈ Set.Icc (4 / 5 : ℝ) 1
  /-- Averaging weight sequence `p k ∈ [pMin, 1]`. -/
  p : ℕ → ℝ
  /-- Range constraint `p k ∈ Set.Icc pMin 1` for all `k`. -/
  hp : ∀ k, p k ∈ Set.Icc pMin 1
  /-- Iterate sequence `x k`. -/
  x : ℕ → X
  /-- Initial point feasibility `x 0 ∈ effDom (compositeObj f g)`. -/
  hx0 : x 0 ∈ effDom (compositeObj f g)
  /-- Averaged merit sequence `Φ k`. -/
  Φ : ℕ → ℝ
  /-- Merit initialization `Φ 0 = (compositeObj f g (x 0)).toReal`. -/
  hΦ0 : Φ 0 = (compositeObj f g (x 0)).toReal
  /-- Initial trial proximal parameter sequence `γ0 k ∈ [γMin, γMax]`. -/
  γ0 : ℕ → ℝ
  /-- Range constraint `γ0 k ∈ Set.Icc γMin γMax` for all `k`. -/
  hγ0 : ∀ k, γ0 k ∈ Set.Icc γMin γMax
  /-- Trial subproblem minimizers `trial k i` at outer iteration `k` and backtracking index `i`. -/
  trial : ℕ → ℕ → X
  /-- Subproblem optimality of `trial k i` for `proxLinearModel f g (x k) (τ ^ i * γ0 k)`. -/
  htrial_min : ∀ k i, IsMinOn (proxLinearModel f g (x k) (τ ^ i * γ0 k)) Set.univ (trial k i)
  /-- Terminal (minimal accepted) backtracking index `backtrack k` at iteration `k`. -/
  backtrack : ℕ → ℕ
  /-- Accepted iterate `x (k + 1) = trial k (backtrack k)`. -/
  hx_succ : ∀ k, x (k + 1) = trial k (backtrack k)
  /-- Acceptance criterion at the terminal backtracking index `backtrack k`. -/
  haccept : ∀ k, (compositeObj f g (x (k + 1))).toReal ≤
    Φ k - δ * ((τ ^ backtrack k * γ0 k) / 2) * ‖x (k + 1) - x k‖ ^ 2
  /-- Rejection of all strictly smaller backtracking indices `i < backtrack k`. -/
  hreject : ∀ k i, i < backtrack k →
    Φ k - δ * ((τ ^ i * γ0 k) / 2) * ‖trial k i - x k‖ ^ 2 < (compositeObj f g (trial k i)).toReal
  /-- Averaged merit recursion `Φ (k + 1) = (1 - p k) * Φ k + p k * q(x (k + 1))`. -/
  hΦ_succ : ∀ k, Φ (k + 1) = (1 - p k) * Φ k + p k * (compositeObj f g (x (k + 1))).toReal

section AvgNPGSeqBasic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

namespace AvgNPGSeq

/-- Accepted proximal parameter `γ k = τ ^ (backtrack k) * γ0 k` at iteration `k`. -/
def γ (S : AvgNPGSeq f g) (k : ℕ) : ℝ :=
  S.τ ^ S.backtrack k * S.γ0 k

/-- Definitional unfolding of `AvgNPGSeq.γ`. -/
theorem γ_def (S : AvgNPGSeq f g) :
    S.γ = fun k ↦ S.τ ^ S.backtrack k * S.γ0 k := by rfl

/-- Pointwise evaluation of `AvgNPGSeq.γ`. -/
@[simp, grind =]
theorem γ_apply (S : AvgNPGSeq f g) (k : ℕ) :
    S.γ k = S.τ ^ S.backtrack k * S.γ0 k := by rfl

/-- The accepted proximal parameter `S.γ k` is uniformly bounded below by `S.γMin`. -/
theorem γMin_le_γ (S : AvgNPGSeq f g) (k : ℕ) : S.γMin ≤ S.γ k := by
  rw [S.γ_apply]
  have hpow : (1 : ℝ) ≤ S.τ ^ S.backtrack k := one_le_pow₀ S.hτ.le
  have hγ0 : S.γMin ≤ S.γ0 k := (S.hγ0 k).1
  calc S.γMin = 1 * S.γMin := (one_mul _).symm
    _ ≤ S.τ ^ S.backtrack k * S.γ0 k := mul_le_mul hpow hγ0 S.hγMin.le (zero_le_one.trans hpow)

/-- The accepted proximal parameter `S.γ k` is strictly positive for every `k`. -/
theorem γ_pos (S : AvgNPGSeq f g) (k : ℕ) : 0 < S.γ k :=
  lt_of_lt_of_le S.hγMin (S.γMin_le_γ k)

/-- The averaging lower bound `S.pMin` is strictly positive. -/
theorem pMin_pos (S : AvgNPGSeq f g) : 0 < S.pMin := by
  have h := S.hpMin.1
  linarith

/-- Every averaging weight `S.p k` is strictly positive. -/
theorem p_pos (S : AvgNPGSeq f g) (k : ℕ) : 0 < S.p k :=
  lt_of_lt_of_le S.pMin_pos (S.hp k).1

/-- Every averaging weight `S.p k` satisfies `S.p k ≤ 1`. -/
theorem p_le_one (S : AvgNPGSeq f g) (k : ℕ) : S.p k ≤ 1 :=
  (S.hp k).2

/-- Every iterate `S.x k` lies in `effDom g`. -/
theorem x_mem_effDom_g (S : AvgNPGSeq f g) : ∀ k, S.x k ∈ effDom g := by
  intro k
  induction k with
  | zero => exact mem_effDom_compositeObj_iff.1 S.hx0
  | succ k ih =>
    rw [S.hx_succ k]
    exact mem_effDom_of_isMinOn_proxLinearModel ih (S.htrial_min k (S.backtrack k))

/-- Every iterate `S.x (k + 1)` globally minimizes `proxLinearModel f g (S.x k) (S.γ k)`. -/
theorem x_min (S : AvgNPGSeq f g) (k : ℕ) :
    IsMinOn (proxLinearModel f g (S.x k) (S.γ k)) Set.univ (S.x (k + 1)) := by
  rw [S.γ_apply, S.hx_succ k]
  exact S.htrial_min k (S.backtrack k)

/-- Acceptance criterion rewritten in terms of `S.γ k`. -/
theorem accept_le (S : AvgNPGSeq f g) (k : ℕ) :
    (compositeObj f g (S.x (k + 1))).toReal ≤
      S.Φ k - S.δ * (S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
  rw [S.γ_apply]
  exact S.haccept k

end AvgNPGSeq

/-! ### 2. Well-Definedness of Algorithm 3.1 -/

/-- Well-definedness of the average-line-search nonmonotone proximal gradient method: in a
finite-dimensional real Hilbert space under `ProxGradAssumptions f g`, for any valid parameters
`τ, γMin, γMax, δ, pMin, p, γ0` and initial point `x0 ∈ effDom (compositeObj f g)`, there exists
an infinite execution trace `S : AvgNPGSeq f g` matching all prescribed parameters and `x0`. -/
theorem exists_avgNPGSeq [FiniteDimensional ℝ X] {f : X → ℝ} {g : X → EReal}
    (hAss : ProxGradAssumptions f g) {τ γMin γMax δ pMin : ℝ} {p γ0 : ℕ → ℝ} {x0 : X}
    (hτ : 1 < τ) (hγMin : 0 < γMin) (hγLe : γMin ≤ γMax) (hδ : δ ∈ Set.Ioo 0 1)
    (hpMin : pMin ∈ Set.Icc (4 / 5 : ℝ) 1) (hp : ∀ k, p k ∈ Set.Icc pMin 1)
    (hγ0 : ∀ k, γ0 k ∈ Set.Icc γMin γMax) (hx0 : x0 ∈ effDom (compositeObj f g)) :
    ∃ S : AvgNPGSeq f g,
      S.τ = τ ∧ S.γMin = γMin ∧ S.γMax = γMax ∧ S.δ = δ ∧
      S.pMin = pMin ∧ S.p = p ∧ S.γ0 = γ0 ∧ S.x 0 = x0 := by
  classical
  let State := { st : X × ℝ //
    st.1 ∈ effDom (compositeObj f g) ∧ (compositeObj f g st.1).toReal ≤ st.2 }
  have hγ0_pos : ∀ k, 0 < γ0 k := fun k ↦ lt_of_lt_of_le hγMin (hγ0 k).1
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  let trialAt : ℕ → State → ℕ → X := fun k s i ↦
    Classical.choose (exists_isMinOn_proxLinearModel hAss
      (mem_effDom_compositeObj_iff.1 s.2.1) (mul_pos (pow_pos hτ_pos i) (hγ0_pos k)))
  have htrialAt_min : ∀ k (s : State) i,
      IsMinOn (proxLinearModel f g s.1.1 (τ ^ i * γ0 k)) Set.univ (trialAt k s i) :=
    fun k s i ↦ (Classical.choose_spec (exists_isMinOn_proxLinearModel hAss
      (mem_effDom_compositeObj_iff.1 s.2.1) (mul_pos (pow_pos hτ_pos i) (hγ0_pos k)))).2
  have hex_bt : ∀ k (s : State), ∃ i : ℕ,
      (compositeObj f g (trialAt k s i)).toReal ≤
        s.1.2 - δ * ((τ ^ i * γ0 k) / 2) * ‖trialAt k s i - s.1.1‖ ^ 2 :=
    fun k s ↦ exists_backtracking_step hAss hτ (hγ0_pos k) hδ s.2.1 s.2.2 (htrialAt_min k s)
  let btAt : ℕ → State → ℕ := fun k s ↦ Nat.find (hex_bt k s)
  have hbtAt_acc : ∀ k (s : State),
      (compositeObj f g (trialAt k s (btAt k s))).toReal ≤
        s.1.2 - δ * ((τ ^ btAt k s * γ0 k) / 2) * ‖trialAt k s (btAt k s) - s.1.1‖ ^ 2 :=
    fun k s ↦ Nat.find_spec (hex_bt k s)
  have hbtAt_rej : ∀ k (s : State) i, i < btAt k s →
      s.1.2 - δ * ((τ ^ i * γ0 k) / 2) * ‖trialAt k s i - s.1.1‖ ^ 2 <
        (compositeObj f g (trialAt k s i)).toReal :=
    fun k s i hi ↦ not_le.1 (Nat.find_min (hex_bt k s) hi)
  let stepState : ℕ → State → State := fun k s ↦
    let xNext := trialAt k s (btAt k s)
    let ΦNext := (1 - p k) * s.1.2 + p k * (compositeObj f g xNext).toReal
    ⟨(xNext, ΦNext), by
      have hxNext_dom : xNext ∈ effDom (compositeObj f g) :=
        mem_effDom_compositeObj_iff.2 (mem_effDom_of_isMinOn_proxLinearModel
          (mem_effDom_compositeObj_iff.1 s.2.1) (htrialAt_min k s (btAt k s)))
      have hacc := hbtAt_acc k s
      have hpen_nn : 0 ≤ δ * ((τ ^ btAt k s * γ0 k) / 2) * ‖xNext - s.1.1‖ ^ 2 := by
        have h1 : 0 < δ := hδ.1
        have h2 : 0 < τ ^ btAt k s * γ0 k := mul_pos (pow_pos hτ_pos _) (hγ0_pos k)
        positivity
      have hq_le_Φ : (compositeObj f g xNext).toReal ≤ s.1.2 := by linarith
      have h1mp_nn : 0 ≤ 1 - p k := sub_nonneg.2 (hp k).2
      have hq_le_ΦNext : (compositeObj f g xNext).toReal ≤ ΦNext := by
        dsimp only [ΦNext]
        nlinarith
      exact ⟨hxNext_dom, hq_le_ΦNext⟩⟩
  let st : ℕ → State := Nat.rec ⟨(x0, (compositeObj f g x0).toReal), ⟨hx0, le_rfl⟩⟩ stepState
  refine ⟨⟨τ, hτ, γMin, γMax, hγMin, hγLe, δ, hδ, pMin, hpMin, p, hp,
    fun k ↦ (st k).1.1, hx0, fun k ↦ (st k).1.2, rfl, γ0, hγ0,
    fun k ↦ trialAt k (st k), fun k i ↦ htrialAt_min k (st k) i,
    fun k ↦ btAt k (st k), fun _ ↦ rfl, fun k ↦ hbtAt_acc k (st k),
    fun k i hi ↦ hbtAt_rej k (st k) i hi, fun _ ↦ rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Proposition 3.3: Merit Descent, Sublevel Set, Value Limits, and Vanishing Steps -/

namespace AvgNPGSeq

/-- Two-sided descent sandwich for the averaged merit `S.Φ (k + 1)` between
`(compositeObj f g (S.x (k + 1))).toReal` and `S.Φ k`. -/
theorem phi_descent_sandwich (S : AvgNPGSeq f g) (k : ℕ) :
    (compositeObj f g (S.x (k + 1))).toReal +
        S.δ * ((1 - S.p k) * S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ S.Φ (k + 1) ∧
      S.Φ (k + 1) ≤ S.Φ k - S.δ * (S.p k * S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
  have hacc := S.accept_le k
  have hΦ := S.hΦ_succ k
  have h1mp : 0 ≤ 1 - S.p k := sub_nonneg.2 (S.p_le_one k)
  have hp_nn : 0 ≤ S.p k := (S.p_pos k).le
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hacc h1mp
    linarith [show S.δ * ((1 - S.p k) * S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 =
      (1 - S.p k) * (S.δ * (S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2) by ring]
  · have hmul := mul_le_mul_of_nonneg_left hacc hp_nn
    linarith [show S.δ * (S.p k * S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 =
      S.p k * (S.δ * (S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2) by ring]

/-- The averaged merit sequence `S.Φ` is monotonically nonincreasing (`Antitone`). -/
theorem phi_antitone (S : AvgNPGSeq f g) : Antitone S.Φ := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hle := (S.phi_descent_sandwich k).2
  have hpen : 0 ≤ S.δ * (S.p k * S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
    have hδ := S.hδ.1; have hp := S.p_pos k; have hγ := S.γ_pos k; positivity
  linarith

/-- The objective value `(compositeObj f g (S.x k)).toReal` is bounded above by `S.Φ k` for all
`k`. -/
theorem q_le_phi (S : AvgNPGSeq f g) : ∀ k, (compositeObj f g (S.x k)).toReal ≤ S.Φ k := by
  intro k
  cases k with
  | zero => rw [S.hΦ0]
  | succ k =>
    have hle := (S.phi_descent_sandwich k).1
    have hpen : 0 ≤ S.δ * ((1 - S.p k) * S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
      have hδ := S.hδ.1; have h1mp : 0 ≤ 1 - S.p k := sub_nonneg.2 (S.p_le_one k)
      have hγ := S.γ_pos k; positivity
    linarith

private lemma g_eq_bot_of_g_zero_eq_bot (S : AvgNPGSeq f g) (hbot0 : g (S.x 0) = ⊥) :
    ∀ k, g (S.x k) = ⊥ := by
  intro k
  induction k with
  | zero => exact hbot0
  | succ k ih =>
    have hmin : proxLinearModel f g (S.x k) (S.γ k) (S.x (k + 1)) ≤
        proxLinearModel f g (S.x k) (S.γ k) (S.x k) := S.x_min k (Set.mem_univ (S.x k))
    rw [proxLinearModel_self, compositeObj_apply, ih, EReal.add_bot] at hmin
    by_contra hne
    exact proxLinearModel_ne_bot_of_ne_bot hne (le_bot_iff.1 hmin)

/-- Every iterate `S.x k` remains in the initial sublevel set
`sublevelSet (compositeObj f g) (S.x 0)`. -/
theorem mem_sublevelSet (S : AvgNPGSeq f g) :
    ∀ k, S.x k ∈ sublevelSet (compositeObj f g) (S.x 0) := by
  intro k
  have hxk_dom : S.x k ∈ effDom (compositeObj f g) :=
    mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g k)
  rw [mem_sublevelSet_iff]
  refine ⟨hxk_dom, ?_⟩
  by_cases hbot0 : g (S.x 0) = ⊥
  · rw [compositeObj_apply, S.g_eq_bot_of_g_zero_eq_bot hbot0 k, EReal.add_bot]
    exact bot_le
  · by_cases hbotk : g (S.x k) = ⊥
    · rw [compositeObj_apply, hbotk, EReal.add_bot]
      exact bot_le
    · have hq0_ne_top : compositeObj f g (S.x 0) ≠ ⊤ := mem_effDom_iff_ne_top.1 S.hx0
      have hqk_ne_top : compositeObj f g (S.x k) ≠ ⊤ := mem_effDom_iff_ne_top.1 hxk_dom
      have hq0_ne_bot : compositeObj f g (S.x 0) ≠ ⊥ := compositeObj_ne_bot_of_ne_bot hbot0
      have hqk_ne_bot : compositeObj f g (S.x k) ≠ ⊥ := compositeObj_ne_bot_of_ne_bot hbotk
      rw [← EReal.coe_toReal hqk_ne_top hqk_ne_bot, ← EReal.coe_toReal hq0_ne_top hq0_ne_bot,
        EReal.coe_le_coe_iff]
      exact (S.q_le_phi k).trans ((S.phi_antitone (Nat.zero_le k)).trans_eq S.hΦ0)

/-- Under `ProxGradAssumptions f g`, both `(compositeObj f g (S.x k)).toReal` and `S.Φ k` converge
to a common finite limit `qStar ≥ sInf ((fun x ↦ (compositeObj f g x).toReal) '' effDom g)`. -/
theorem exists_limit_q_and_phi (S : AvgNPGSeq f g) (hAss : ProxGradAssumptions f g) :
    ∃ qStar : ℝ,
      sInf ((fun x ↦ (compositeObj f g x).toReal) '' effDom g) ≤ qStar ∧
      Tendsto (fun k ↦ (compositeObj f g (S.x k)).toReal) atTop (𝓝 qStar) ∧
      Tendsto S.Φ atTop (𝓝 qStar) := by
  let qInf : ℝ := sInf ((fun x ↦ (compositeObj f g x).toReal) '' effDom g)
  have hΦ_ge : ∀ k, qInf ≤ S.Φ k := fun k ↦
    (csInf_le hAss.bddBelow_q ⟨S.x k, S.x_mem_effDom_g k, rfl⟩).trans (S.q_le_phi k)
  have hbdd : BddBelow (Set.range S.Φ) := ⟨qInf, by rintro _ ⟨k, rfl⟩; exact hΦ_ge k⟩
  let qStar : ℝ := ⨅ k, S.Φ k
  have hΦ_lim : Tendsto S.Φ atTop (𝓝 qStar) := tendsto_atTop_ciInf S.phi_antitone hbdd
  have hqInf_le : qInf ≤ qStar := le_ciInf hΦ_ge
  have hΦ_succ_lim : Tendsto (fun k ↦ S.Φ (k + 1)) atTop (𝓝 qStar) :=
    hΦ_lim.comp (tendsto_add_atTop_nat 1)
  have hlo_lim : Tendsto (fun k ↦ S.Φ k - (S.Φ k - S.Φ (k + 1)) / S.pMin) atTop (𝓝 qStar) := by
    have h1 := hΦ_lim.sub ((hΦ_lim.sub hΦ_succ_lim).div_const S.pMin)
    simpa [sub_self, zero_div, sub_zero] using h1
  have hq_succ_lim : Tendsto (fun k ↦ (compositeObj f g (S.x (k + 1))).toReal) atTop (𝓝 qStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hΦ_succ_lim (fun k ↦ ?_)
      (fun k ↦ S.q_le_phi (k + 1))
    have hdiff_nn : 0 ≤ S.Φ k - (compositeObj f g (S.x (k + 1))).toReal := by
      linarith [S.q_le_phi (k + 1), S.phi_antitone (Nat.le_succ k)]
    have hmul : S.pMin * (S.Φ k - (compositeObj f g (S.x (k + 1))).toReal) ≤
        S.Φ k - S.Φ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_right (S.hp k).1 hdiff_nn
      have h2 : S.p k * (S.Φ k - (compositeObj f g (S.x (k + 1))).toReal) =
          S.Φ k - S.Φ (k + 1) := by
        linarith [S.hΦ_succ k]
      linarith
    have hdiv : S.Φ k - (compositeObj f g (S.x (k + 1))).toReal ≤
        (S.Φ k - S.Φ (k + 1)) / S.pMin :=
      (le_div_iff₀ S.pMin_pos).2 (by linarith)
    linarith
  have hq_lim : Tendsto (fun k ↦ (compositeObj f g (S.x k)).toReal) atTop (𝓝 qStar) :=
    (tendsto_add_atTop_iff_nat 1).1 hq_succ_lim
  exact ⟨qStar, hqInf_le, hq_lim, hΦ_lim⟩

/-- Under `ProxGradAssumptions f g`, consecutive step norms vanish:
`‖S.x (k + 1) - S.x k‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_sub_zero (S : AvgNPGSeq f g) (hAss : ProxGradAssumptions f g) :
    Tendsto (fun k ↦ ‖S.x (k + 1) - S.x k‖) atTop (𝓝 0) := by
  obtain ⟨qStar, _, _, hΦ_lim⟩ := S.exists_limit_q_and_phi hAss
  let c : ℝ := S.δ * (S.pMin * S.γMin / 2)
  have hc_pos : 0 < c := by
    have hδ : 0 < S.δ := S.hδ.1
    have hp : 0 < S.pMin := S.pMin_pos
    have hγ : 0 < S.γMin := S.hγMin
    positivity
  have hsq_lim : Tendsto (fun k ↦ ‖S.x (k + 1) - S.x k‖ ^ 2) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun k ↦ (S.Φ k - S.Φ (k + 1)) / c) atTop (𝓝 0) := by
      have h1 := (hΦ_lim.sub (hΦ_lim.comp (tendsto_add_atTop_nat 1))).div_const c
      simpa [sub_self, zero_div] using h1
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hrhs_lim
    have hdesc := (S.phi_descent_sandwich k).2
    have hcoeff : c ≤ S.δ * (S.p k * S.γ k / 2) := by
      have hprod : S.pMin * S.γMin ≤ S.p k * S.γ k :=
        mul_le_mul (S.hp k).1 (S.γMin_le_γ k) S.hγMin.le (S.p_pos k).le
      have hdiv : S.pMin * S.γMin / 2 ≤ S.p k * S.γ k / 2 :=
        div_le_div_of_nonneg_right hprod zero_le_two
      exact mul_le_mul_of_nonneg_left hdiv S.hδ.1.le
    have hmul : c * ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ S.Φ k - S.Φ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖S.x (k + 1) - S.x k‖)
      linarith
    exact (le_div_iff₀ hc_pos).2 (by linarith)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-! ### 4. Lemmas 3.4–3.5 and Theorem 3.6: Subsequential M-Stationarity -/

private lemma norm_sub_le_of_proxLinearModel_coercive {a xk xHat : X} {β q₀ γHat M₁ M₂ ρ : ℝ}
    (hbot : ∀ z, g z ≠ ⊥) (haff : ∀ x, (((⟪a, x⟫ + β : ℝ) : EReal) ≤ g x))
    (hxk : xk ∈ effDom g) (hqle : (compositeObj f g xk).toReal ≤ q₀)
    (hM₁ : ‖gradient f xk + a‖ ≤ M₁) (hM₁pos : 0 < M₁)
    (hM₂ : |f xk| + |⟪a, xk⟫| ≤ M₂) (hM₂pos : 0 < M₂) (hρ : 0 < ρ)
    (hγ : 2 * M₁ / ρ + 2 * (|q₀| + M₂ + |β| + 1) / ρ ^ 2 + 1 < γHat)
    (hmin : IsMinOn (proxLinearModel f g xk γHat) Set.univ xHat) :
    ‖xHat - xk‖ ≤ ρ := by
  let C₂ : ℝ := |q₀| + M₂ + |β| + 1
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; linarith [abs_nonneg q₀, abs_nonneg β]
  have hxHat_dom : xHat ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin
  have hsub := proxLinearModel_step_le_zero_of_isMinOn hbot hxk hmin
  have haff_real : ⟪a, xHat⟫ + β ≤ (g xHat).toReal := by
    have hle := haff xHat
    rwa [← EReal.coe_toReal (mem_effDom_iff_ne_top.1 hxHat_dom) (hbot xHat),
      EReal.coe_le_coe_iff] at hle
  have hg_xk_le : (g xk).toReal ≤ q₀ - f xk := by
    rw [toReal_compositeObj (hbot xk) (mem_effDom_iff_ne_top.1 hxk)] at hqle; linarith
  have hquad : (γHat / 2) * ‖xHat - xk‖ ^ 2 ≤ M₁ * ‖xHat - xk‖ + C₂ := by
    have hsplit : ⟪gradient f xk, xHat - xk⟫ + ⟪a, xHat⟫ =
        ⟪gradient f xk + a, xHat - xk⟫ + ⟪a, xk⟫ := by
      rw [inner_add_left, inner_sub_right, inner_sub_right]; ring
    have hcs : -M₁ * ‖xHat - xk‖ ≤ ⟪gradient f xk + a, xHat - xk⟫ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f xk + a) (xHat - xk))
      have h2 := mul_le_mul_of_nonneg_right hM₁ (norm_nonneg (xHat - xk)); linarith
    have hC₂_bound : q₀ - f xk - ⟪a, xk⟫ - β ≤ C₂ := by
      dsimp [C₂]; linarith [le_abs_self q₀, neg_le_abs (f xk), neg_le_abs ⟪a, xk⟫, neg_le_abs β]
    linarith
  by_contra hnorm_gt
  push Not at hnorm_gt
  have h1 : M₁ * ‖xHat - xk‖ < (M₁ / ρ) * ‖xHat - xk‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hnorm_gt (div_pos hM₁pos hρ)
    have hcancel : (M₁ / ρ) * ρ = M₁ := by field_simp [hρ.ne']
    have hmul2 := mul_lt_mul_of_pos_right (by linarith : M₁ < (M₁ / ρ) * ‖xHat - xk‖)
      (hρ.trans hnorm_gt)
    linarith [show (M₁ / ρ) * ‖xHat - xk‖ * ‖xHat - xk‖ = (M₁ / ρ) * ‖xHat - xk‖ ^ 2 by ring]
  have h2 : C₂ < (C₂ / ρ ^ 2) * ‖xHat - xk‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left (by nlinarith : ρ ^ 2 < ‖xHat - xk‖ ^ 2)
      (div_pos hC₂_pos (sq_pos_of_pos hρ))
    have hcancel : (C₂ / ρ ^ 2) * ρ ^ 2 = C₂ := by field_simp [hρ.ne']
    linarith
  have hhalf_gt : M₁ / ρ + C₂ / ρ ^ 2 < γHat / 2 := by
    have heq : 2 * M₁ / ρ + 2 * C₂ / ρ ^ 2 = 2 * (M₁ / ρ + C₂ / ρ ^ 2) := by ring
    linarith
  have h3 := mul_lt_mul_of_pos_right hhalf_gt (sq_pos_of_pos (hρ.trans hnorm_gt))
  linarith

/-- Along any convergent subsequence `S.x ∘ φ → xBar` under `ProxGradAssumptions f g`, the scaled
step lengths vanish: `S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖ → 0`. -/
theorem tendsto_gamma_mul_norm_sub_zero (S : AvgNPGSeq f g) (hAss : ProxGradAssumptions f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar)) :
    Tendsto (fun j ↦ S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1δ : 0 < 1 - S.δ := sub_pos.2 S.hδ.2
  have hτ_pos : 0 < S.τ := zero_lt_one.trans S.hτ
  let η : ℝ := (1 - S.δ) * ε / (4 * S.τ)
  have hη_pos : 0 < η := by positivity
  obtain ⟨r, hr_pos, hr_grad⟩ :=
    Metric.continuousAt_iff.1 (hAss.continuous_gradient.continuousAt (x := xBar)) η hη_pos
  obtain ⟨a, β, haff⟩ := hAss.exists_affine_lower_bound
  let M₁ : ℝ := ‖gradient f xBar + a‖ + 1
  let M₂ : ℝ := |f xBar| + |⟪a, xBar⟫| + 1
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith [norm_nonneg (gradient f xBar + a)]
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; linarith [abs_nonneg (f xBar), abs_nonneg ⟪a, xBar⟫]
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  let C₂ : ℝ := |S.Φ 0| + M₂ + |β| + 1
  let Γ : ℝ := max S.γMax (S.τ * (2 * M₁ / ρ + 2 * C₂ / ρ ^ 2 + 1))
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le (lt_of_lt_of_le S.hγMin S.hγLe) (le_max_left _ _)
  have h1 : ∀ᶠ j in atTop, ‖S.x (φ j) - xBar‖ < ρ := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds xBar hρ_pos)] with j hj
    simpa [Function.comp_apply, Metric.mem_ball, dist_eq_norm] using hj
  have h2 : ∀ᶠ j in atTop, ‖gradient f (S.x (φ j)) + a‖ < M₁ :=
    ((((hAss.continuous_gradient.add continuous_const).norm).tendsto xBar).comp hlim).eventually
      (Iio_mem_nhds (by dsimp [M₁]; linarith))
  have h3 : ∀ᶠ j in atTop, |f (S.x (φ j))| + |⟪a, S.x (φ j)⟫| < M₂ :=
    (((hAss.continuous_f.abs.add ((continuous_const.inner continuous_id).abs)).tendsto xBar).comp
      hlim).eventually (Iio_mem_nhds (by dsimp [M₂]; linarith))
  have h4 : ∀ᶠ j in atTop, ‖S.x (φ j + 1) - S.x (φ j)‖ < ε / Γ :=
    ((S.tendsto_norm_sub_zero hAss).comp hφ.tendsto_atTop).eventually
      (Iio_mem_nhds (div_pos hε hΓ_pos))
  filter_upwards [h1, h2, h3, h4] with j hj1 hj2 hj3 hj4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (S.γ_pos _).le (norm_nonneg _))]
  by_cases hγ_le : S.γ (φ j) ≤ Γ
  · calc S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖
        ≤ Γ * ‖S.x (φ j + 1) - S.x (φ j)‖ := mul_le_mul_of_nonneg_right hγ_le (norm_nonneg _)
      _ < Γ * (ε / Γ) := mul_lt_mul_of_pos_left hj4 hΓ_pos
      _ = ε := mul_div_cancel₀ ε hΓ_pos.ne'
  · push Not at hγ_le
    have hbt_ne : S.backtrack (φ j) ≠ 0 := by
      intro h0
      have hle : S.γ (φ j) ≤ Γ := by
        rw [S.γ_apply, h0, pow_zero, one_mul]; exact (S.hγ0 (φ j)).2.trans (le_max_left _ _)
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hbt_ne
    let γHat : ℝ := S.τ ^ m * S.γ0 (φ j)
    let xHat : X := S.trial (φ j) m
    have hγ_eq : S.γ (φ j) = S.τ * γHat := by
      rw [S.γ_apply, hm, pow_succ']; dsimp [γHat]; ring
    have hγHat_pos : 0 < γHat :=
      mul_pos (pow_pos hτ_pos m) (lt_of_lt_of_le S.hγMin (S.hγ0 (φ j)).1)
    have hγHat_lt : γHat < S.γ (φ j) := by rw [hγ_eq]; exact lt_mul_of_one_lt_left hγHat_pos S.hτ
    have hγHat_big : 2 * M₁ / ρ + 2 * C₂ / ρ ^ 2 + 1 < γHat :=
      lt_of_mul_lt_mul_left (by rw [← hγ_eq]; exact lt_of_le_of_lt (le_max_right _ _) hγ_le)
        hτ_pos.le
    have hmin_hat : IsMinOn (proxLinearModel f g (S.x (φ j)) γHat) Set.univ xHat :=
      S.htrial_min (φ j) m
    have hqle : (compositeObj f g (S.x (φ j))).toReal ≤ S.Φ 0 :=
      (S.q_le_phi (φ j)).trans (S.phi_antitone (Nat.zero_le _))
    have hxHat_ρ : ‖xHat - S.x (φ j)‖ ≤ ρ :=
      norm_sub_le_of_proxLinearModel_coercive hAss.g_ne_bot haff (S.x_mem_effDom_g (φ j)) hqle
        hj2.le hM₁_pos hj3.le hM₂_pos hρ_pos hγHat_big hmin_hat
    have hrej_hat :
        (compositeObj f g (S.x (φ j))).toReal - S.δ * (γHat / 2) * ‖xHat - S.x (φ j)‖ ^ 2 <
          (compositeObj f g xHat).toReal := by
      have hrej := S.hreject (φ j) m (hm ▸ Nat.lt_succ_self m)
      have hqΦ := S.q_le_phi (φ j)
      dsimp only [γHat, xHat]; linarith
    obtain ⟨_, ξ, _, hξ_norm, hgrad_gt⟩ := rejected_step_grad_diff_gt hAss.differentiable_f
      hAss.g_ne_bot (S.x_mem_effDom_g (φ j)) hmin_hat hrej_hat
    have hxk_r : dist (S.x (φ j)) xBar < r := by rw [dist_eq_norm]; dsimp [ρ] at hj1; linarith
    have hξ_r : dist ξ xBar < r := by
      have htri := dist_triangle ξ (S.x (φ j)) xBar
      simp only [dist_eq_norm] at htri ⊢
      dsimp [ρ] at hj1 hxHat_ρ; linarith
    have hgrad_diff : ‖gradient f (S.x (φ j)) - gradient f ξ‖ < 2 * η := by
      have htri := dist_triangle (gradient f (S.x (φ j))) (gradient f xBar) (gradient f ξ)
      rw [dist_comm (gradient f xBar) (gradient f ξ)] at htri
      rw [← dist_eq_norm]
      linarith [hr_grad hxk_r, hr_grad hξ_r]
    have hstep_le : ‖S.x (φ j + 1) - S.x (φ j)‖ ≤ ‖xHat - S.x (φ j)‖ :=
      norm_sub_le_of_proxLinearModel_min hAss.g_ne_bot (S.x_mem_effDom_g (φ j)) hγHat_lt
        hmin_hat (S.x_min (φ j))
    have hhat_lt : S.τ * γHat * ‖xHat - S.x (φ j)‖ < ε := by
      have hmul := mul_lt_mul_of_pos_left (hgrad_gt.trans hgrad_diff)
        (div_pos (mul_pos two_pos hτ_pos) h1δ)
      have hlhs : (2 * S.τ / (1 - S.δ)) * ((1 - S.δ) * (γHat / 2) * ‖xHat - S.x (φ j)‖) =
          S.τ * γHat * ‖xHat - S.x (φ j)‖ := by field_simp [h1δ.ne']
      have hrhs : (2 * S.τ / (1 - S.δ)) * (2 * η) = ε := by
        dsimp [η]; field_simp [h1δ.ne', hτ_pos.ne']; ring
      linarith
    calc S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖
        = S.τ * γHat * ‖S.x (φ j + 1) - S.x (φ j)‖ := by rw [hγ_eq]
      _ ≤ S.τ * γHat * ‖xHat - S.x (φ j)‖ :=
          mul_le_mul_of_nonneg_left hstep_le (mul_pos hτ_pos hγHat_pos).le
      _ < ε := hhat_lt

/-- In a finite-dimensional real Hilbert space under `ProxGradAssumptions f g`, for any center
`xBar : X` and radius `ρ > 0`, the accepted proximal parameters `S.γ k` are uniformly bounded
above over all iterations `k` with `S.x k ∈ Metric.closedBall xBar ρ`. -/
theorem exists_gamma_bound_on_ball [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (xBar : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γBar > (0 : ℝ), ∀ k : ℕ, S.x k ∈ Metric.closedBall xBar ρ → S.γ k ≤ γBar := by
  obtain ⟨Γ, hΓ_pos, hΓ⟩ :=
    exists_rejected_stepsize_bound_on_ball hAss xBar (q₀ := S.Φ 0) hρ S.hδ.2
  have hτ_pos : 0 < S.τ := zero_lt_one.trans S.hτ
  let γBar : ℝ := max S.γMax (S.τ * Γ)
  have hγBar_pos : 0 < γBar :=
    lt_of_lt_of_le (lt_of_lt_of_le S.hγMin S.hγLe) (le_max_left _ _)
  refine ⟨γBar, hγBar_pos, fun k hxkB ↦ ?_⟩
  cases hbk : S.backtrack k with
  | zero =>
    rw [S.γ_apply, hbk, pow_zero, one_mul]
    exact (S.hγ0 k).2.trans (le_max_left _ _)
  | succ m =>
    let γHat : ℝ := S.τ ^ m * S.γ0 k
    let xHat : X := S.trial k m
    have hqle : (compositeObj f g (S.x k)).toReal ≤ S.Φ 0 :=
      (S.q_le_phi k).trans (S.phi_antitone (Nat.zero_le k))
    have hmin : IsMinOn (proxLinearModel f g (S.x k) γHat) Set.univ xHat :=
      S.htrial_min k m
    have hrej : (compositeObj f g (S.x k)).toReal - S.δ * (γHat / 2) * ‖xHat - S.x k‖ ^ 2 <
        (compositeObj f g xHat).toReal := by
      have h1 := S.hreject k m (hbk ▸ Nat.lt_succ_self m)
      have h2 := S.q_le_phi k
      dsimp only [γHat, xHat]
      linarith
    have hγHat_le : γHat ≤ Γ :=
      hΓ (S.x k) xHat γHat hxkB (S.x_mem_effDom_g k) hqle hmin hrej
    have hγ_eq : S.γ k = S.τ * γHat := by
      rw [S.γ_apply, hbk, pow_succ']
      dsimp [γHat]
      ring
    rw [hγ_eq]
    exact (mul_le_mul_of_nonneg_left hγHat_le hτ_pos.le).trans (le_max_right _ _)

/-- Subsequential M-stationarity for average-line-search sequences: in a finite-dimensional real
Hilbert space under `ProxGradAssumptions f g`, every accumulation point `xBar` of
`S : AvgNPGSeq f g` is an M-stationary point of `compositeObj f g`, and both
`(compositeObj f g (S.x k)).toReal` and `S.Φ k` converge to `(compositeObj f g xBar).toReal`. -/
theorem isMStationaryPoint_and_limit_of_subseq [FiniteDimensional ℝ X] (S : AvgNPGSeq f g)
    (hAss : ProxGradAssumptions f g) {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar)) :
    IsMStationaryPoint f g xBar ∧
      Tendsto (fun k ↦ (compositeObj f g (S.x k)).toReal) atTop (𝓝 (compositeObj f g xBar).toReal) ∧
      Tendsto S.Φ atTop (𝓝 (compositeObj f g xBar).toReal) := by
  have hsub_closed : IsClosed (sublevelSet (compositeObj f g) (S.x 0)) :=
    isClosed_sublevelSet_of_lsc S.hx0 hAss.lsc_q
  have hxBar_sub : xBar ∈ sublevelSet (compositeObj f g) (S.x 0) :=
    hsub_closed.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ S.mem_sublevelSet (φ j))
  have hxBar_dom : xBar ∈ effDom g :=
    sublevelSet_compositeObj_subset_effDom f g (S.x 0) hxBar_sub
  have hxBar_ne_top : g xBar ≠ ⊤ := mem_effDom_iff_ne_top.1 hxBar_dom
  have hxBar_ne_bot : g xBar ≠ ⊥ := hAss.g_ne_bot xBar
  have hdiff_norm : Tendsto (fun j ↦ ‖S.x (φ j + 1) - S.x (φ j)‖) atTop (𝓝 0) :=
    (S.tendsto_norm_sub_zero hAss).comp hφ.tendsto_atTop
  have hdiff_zero : Tendsto (fun j ↦ S.x (φ j + 1) - S.x (φ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hdiff_norm
  have hlim_succ : Tendsto (fun j ↦ S.x (φ j + 1)) atTop (𝓝 xBar) := by
    have hadd := hdiff_zero.add hlim
    simpa [Function.comp_apply, sub_add_cancel, zero_add] using hadd
  obtain ⟨γBar, _, hγBar⟩ := S.exists_gamma_bound_on_ball hAss xBar zero_lt_one
  let U : ℕ → ℝ := fun j ↦
    (g xBar).toReal + ⟪gradient f (S.x (φ j)), xBar - S.x (φ j)⟫ -
      ⟪gradient f (S.x (φ j)), S.x (φ j + 1) - S.x (φ j)⟫ +
      (γBar / 2) * ‖xBar - S.x (φ j)‖ ^ 2
  have hg_le_U : ∀ᶠ j in atTop, (g (S.x (φ j + 1))).toReal ≤ U j := by
    filter_upwards [hlim.eventually (Metric.closedBall_mem_nhds xBar zero_lt_one)] with j hj
    have hγ_le : S.γ (φ j) ≤ γBar := hγBar (φ j) hj
    have hopt := proxLinearModel_real_le_of_isMinOn hAss.g_ne_bot (S.x_mem_effDom_g (φ j))
      (S.x_min (φ j)) hxBar_dom
    have hquad_nn : 0 ≤ (S.γ (φ j) / 2) * ‖S.x (φ j + 1) - S.x (φ j)‖ ^ 2 :=
      mul_nonneg (div_nonneg (S.γ_pos _).le zero_le_two) (sq_nonneg _)
    have hquad_le : (S.γ (φ j) / 2) * ‖xBar - S.x (φ j)‖ ^ 2 ≤
        (γBar / 2) * ‖xBar - S.x (φ j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ_le zero_le_two) (sq_nonneg _)
    dsimp only [U]
    linarith
  have hgrad_lim : Tendsto (fun j ↦ gradient f (S.x (φ j))) atTop (𝓝 (gradient f xBar)) :=
    (hAss.continuous_gradient.tendsto xBar).comp hlim
  have hsub_xBar : Tendsto (fun j ↦ xBar - S.x (φ j)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := xBar)).sub hlim
    simpa [Function.comp_apply, sub_self] using h
  have hU_lim : Tendsto U atTop (𝓝 (g xBar).toReal) := by
    have h1 : Tendsto (fun j ↦ ⟪gradient f (S.x (φ j)), xBar - S.x (φ j)⟫) atTop (𝓝 0) := by
      have h := hgrad_lim.inner (𝕜 := ℝ) hsub_xBar
      rwa [inner_zero_right] at h
    have h2 : Tendsto (fun j ↦ ⟪gradient f (S.x (φ j)), S.x (φ j + 1) - S.x (φ j)⟫) atTop
        (𝓝 0) := by
      have h := hgrad_lim.inner (𝕜 := ℝ) hdiff_zero
      rwa [inner_zero_right] at h
    have h3 : Tendsto (fun j ↦ (γBar / 2) * ‖xBar - S.x (φ j)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hsub_xBar.norm.pow 2).const_mul (γBar / 2)
    have hall := (((tendsto_const_nhds (x := (g xBar).toReal)).add h1).sub h2).add h3
    rw [add_zero, sub_zero, add_zero] at hall
    exact hall
  have hg_lim : Tendsto (fun j ↦ (g (S.x (φ j + 1))).toReal) atTop (𝓝 (g xBar).toReal) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha_lt : (a : EReal) < g xBar := by
        rw [← EReal.coe_toReal hxBar_ne_top hxBar_ne_bot, EReal.coe_lt_coe_iff]
        exact ha
      filter_upwards [hlim_succ.eventually (hAss.lsc_g xBar (a : EReal) ha_lt)] with j hj
      have hj_top : g (S.x (φ j + 1)) ≠ ⊤ := mem_effDom_iff_ne_top.1 (S.x_mem_effDom_g (φ j + 1))
      have hj_bot : g (S.x (φ j + 1)) ≠ ⊥ := hAss.g_ne_bot _
      rw [gt_iff_lt, ← EReal.coe_toReal hj_top hj_bot, EReal.coe_lt_coe_iff] at hj
      exact hj
    · filter_upwards [hg_le_U, hU_lim.eventually (Iio_mem_nhds hb)] with j hj1 hj2
      exact hj1.trans_lt hj2
  have hscaled_zero :
      Tendsto (fun j ↦ S.γ (φ j) • (S.x (φ j + 1) - S.x (φ j))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (S.tendsto_gamma_mul_norm_sub_zero hAss hφ hlim).congr fun j ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (S.γ_pos _).le]
  have hd_lim : Tendsto
      (fun j ↦ -(gradient f (S.x (φ j)) + S.γ (φ j) • (S.x (φ j + 1) - S.x (φ j))))
      atTop (𝓝 (-gradient f xBar)) := by
    simpa [add_zero] using (hgrad_lim.add hscaled_zero).neg
  have hstat : IsMStationaryPoint f g xBar := by
    refine isMStationaryPoint_of_neg_gradient_mem ?_
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
    exact ⟨hxBar_ne_bot, hxBar_ne_top, fun j ↦ S.x (φ j + 1),
      fun j ↦ -(gradient f (S.x (φ j)) + S.γ (φ j) • (S.x (φ j + 1) - S.x (φ j))),
      fun j ↦ subproblem_mem_innerFrechetSubdiff hAss.g_ne_bot (S.x_mem_effDom_g (φ j))
        (S.x_min (φ j)),
      hlim_succ, hg_lim, hd_lim⟩
  obtain ⟨qStar, _, hq_lim, hΦ_lim⟩ := S.exists_limit_q_and_phi hAss
  have hq_sub1 : Tendsto (fun j ↦ (compositeObj f g (S.x (φ j + 1))).toReal) atTop (𝓝 qStar) :=
    hq_lim.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have hq_sub2 : Tendsto (fun j ↦ (compositeObj f g (S.x (φ j + 1))).toReal) atTop
      (𝓝 (compositeObj f g xBar).toReal) := by
    have hf_lim : Tendsto (fun j ↦ f (S.x (φ j + 1))) atTop (𝓝 (f xBar)) :=
      (hAss.continuous_f.tendsto xBar).comp hlim_succ
    rw [toReal_compositeObj hxBar_ne_bot hxBar_ne_top]
    refine (hf_lim.add hg_lim).congr fun j ↦ ?_
    exact (toReal_compositeObj (hAss.g_ne_bot _)
      (mem_effDom_iff_ne_top.1 (S.x_mem_effDom_g (φ j + 1)))).symm
  have hqStar_eq : qStar = (compositeObj f g xBar).toReal := tendsto_nhds_unique hq_sub1 hq_sub2
  rw [hqStar_eq] at hq_lim hΦ_lim
  exact ⟨hstat, hq_lim, hΦ_lim⟩

end AvgNPGSeq

end AvgNPGSeqBasic

end Papers.arxiv_2411_19256

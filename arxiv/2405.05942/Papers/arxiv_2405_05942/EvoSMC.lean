module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05942.EvoPool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolutionary Algorithm `evo-SMC` and Theorem 1 (Section 3)

This module formalizes Section 3 (`sec:po`) of `arXiv:2405.05942` (`main.tex:750-1016`):

## Main definitions

* `Papers.arxiv_2405_05942.evoStep`, `Papers.arxiv_2405_05942.evoRunPrefix`,
  `Papers.arxiv_2405_05942.evoSMCWithOrder`, `Papers.arxiv_2405_05942.evoSMC`,
  `Papers.arxiv_2405_05942.evoSMCFixed`: exact discrete-probability formalization of
  Algorithm 1 (`alg:po`).
* `Papers.arxiv_2405_05942.bestDensityElem`, `Papers.arxiv_2405_05942.isGoodMutation`,
  `Papers.arxiv_2405_05942.omegaSeq`, `Papers.arxiv_2405_05942.stateXt`: good mutations,
  the auxiliary counter `ω(t)`, and `X_t` (Definition 2, `def:w`).

## Main results

* `Papers.arxiv_2405_05942.goodMutation_prob_ge`: Observation 1 (`obs:probability`).
* `Papers.arxiv_2405_05942.evoSMC_goodMutation_count_tail`: Lemma 4 (`lem:time-po`).
* `Papers.arxiv_2405_05942.claim1_repaired`: repaired Claim 1 (`claim:lem-assumption`) under
  the intended update order (`G_i ← S'` before `Q`).
* `Papers.arxiv_2405_05942.lemma3_disjunctive_invariant`: repaired Lemma 3 (`lem:Xt`) with the
  WLOG disjunction explicitly stated.
* `Papers.arxiv_2405_05942.evoSMC_half_approx`: **Theorem 1** (`th:po`) proved unconditionally
  for **literal Algorithm 1 (`evo-SMC`)**, together with
  `Papers.arxiv_2405_05942.evoSMCFixed_half_approx`.
-/

public section

namespace Papers.arxiv_2405_05942

/-! ## Execution of Algorithm 1 (`evo-SMC`) -/

/-- One deterministic iteration of Algorithm 1 given step randomness `r`. -/
noncomputable def evoStep {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) (r : EvoStepRand V) :
    EvoPool V :=
  evoUpdate inst augAfterUpdate pool (applyFlip (pool.select r.1) r.2)

/-- Running Algorithm 1 for `t` iterations on a randomness tape `r : Fin t → EvoStepRand V`. -/
noncomputable def evoRunPrefix {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) :
    (t : ℕ) → (Fin t → EvoStepRand V) → EvoPool V
  | 0, _ => EvoPool.empty
  | t + 1, r =>
      evoStep inst augAfterUpdate
        (evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc)) (r (Fin.last t))

/-- Initial state of `evoRunPrefix` at step `0`. -/
theorem evoRunPrefix_zero {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (r : Fin 0 → EvoStepRand V) :
    evoRunPrefix inst augAfterUpdate 0 r = EvoPool.empty := by
  rfl

/-- One-step recurrence of `evoRunPrefix`. -/
theorem evoRunPrefix_succ {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (t : ℕ) (r : Fin (t + 1) → EvoStepRand V) :
    evoRunPrefix inst augAfterUpdate (t + 1) r =
      evoUpdate inst augAfterUpdate
        (evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc))
        (applyFlip
          ((evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc)).select (r (Fin.last t)).1)
          (r (Fin.last t)).2) := by
  rfl

/-- Every state produced by `evoRunPrefix` satisfies `EvoPool.Valid`. -/
theorem evoRunPrefix_valid {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) :
    ∀ (t : ℕ) (r : Fin t → EvoStepRand V), (evoRunPrefix inst augAfterUpdate t r).Valid inst
  | 0, _ => EvoPool.valid_empty inst
  | t + 1, r =>
      evoUpdate_valid inst augAfterUpdate
        (evoRunPrefix_valid inst augAfterUpdate t (fun i ↦ r i.castSucc)) _

/-- Every state produced by `evoRunPrefix` with `augAfterUpdate = true` satisfies
`AugInvariant`. -/
theorem evoRunPrefix_fixed_augInvariant {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) :
    ∀ (t : ℕ) (r : Fin t → EvoStepRand V), AugInvariant inst (evoRunPrefix inst true t r)
  | 0, _ => augInvariant_empty inst
  | t + 1, r =>
      evoUpdate_fixed_augInvariant inst
        (evoRunPrefix_fixed_augInvariant inst t (fun i ↦ r i.castSucc)) _

/-- Output distribution of **Algorithm 1 (`evo-SMC`)** (`alg:po`, `main.tex:769-793`)
parameterized by `augAfterUpdate` (`false` = literal pseudocode order, `true` = intended order). -/
noncomputable def evoSMCWithOrder {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V) (T : ℕ) :
    PMF (Finset V) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin T ↦ evoStepPMF V hn)).map
    fun r ↦ (evoRunPrefix inst augAfterUpdate T r).output inst

/-- Output distribution of **literal Algorithm 1 (`evo-SMC`)** (`alg:po`, `main.tex:769-793`). -/
noncomputable def evoSMC {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V) (T : ℕ) : PMF (Finset V) :=
  evoSMCWithOrder inst false hn T

/-- Output distribution of Algorithm 1 with corrected augmentation order (`G_i ← S'` before
`Q`). -/
noncomputable def evoSMCFixed {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V) (T : ℕ) : PMF (Finset V) :=
  evoSMCWithOrder inst true hn T

/-! ## Definition 2 (`def:w`), Observation 1 (`obs:probability`), and Lemma 4 (`lem:time-po`) -/

/-- Canonical density-maximizing element `a ∈ O \ (S ∪ {o})` (Definition 2, `def:w`,
`main.tex:811`), when `O \ (S ∪ {o})` is nonempty. -/
noncomputable def bestDensityElem {V : Type*} [DecidableEq V]
    (inst : SMCInstance V) (O S : Finset V) (o : V) (hne : (O \ insert o S).Nonempty) : V :=
  ((O \ insert o S).exists_max_image (inst.density S) hne).choose

/-- `bestDensityElem` lies in `O \ (S ∪ {o})` and maximizes `inst.density S` there. -/
theorem bestDensityElem_spec {V : Type*} [DecidableEq V]
    (inst : SMCInstance V) (O S : Finset V) (o : V) (hne : (O \ insert o S).Nonempty) :
    bestDensityElem inst O S o hne ∈ O \ insert o S ∧
      ∀ u ∈ O \ insert o S,
        inst.density S u ≤ inst.density S (bestDensityElem inst O S o hne) :=
  ((O \ insert o S).exists_max_image (inst.density S) hne).choose_spec

/-- **Definition 2 (Good mutation)** (`def:w`, `main.tex:805-815`): in an iteration starting from
`pool` with current counter `ω`, a random step `r` is a **good mutation** iff:
1. `ω < |V|` and `r.1 = (true, ⟨ω, _⟩)` (selecting `G_ω`), and
2. `O \ (G_ω ∪ {o})` is nonempty and `r.2 = singleFlip a` where `a` maximizes `f(e | G_ω) / c(e)`
   over `O \ (G_ω ∪ {o})`. -/
def isGoodMutation {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (O : Finset V) (o : V)
    (pool : EvoPool V) (ω : ℕ) (r : EvoStepRand V) : Prop :=
  ∃ hω : ω < Fintype.card V,
    ∃ hne : (O \ insert o (pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩)).Nonempty,
      r = ((true, ⟨ω, hω⟩),
        singleFlip (bestDensityElem inst O (pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩) o hne))

/-- Auxiliary counter `ω(t)` (Definition 2, `def:w`, `main.tex:806-813`): starts at `0` and
increments by `1` on each good mutation. -/
noncomputable def omegaSeq {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (O : Finset V) (o : V) :
    (t : ℕ) → (Fin t → EvoStepRand V) → ℕ
  | 0, _ => 0
  | t + 1, r => by
      classical
      let prev := fun i : Fin t ↦ r i.castSucc
      let ωprev := omegaSeq inst augAfterUpdate O o t prev
      let poolPrev := evoRunPrefix inst augAfterUpdate t prev
      exact if isGoodMutation inst O o poolPrev ωprev (r (Fin.last t)) then ωprev + 1 else ωprev

/-- The tracked set `X_t = G_{ω(t)}` at the end of iteration `t` (`main.tex:817`). -/
noncomputable def stateXt {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (O : Finset V) (o : V)
    (t : ℕ) (r : Fin t → EvoStepRand V) : Finset V :=
  let ω := omegaSeq inst augAfterUpdate O o t r
  (evoRunPrefix inst augAfterUpdate t r).G ⟨min ω (Fintype.card V),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Characterization of `isGoodMutation`. -/
theorem isGoodMutation_iff {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (O : Finset V) (o : V)
    (pool : EvoPool V) (ω : ℕ) (r : EvoStepRand V) :
    isGoodMutation inst O o pool ω r ↔
      ∃ hω : ω < Fintype.card V,
        ∃ hne : (O \ insert o (pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩)).Nonempty,
          r = ((true, ⟨ω, hω⟩),
            singleFlip (bestDensityElem inst O (pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩) o hne)) :=
  Iff.rfl

/-- Initial value `ω(0) = 0`. -/
theorem omegaSeq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (O : Finset V) (o : V)
    (r : Fin 0 → EvoStepRand V) :
    omegaSeq inst augAfterUpdate O o 0 r = 0 := by
  rfl

/-- One-step recurrence of `omegaSeq` on a good mutation. -/
theorem omegaSeq_succ_of_good {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (O : Finset V) (o : V)
    {t : ℕ} {r : Fin (t + 1) → EvoStepRand V}
    (hgood : isGoodMutation inst O o
      (evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc))
      (omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc))
      (r (Fin.last t))) :
    omegaSeq inst augAfterUpdate O o (t + 1) r =
      omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc) + 1 := by
  classical
  change (if isGoodMutation inst O o
      (evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc))
      (omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc))
      (r (Fin.last t)) then
    omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc) + 1
    else omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc)) = _
  exact ite_eq_left hgood

/-- One-step recurrence of `omegaSeq` on a non-good mutation. -/
theorem omegaSeq_succ_of_not_good {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (O : Finset V) (o : V)
    {t : ℕ} {r : Fin (t + 1) → EvoStepRand V}
    (hnot : ¬ isGoodMutation inst O o
      (evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc))
      (omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc))
      (r (Fin.last t))) :
    omegaSeq inst augAfterUpdate O o (t + 1) r =
      omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc) := by
  classical
  change (if isGoodMutation inst O o
      (evoRunPrefix inst augAfterUpdate t (fun i ↦ r i.castSucc))
      (omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc))
      (r (Fin.last t)) then
    omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc) + 1
    else omegaSeq inst augAfterUpdate O o t (fun i ↦ r i.castSucc)) = _
  exact ite_eq_right hnot

/-- Semantic projection `X_t = G_{min(ω(t), n)}`. -/
theorem stateXt_eq_G {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (O : Finset V) (o : V)
    (t : ℕ) (r : Fin t → EvoStepRand V) :
    stateXt inst augAfterUpdate O o t r =
      (evoRunPrefix inst augAfterUpdate t r).G
        ⟨min (omegaSeq inst augAfterUpdate O o t r) (Fintype.card V),
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
  rfl

/-- **Observation 1** (`obs:probability`, `main.tex:989-998`): whenever `ω < |V|` and
`O \ (G_ω ∪ {o})` is nonempty, a good mutation occurs with probability at least
`1 / (2 e n²)`. -/
theorem goodMutation_prob_ge {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V)
    (O : Finset V) (o : V) (pool : EvoPool V) {ω : ℕ} (hω : ω < Fintype.card V)
    (hne : (O \ insert o (pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩)).Nonempty) :
    1 / (2 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2) ≤
      ((evoStepPMF V hn).toOuterMeasure {r | isGoodMutation inst O o pool ω r}).toReal := by
  let r₀ : EvoStepRand V :=
    ((true, ⟨ω, hω⟩),
      singleFlip (bestDensityElem inst O (pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩) o hne))
  have hr₀ : r₀ ∈ {r | isGoodMutation inst O o pool ω r} := ⟨hω, hne, rfl⟩
  have hle : evoStepPMF V hn r₀ ≤
      (evoStepPMF V hn).toOuterMeasure {r | isGoodMutation inst O o pool ω r} := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hr₀)
  have htoReal : (evoStepPMF V hn r₀).toReal ≤
      ((evoStepPMF V hn).toOuterMeasure {r | isGoodMutation inst O o pool ω r}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle
  exact (evoStepPMF_singleFlip_toReal_ge hn ⟨ω, hω⟩ _).trans htoReal

/-- **Lemma 4** (`lem:time-po`, `main.tex:1000-1013`): for `T` independent `0`-`1` variables
`Y_1, ..., Y_T` with identical success probability `ρ ≥ 1 / (2 e n²)`, if
`T ≥ max(4 e n² K_β, 16 e n² log n)`, then `Pr[∑ Y_i < K_β] ≤ 1 / n`. -/
theorem evoSMC_goodMutation_count_tail {n K T : ℕ} (hn : 0 < n) (p : PMF Bool)
    (hρ : 1 / (2 * Real.exp 1 * (n : ℝ) ^ 2) ≤ (p true).toReal)
    (hT1 : 4 * Real.exp 1 * (n : ℝ) ^ 2 * (K : ℝ) ≤ (T : ℝ))
    (hT2 : 16 * Real.exp 1 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (T : ℝ)) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure
      {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < (K : ℝ)}).toReal ≤
      1 / (n : ℝ) := by
  set μ : ℝ := (T : ℝ) * (p true).toReal
  have hden_pos : 0 < 2 * Real.exp 1 * (n : ℝ) ^ 2 := by positivity
  have hμ_ge : (T : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ 2) ≤ μ := by
    dsimp only [μ]
    calc
      (T : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ 2)
          = (T : ℝ) * (1 / (2 * Real.exp 1 * (n : ℝ) ^ 2)) := by ring
      _ ≤ (T : ℝ) * (p true).toReal := mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg T)
  have hK_le : (K : ℝ) ≤ (1 - 1 / 2) * μ := by
    have h1 : 2 * (K : ℝ) ≤ (T : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    linarith
  have hsub :
      {y : Fin T → Bool | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < (K : ℝ)} ⊆
      {y : Fin T → Bool | (∑ i : Fin T, if y i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ} :=
    fun _ hy ↦ (le_of_lt hy).trans hK_le
  have hmono :
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure
        {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < (K : ℝ)}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure
        {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have hchern := chernoff_lower_tail T p (η := 1 / 2) (by norm_num)
  have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * μ / 2)) ≤ 1 / (n : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * μ / 2 := by
      have h2 : 8 * Real.log (n : ℝ) ≤ (T : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ hden_pos]
        linarith
      linarith
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      Real.exp (-((1 / 2 : ℝ) ^ 2 * μ / 2))
          ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hnR, one_div]
  exact hmono.trans (hchern.trans hexp_le)

/-! ## Repaired Claim 1 (`claim:lem-assumption`) and Repaired Lemma 3 (`lem:Xt`) -/

/-- **Repaired Claim 1** (`claim:lem-assumption`, `main.tex:927-946`): under the intended update
order (`augAfterUpdate = true`), if `X = G_k` is nonempty, `c(X) < c(O) - c(o)` for feasible `O`
with `o ∈ O`, and `f(X ∪ {o}) ≥ (1/2) f(O)`, then the pool already holds a `1/2`-approximation. -/
theorem claim1_repaired {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {O : Finset V} {o : V}
    (hO : inst.IsFeasible O)
    {t : ℕ} (r : Fin t → EvoStepRand V)
    {k : Fin (Fintype.card V + 1)}
    (hne : ((evoRunPrefix inst true t r).G k).Nonempty)
    (hcost : inst.cost ((evoRunPrefix inst true t r).G k) < inst.cost O - inst.c o)
    (hhalf : (1 / 2 : ℝ) * inst.f O ≤ inst.f (insert o ((evoRunPrefix inst true t r).G k))) :
    (1 / 2 : ℝ) * inst.f O ≤ (evoRunPrefix inst true t r).bestVal inst := by
  set pool := evoRunPrefix inst true t r
  set X := pool.G k
  by_cases hoX : o ∈ X
  · rw [Finset.insert_eq_of_mem hoX] at hhalf
    exact hhalf.trans (pool.f_G_le_bestVal inst k)
  · have haug := (evoRunPrefix_fixed_augInvariant inst t r).le_f_G' k hne
    have hOβ : inst.cost O ≤ inst.β := (inst.isFeasible_iff O).mp hO
    have hco : inst.c o ≤ inst.β - inst.cost X := by linarith
    have hle := f_insert_le_f_bestAugment inst hoX hco
    exact hhalf.trans (hle.trans (haug.trans (pool.f_G'_le_bestVal inst k)))

/-- **Repaired Lemma 3** (`lem:Xt`, `main.tex:853-970`): under the intended update order
(`augAfterUpdate = true`) and `f({o}) < (1/2) f(O)`, for every iteration `t` and every execution
`r`, EITHER the pool at time `t` already holds a `1/2`-approximation, OR `ω(t) < K_β`,
`|X_t| = ω(t)`, `c(X_t) < c(O) - c(o)`, and
`f(X_t) ≥ (c(X_t) / (2 (c(O) - c(o)))) * f(O)`. -/
theorem lemma3_disjunctive_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {O : Finset V} {o : V}
    (hO : inst.IsFeasible O) (ho : o ∈ O) (homax : ∀ e ∈ O, inst.c e ≤ inst.c o)
    (hfO_pos : 0 < inst.f O) (hfo : inst.f {o} < (1 / 2 : ℝ) * inst.f O) :
    ∀ (t : ℕ) (r : Fin t → EvoStepRand V),
      let pool := evoRunPrefix inst true t r
      let ω := omegaSeq inst true O o t r
      let X := stateXt inst true O o t r
      (1 / 2 : ℝ) * inst.f O ≤ pool.bestVal inst ∨
        (ω < inst.maxFeasibleCard ∧ X.card = ω ∧
          inst.cost X < inst.cost O - inst.c o ∧
          inst.cost X / (2 * (inst.cost O - inst.c o)) * inst.f O ≤ inst.f X) := by
  have hO_ne_sing : O ≠ {o} := by intro hEq; rw [hEq] at hfO_pos hfo; linarith
  have hden_pos : 0 < inst.cost O - inst.c o := inst.cost_sub_pos_of_ne_singleton ho hO_ne_sing
  have hK_pos : 0 < inst.maxFeasibleCard :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨o, ho⟩) (inst.card_le_maxFeasibleCard hO)
  intro t
  induction t with
  | zero =>
    intro r
    right
    simp only [omegaSeq, stateXt, evoRunPrefix, Nat.zero_min, EvoPool.empty_G, Finset.card_empty,
      inst.cost_empty, zero_div, zero_mul, inst.empty_eq_zero, le_rfl, and_true, true_and]
    exact ⟨hK_pos, hden_pos⟩
  | succ m ih =>
    intro r
    classical
    let prev : Fin m → EvoStepRand V := fun i ↦ r i.castSucc
    let poolPrev := evoRunPrefix inst true m prev
    let poolNext := evoRunPrefix inst true (m + 1) r
    let ωPrev := omegaSeq inst true O o m prev
    let ωNext := omegaSeq inst true O o (m + 1) r
    have hvalidPrev : poolPrev.Valid inst := evoRunPrefix_valid inst true m prev
    have hvalidNext : poolNext.Valid inst := evoRunPrefix_valid inst true (m + 1) r
    have hmonoBest : poolPrev.bestVal inst ≤ poolNext.bestVal inst :=
      bestVal_le_evoUpdate inst true hvalidPrev _
    rcases ih prev with hwon | ⟨hωPrev_lt, hXPrev_card, hXPrev_cost, hXPrev_bound⟩
    · exact Or.inl (hwon.trans hmonoBest)
    · have hωPrev_le_n : ωPrev < Fintype.card V :=
        lt_of_lt_of_le hωPrev_lt inst.maxFeasibleCard_le_card
      let idxPrev : Fin (Fintype.card V + 1) := ⟨ωPrev, Nat.lt_succ_of_lt hωPrev_le_n⟩
      have hXPrev_eq : stateXt inst true O o m prev = poolPrev.G idxPrev := by
        simp [stateXt, idxPrev, poolPrev, ωPrev, Nat.min_eq_left hωPrev_le_n.le]
      rw [hXPrev_eq] at hXPrev_card hXPrev_cost hXPrev_bound
      by_cases hwonNext : (1 / 2 : ℝ) * inst.f O ≤ poolNext.bestVal inst
      · exact Or.inl hwonNext
      · right
        by_cases hgood : isGoodMutation inst O o poolPrev ωPrev (r (Fin.last m))
        · have hωNext_eq : ωNext = ωPrev + 1 := by
            change (if isGoodMutation inst O o poolPrev ωPrev (r (Fin.last m)) then
              ωPrev + 1 else ωPrev) = ωPrev + 1
            exact ite_eq_left hgood
          rcases hgood with ⟨_, hne, hrEq⟩
          set X := poolPrev.G idxPrev
          have hne' : (O \ insert o X).Nonempty := hne
          set v := bestDensityElem inst O X o hne'
          obtain ⟨hvmem, hvmax⟩ := bestDensityElem_spec inst O X o hne'
          have hvO : v ∈ O := (Finset.mem_sdiff.mp hvmem).1
          have hvX : v ∉ X := fun h ↦ (Finset.mem_sdiff.mp hvmem).2 (Finset.mem_insert_of_mem h)
          have hS'_eq : applyFlip (poolPrev.select (r (Fin.last m)).1) (r (Fin.last m)).2 =
              insert v X := by
            rw [hrEq]
            simpa [EvoPool.select_true, X, idxPrev] using applyFlip_singleFlip_of_notMem hvX
          have hS'_feas : inst.IsFeasible (insert v X) := by
            rw [inst.isFeasible_iff, inst.cost_insert hvX]
            have hvo : inst.c v ≤ inst.c o := homax v hvO
            have hOβ : inst.cost O ≤ inst.β := (inst.isFeasible_iff O).mp hO
            linarith
          have hfoX : inst.f (insert o X) < (1 / 2 : ℝ) * inst.f O := by
            by_contra hge
            push Not at hge
            rcases Nat.eq_zero_or_pos ωPrev with h0 | hpos
            · have hXe : X = ∅ := Finset.card_eq_zero.mp (hXPrev_card.trans h0)
              rw [hXe] at hge
              change (1 / 2 : ℝ) * inst.f O ≤ inst.f {o} at hge
              linarith
            · have hXne : X.Nonempty := Finset.card_pos.mp (hXPrev_card.symm ▸ hpos)
              have hwonPrev := claim1_repaired inst hO prev hXne hXPrev_cost hge
              exact hwonNext (hwonPrev.trans hmonoBest)
          have hS'_card : (insert v X).card = ωNext := by
            rw [Finset.card_insert_of_notMem hvX, hXPrev_card, hωNext_eq]
          have hωNext_le_n : ωNext ≤ Fintype.card V := by
            rw [← hS'_card]; exact Finset.card_le_univ _
          let idxNext : Fin (Fintype.card V + 1) := ⟨ωNext, Nat.lt_succ_of_le hωNext_le_n⟩
          have hidx_eq : idxNext = ⟨(insert v X).card,
              Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ := by
            ext; simp [idxNext, hS'_card]
          have hgNext : inst.surrogate (insert v X) ≤ inst.surrogate (poolNext.G idxNext) := by
            have hc := (evoUpdate_ge_candidate inst true poolPrev hS'_feas).2
            change inst.surrogate (insert v X) ≤
              inst.surrogate ((evoUpdate inst true poolPrev
                (applyFlip (poolPrev.select (r (Fin.last m)).1) (r (Fin.last m)).2)).G idxNext)
            rw [hS'_eq, hidx_eq]
            exact hc
          have hadv := density_step_advance inst hO ho homax hfO_pos hden_pos hvmem hvmax hfoX
            hXPrev_bound hvalidNext (idxNext := idxNext) hgNext hwonNext
          have hXNext_eq : stateXt inst true O o (m + 1) r = poolNext.G idxNext := by
            simp [stateXt, idxNext, poolNext, ωNext, Nat.min_eq_left hωNext_le_n]
          rw [hXNext_eq]
          exact hadv
        · have hωNext_eq : omegaSeq inst true O o (m + 1) r = ωPrev := by
            change (if isGoodMutation inst O o poolPrev ωPrev (r (Fin.last m)) then
              ωPrev + 1 else ωPrev) = ωPrev
            exact ite_eq_right hgood
          have hXNext_eq : stateXt inst true O o (m + 1) r = poolNext.G idxPrev := by
            unfold stateXt
            change poolNext.G _ = poolNext.G idxPrev
            congr 1
            ext
            simp [hωNext_eq, idxPrev, Nat.min_eq_left hωPrev_le_n.le]
          have hsame := density_step_same_slot inst hfO_pos hden_pos hvalidNext (idx := idxPrev)
            (surrogate_G_le_evoUpdate inst true poolPrev _ idxPrev) hXPrev_card hXPrev_bound
            hwonNext
          rw [hXNext_eq, hωNext_eq]
          exact ⟨hωPrev_lt, hsame⟩

/-! ## Theorem 1 (`th:po`): `1/2`-Approximation for `evo-SMC` -/

/-- Adaptive target `(slot, elem)` for the coupling proof of Theorem 1: when
`f(G_ω ∪ {o}) ≥ (1/2) f(O)`, target `o` directly; otherwise target the density-maximizing
element of `O \ (G_ω ∪ {o})`. -/
private noncomputable def adaptiveTarget {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V) (O : Finset V) (o : V)
    (pool : EvoPool V) (ω : ℕ) : Fin (Fintype.card V) × V := by
  classical
  exact if hω : ω < Fintype.card V then
    let X := pool.G ⟨ω, Nat.lt_succ_of_lt hω⟩
    if (1 / 2 : ℝ) * inst.f O ≤ inst.f (insert o X) then
      (⟨ω, hω⟩, o)
    else if hne : (O \ insert o X).Nonempty then
      (⟨ω, hω⟩, bestDensityElem inst O X o hne)
    else (⟨0, hn⟩, o)
  else (⟨0, hn⟩, o)

/-- Adaptive progress counter `ω̃(t)` tracking adaptive target hits along a prefix `r`. -/
private noncomputable def adaptiveOmega {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    (O : Finset V) (o : V) : (t : ℕ) → (Fin t → EvoStepRand V) → ℕ
  | 0, _ => 0
  | t + 1, r => by
      classical
      let prev := fun i : Fin t ↦ r i.castSucc
      let ωPrev := adaptiveOmega inst augAfterUpdate hn O o t prev
      let poolPrev := evoRunPrefix inst augAfterUpdate t prev
      let tgt := adaptiveTarget inst hn O o poolPrev ωPrev
      exact if r (Fin.last t) = ((true, tgt.1), singleFlip tgt.2) then ωPrev + 1 else ωPrev

/-- Adaptive progress invariant holding for **both** literal (`augAfterUpdate = false`) and
fixed-order (`augAfterUpdate = true`) Algorithm 1. -/
private theorem adaptiveOmega_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    {O : Finset V} {o : V} (hO : inst.IsFeasible O) (ho : o ∈ O)
    (homax : ∀ e ∈ O, inst.c e ≤ inst.c o)
    (hfO_pos : 0 < inst.f O) (hfo : inst.f {o} < (1 / 2 : ℝ) * inst.f O) :
    ∀ (t : ℕ) (r : Fin t → EvoStepRand V),
      let pool := evoRunPrefix inst augAfterUpdate t r
      let ω := adaptiveOmega inst augAfterUpdate hn O o t r
      (1 / 2 : ℝ) * inst.f O ≤ pool.bestVal inst ∨
        ∃ hω : ω < inst.maxFeasibleCard,
          let idx : Fin (Fintype.card V + 1) :=
            ⟨ω, Nat.lt_succ_of_lt (lt_of_lt_of_le hω inst.maxFeasibleCard_le_card)⟩
          (pool.G idx).card = ω ∧
            inst.cost (pool.G idx) < inst.cost O - inst.c o ∧
            inst.cost (pool.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
              inst.f (pool.G idx) := by
  have hO_ne_sing : O ≠ {o} := by intro hEq; rw [hEq] at hfO_pos hfo; linarith
  have hden_pos : 0 < inst.cost O - inst.c o := inst.cost_sub_pos_of_ne_singleton ho hO_ne_sing
  have hK_pos : 0 < inst.maxFeasibleCard :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨o, ho⟩) (inst.card_le_maxFeasibleCard hO)
  intro t
  induction t with
  | zero =>
    intro r
    right
    refine ⟨hK_pos, ?_, ?_, ?_⟩ <;>
      simp [evoRunPrefix, adaptiveOmega, EvoPool.empty_G, inst.empty_eq_zero, hden_pos]
  | succ m ih =>
    intro r
    classical
    let prev : Fin m → EvoStepRand V := fun i ↦ r i.castSucc
    let poolPrev := evoRunPrefix inst augAfterUpdate m prev
    let poolNext := evoRunPrefix inst augAfterUpdate (m + 1) r
    let ωPrev := adaptiveOmega inst augAfterUpdate hn O o m prev
    let ωNext := adaptiveOmega inst augAfterUpdate hn O o (m + 1) r
    have hvalidPrev : poolPrev.Valid inst := evoRunPrefix_valid inst augAfterUpdate m prev
    have hvalidNext : poolNext.Valid inst := evoRunPrefix_valid inst augAfterUpdate (m + 1) r
    have hmonoBest : poolPrev.bestVal inst ≤ poolNext.bestVal inst :=
      bestVal_le_evoUpdate inst augAfterUpdate hvalidPrev _
    rcases ih prev with hwon | ⟨hωPrev_lt, hXPrev_card, hXPrev_cost, hXPrev_bound⟩
    · exact Or.inl (hwon.trans hmonoBest)
    · have hωPrev_le_n : ωPrev < Fintype.card V :=
        lt_of_lt_of_le hωPrev_lt inst.maxFeasibleCard_le_card
      let idxPrev : Fin (Fintype.card V + 1) := ⟨ωPrev, Nat.lt_succ_of_lt hωPrev_le_n⟩
      set X := poolPrev.G idxPrev
      by_cases hwonNext : (1 / 2 : ℝ) * inst.f O ≤ poolNext.bestVal inst
      · exact Or.inl hwonNext
      · let tgt := adaptiveTarget inst hn O o poolPrev ωPrev
        by_cases hhit : r (Fin.last m) = ((true, tgt.1), singleFlip tgt.2)
        · by_cases hhalf_o : (1 / 2 : ℝ) * inst.f O ≤ inst.f (insert o X)
          · -- Case B: direct win by inserting `o` into `X`
            have htgt : tgt = (⟨ωPrev, hωPrev_le_n⟩, o) := by
              unfold tgt adaptiveTarget
              rw [dite_eq_left hωPrev_le_n]
              exact ite_eq_left hhalf_o
            have hoX : o ∉ X := by
              intro hmem
              rw [Finset.insert_eq_of_mem hmem] at hhalf_o
              exact hwonNext ((hhalf_o.trans (poolPrev.f_G_le_bestVal inst idxPrev)).trans
                hmonoBest)
            have hS'_eq : applyFlip (poolPrev.select (r (Fin.last m)).1) (r (Fin.last m)).2 =
                insert o X := by
              rw [hhit, htgt]
              simpa [EvoPool.select_true, X, idxPrev] using applyFlip_singleFlip_of_notMem hoX
            have hS'_feas : inst.IsFeasible (insert o X) := by
              rw [inst.isFeasible_iff, inst.cost_insert hoX]
              have hOβ : inst.cost O ≤ inst.β := (inst.isFeasible_iff O).mp hO
              linarith
            have hfF := (evoUpdate_ge_candidate inst augAfterUpdate poolPrev hS'_feas).1
            have hpoolEq : poolNext = evoUpdate inst augAfterUpdate poolPrev (insert o X) := by
              change evoUpdate inst augAfterUpdate poolPrev
                (applyFlip (poolPrev.select (r (Fin.last m)).1) (r (Fin.last m)).2) = _
              rw [hS'_eq]
            exact Or.inl (hhalf_o.trans (hfF.trans (hpoolEq ▸
              (evoUpdate inst augAfterUpdate poolPrev (insert o X)).f_F_le_bestVal inst _)))
          · -- Case A: density-maximizing element `v ∈ O \ (X ∪ {o})`
            right
            push Not at hhalf_o
            have hne : (O \ insert o X).Nonempty :=
              inst.sdiff_insert_nonempty_of_cost_lt ho hXPrev_cost
            set v := bestDensityElem inst O X o hne
            have htgt : tgt = (⟨ωPrev, hωPrev_le_n⟩, v) := by
              unfold tgt adaptiveTarget
              rw [dite_eq_left hωPrev_le_n, ite_eq_right (not_le.mpr hhalf_o), dite_eq_left hne]
            obtain ⟨hvmem, hvmax⟩ := bestDensityElem_spec inst O X o hne
            have hvO : v ∈ O := (Finset.mem_sdiff.mp hvmem).1
            have hvX : v ∉ X := fun h ↦ (Finset.mem_sdiff.mp hvmem).2 (Finset.mem_insert_of_mem h)
            have hS'_eq : applyFlip (poolPrev.select (r (Fin.last m)).1) (r (Fin.last m)).2 =
                insert v X := by
              rw [hhit, htgt]
              simpa [EvoPool.select_true, X, idxPrev] using applyFlip_singleFlip_of_notMem hvX
            have hS'_feas : inst.IsFeasible (insert v X) := by
              rw [inst.isFeasible_iff, inst.cost_insert hvX]
              have hvo : inst.c v ≤ inst.c o := homax v hvO
              have hOβ : inst.cost O ≤ inst.β := (inst.isFeasible_iff O).mp hO
              linarith
            have hωNext_eq : ωNext = ωPrev + 1 := by
              change (if r (Fin.last m) = ((true, tgt.1), singleFlip tgt.2) then
                ωPrev + 1 else ωPrev) = ωPrev + 1
              exact ite_eq_left hhit
            have hS'_card : (insert v X).card = ωNext := by
              rw [Finset.card_insert_of_notMem hvX, hXPrev_card, hωNext_eq]
            have hωNext_le_n : ωNext ≤ Fintype.card V := by
              rw [← hS'_card]; exact Finset.card_le_univ _
            let idxNext : Fin (Fintype.card V + 1) := ⟨ωNext, Nat.lt_succ_of_le hωNext_le_n⟩
            have hidx_eq : idxNext = ⟨(insert v X).card,
                Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ := by
              ext; simp [idxNext, hS'_card]
            have hgNext : inst.surrogate (insert v X) ≤ inst.surrogate (poolNext.G idxNext) := by
              have hc := (evoUpdate_ge_candidate inst augAfterUpdate poolPrev hS'_feas).2
              change inst.surrogate (insert v X) ≤
                inst.surrogate ((evoUpdate inst augAfterUpdate poolPrev
                  (applyFlip (poolPrev.select (r (Fin.last m)).1) (r (Fin.last m)).2)).G idxNext)
              rw [hS'_eq, hidx_eq]
              exact hc
            have hadv := density_step_advance inst hO ho homax hfO_pos hden_pos hvmem hvmax hhalf_o
              hXPrev_bound hvalidNext (idxNext := idxNext) hgNext hwonNext
            exact ⟨hadv.1, hadv.2⟩
        · right
          have hωNext_eq : adaptiveOmega inst augAfterUpdate hn O o (m + 1) r = ωPrev := by
            change (if r (Fin.last m) = ((true, tgt.1), singleFlip tgt.2) then
              ωPrev + 1 else ωPrev) = ωPrev
            exact ite_eq_right hhit
          have hωNext_lt : adaptiveOmega inst augAfterUpdate hn O o (m + 1) r <
              inst.maxFeasibleCard := hωNext_eq.symm ▸ hωPrev_lt
          refine ⟨hωNext_lt, ?_⟩
          have hidxEq : (⟨adaptiveOmega inst augAfterUpdate hn O o (m + 1) r,
              Nat.lt_succ_of_lt (lt_of_lt_of_le hωNext_lt inst.maxFeasibleCard_le_card)⟩ :
              Fin (Fintype.card V + 1)) = idxPrev := by
            ext; exact hωNext_eq
          dsimp only
          rw [hidxEq, hωNext_eq]
          exact density_step_same_slot inst hfO_pos hden_pos hvalidNext (idx := idxPrev)
            (surrogate_G_le_evoUpdate inst augAfterUpdate poolPrev _ idxPrev) hXPrev_card
            hXPrev_bound hwonNext

/-- Exact formula expressing `adaptiveOmega` as the sum of adaptive-target hit indicators. -/
private theorem adaptiveOmega_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    (O : Finset V) (o : V) :
    ∀ (T : ℕ) (r : Fin T → EvoStepRand V),
      (adaptiveOmega inst augAfterUpdate hn O o T r : ℝ) =
        ∑ t : Fin T,
          let pref := prefixOf r t
          let tgt := adaptiveTarget inst hn O o
            (evoRunPrefix inst augAfterUpdate t.1 pref)
            (adaptiveOmega inst augAfterUpdate hn O o t.1 pref)
          if r t = ((true, tgt.1), singleFlip tgt.2) then (1 : ℝ) else 0 := by
  intro T
  induction T with
  | zero => intro r; simp [adaptiveOmega]
  | succ m ih =>
    intro r
    rw [Fin.sum_univ_castSucc]
    have hpref_cast : ∀ i : Fin m,
        prefixOf r i.castSucc = prefixOf (fun j : Fin m ↦ r j.castSucc) i := by
      intro i; funext k; simp
    have hpref_last : prefixOf r (Fin.last m) = fun j : Fin m ↦ r j.castSucc := by
      funext k; rw [prefixOf_apply]; rfl
    have hih := ih (fun j : Fin m ↦ r j.castSucc)
    have hsum_eq :
        (∑ i : Fin m,
          let pref := prefixOf r i.castSucc
          let tgt := adaptiveTarget inst hn O o
            (evoRunPrefix inst augAfterUpdate i.castSucc.1 pref)
            (adaptiveOmega inst augAfterUpdate hn O o i.castSucc.1 pref)
          if r i.castSucc = ((true, tgt.1), singleFlip tgt.2) then (1 : ℝ) else 0) =
        (adaptiveOmega inst augAfterUpdate hn O o m (fun j : Fin m ↦ r j.castSucc) : ℝ) := by
      rw [hih]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hpref_cast i]
    rw [hsum_eq]
    have hlast :
        (adaptiveOmega inst augAfterUpdate hn O o (m + 1) r : ℝ) =
        (adaptiveOmega inst augAfterUpdate hn O o m (fun j : Fin m ↦ r j.castSucc) : ℝ) +
          (let pref := prefixOf r (Fin.last m)
           let tgt := adaptiveTarget inst hn O o
             (evoRunPrefix inst augAfterUpdate (Fin.last m).1 pref)
             (adaptiveOmega inst augAfterUpdate hn O o (Fin.last m).1 pref)
           if r (Fin.last m) = ((true, tgt.1), singleFlip tgt.2) then (1 : ℝ) else 0) := by
      dsimp only
      rw [hpref_last]
      simp only [Fin.val_last]
      rw [adaptiveOmega]
      split_ifs <;> simp
    exact hlast

/-- Unified proof of **Theorem 1** (`th:po`, `main.tex:796-800`) valid for both the literal
pseudocode line order (`augAfterUpdate = false`) and the corrected line order
(`augAfterUpdate = true`). -/
theorem evoSMCWithOrder_half_approx {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (hn : 0 < Fintype.card V)
    {O : Finset V} (hO : inst.IsOptimal O) {T : ℕ}
    (hT1 : 4 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2 * (inst.maxFeasibleCard : ℝ) ≤ (T : ℝ))
    (hT2 : 16 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤ (T : ℝ)) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      ((evoSMCWithOrder inst augAfterUpdate hn T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal := by
  classical
  let π := Cslib.Probability.PMF.pi (fun _ : Fin T ↦ evoStepPMF V hn)
  let outFn : (Fin T → EvoStepRand V) → Finset V :=
    fun r ↦ (evoRunPrefix inst augAfterUpdate T r).output inst
  have hmap_eq :
      ((evoSMCWithOrder inst augAfterUpdate hn T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal =
      (π.toOuterMeasure {r | (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal := by
    unfold evoSMCWithOrder
    rw [toOuterMeasure_map_eq_preimage]
    rfl
  rw [hmap_eq]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl π
    {r | (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}
  suffices hfail :
      (π.toOuterMeasure {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal ≤
        1 / (Fintype.card V : ℝ) by
    change (π.toOuterMeasure {r | (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal +
      (π.toOuterMeasure {r | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)}).toReal = 1 at hcompl
    linarith
  rcases eq_or_lt_of_le (inst.f_nonneg O) with hfO0 | hfO_pos
  · have hemp : {r : Fin T → EvoStepRand V | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, ← hfO0, mul_zero]
      exact inst.f_nonneg _
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  have hOne : O.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, inst.empty_eq_zero] at hfO_pos
    exact lt_irrefl 0 hfO_pos
  obtain ⟨o, ho, homax⟩ := inst.exists_maxCostElem hOne
  let r₀ : EvoStepRand V := ((true, ⟨0, hn⟩), singleFlip o)
  let pBool : PMF Bool := (evoStepPMF V hn).map fun a ↦ decide (a = r₀)
  have hpBool_true : (pBool true).toReal = (evoStepPMF V hn r₀).toReal := by
    have h1 : pBool true = evoStepPMF V hn r₀ := by
      unfold pBool
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single r₀]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
  have hpBool_ge : 1 / (2 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2) ≤ (pBool true).toReal := by
    rw [hpBool_true]
    exact evoStepPMF_singleFlip_toReal_ge hn ⟨0, hn⟩ o
  have htail_base := evoSMC_goodMutation_count_tail hn pBool hpBool_ge hT1 hT2
  have hpi_bool_eq :
      (π.toOuterMeasure {u | (∑ t : Fin T, if u t = r₀ then (1 : ℝ) else 0) <
        (inst.maxFeasibleCard : ℝ)}).toReal =
      ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ pBool)).toOuterMeasure
        {y | (∑ t : Fin T, if y t then (1 : ℝ) else 0) < (inst.maxFeasibleCard : ℝ)}).toReal := by
    let proj : (Fin T → EvoStepRand V) → (Fin T → Bool) := fun u t ↦ decide (u t = r₀)
    have hpi_map : π.map proj = Cslib.Probability.PMF.pi (fun _ : Fin T ↦ pBool) := by
      simpa [π, pBool, proj] using
        (Cslib.Probability.PMF.pi_map (fun _ : Fin T ↦ evoStepPMF V hn)
          (fun _ a ↦ decide (a = r₀))).symm
    rw [← hpi_map, toOuterMeasure_map_eq_preimage]
    congr 2
    ext u
    simp [proj]
  have hK_pos : 1 ≤ inst.maxFeasibleCard :=
    le_trans (Finset.card_pos.mpr hOne) (inst.card_le_maxFeasibleCard hO.feasible)
  by_cases hfo : (1 / 2 : ℝ) * inst.f O ≤ inst.f {o}
  · -- Subcase 1: `{o}` alone already gives a `1/2`-approximation
    have hsub :
        {r : Fin T → EvoStepRand V | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} ⊆
        {r : Fin T → EvoStepRand V |
          (∑ t : Fin T, if r t = r₀ then (1 : ℝ) else 0) < (inst.maxFeasibleCard : ℝ)} := by
      intro r hr
      have hno : ∀ t : Fin T, r t ≠ r₀ := by
        intro t ht
        have hstep_win : ∀ k (hk : t.1 + 1 ≤ k) (hkT : k ≤ T),
            (1 / 2 : ℝ) * inst.f O ≤
              (evoRunPrefix inst augAfterUpdate k
                (fun i : Fin k ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hkT⟩)).bestVal inst := by
          intro k
          induction k with
          | zero => intro hk; omega
          | succ m ihm =>
            intro hk hkT
            rcases eq_or_lt_of_le hk with heq | hlt
            · have hm : m = t.1 := by omega
              subst hm
              let pref : Fin t.1 → EvoStepRand V := fun i ↦ r ⟨i.1, Nat.lt_trans i.2 t.2⟩
              have hG0 : (evoRunPrefix inst augAfterUpdate t.1 pref).G 0 = ∅ :=
                (evoRunPrefix_valid inst augAfterUpdate t.1 pref).G_zero_eq_empty
              have hS'_eq :
                  applyFlip ((evoRunPrefix inst augAfterUpdate t.1 pref).select
                    (r ⟨t.1, hkT⟩).1) (r ⟨t.1, hkT⟩).2 = {o} := by
                have hlast : r ⟨t.1, hkT⟩ = r₀ := ht
                rw [hlast]
                simpa [EvoPool.select_true, r₀, hG0] using
                  applyFlip_singleFlip_of_notMem (Finset.notMem_empty o)
              have ho_feas : inst.IsFeasible {o} :=
                inst.isFeasible_subset hO.feasible (Finset.singleton_subset_iff.mpr ho)
              have hfF := (evoUpdate_ge_candidate inst augAfterUpdate
                (evoRunPrefix inst augAfterUpdate t.1 pref) ho_feas).1
              have hEqPool :
                  evoRunPrefix inst augAfterUpdate (t.1 + 1)
                    (fun i : Fin (t.1 + 1) ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hkT⟩) =
                  evoUpdate inst augAfterUpdate
                    (evoRunPrefix inst augAfterUpdate t.1 pref) {o} := by
                change evoUpdate inst augAfterUpdate
                  (evoRunPrefix inst augAfterUpdate t.1 pref)
                  (applyFlip ((evoRunPrefix inst augAfterUpdate t.1 pref).select
                    (r ⟨t.1, hkT⟩).1) (r ⟨t.1, hkT⟩).2) = _
                rw [hS'_eq]
              rw [hEqPool]
              exact hfo.trans (hfF.trans
                ((evoUpdate inst augAfterUpdate
                  (evoRunPrefix inst augAfterUpdate t.1 pref) {o}).f_F_le_bestVal inst _))
            · have hm_ge : t.1 + 1 ≤ m := by omega
              have hprev := ihm hm_ge (Nat.le_of_succ_le hkT)
              exact hprev.trans (bestVal_le_evoUpdate inst augAfterUpdate
                (evoRunPrefix_valid inst augAfterUpdate m _) _)
        have hwinT := hstep_win T (Nat.succ_le_of_lt t.2) le_rfl
        rw [EvoPool.bestVal_eq_f_output] at hwinT
        exact hr hwinT
      have hsum0 : (∑ t : Fin T, if r t = r₀ then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ ite_eq_right (hno t)
      change (∑ t : Fin T, if r t = r₀ then (1 : ℝ) else 0) < (inst.maxFeasibleCard : ℝ)
      rw [hsum0]
      exact_mod_cast hK_pos
    have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := π.toOuterMeasure) hsub)
    exact hle.trans (hpi_bool_eq.trans_le htail_base)
  · -- Subcase 2: `f({o}) < (1/2) f(O)`, apply triangular adaptive coupling
    push Not at hfo
    let τ : ∀ t : Fin T, (Fin t.1 → EvoStepRand V) → (EvoStepRand V ≃ EvoStepRand V) :=
      fun t pref ↦
        let tgt := adaptiveTarget inst hn O o
          (evoRunPrefix inst augAfterUpdate t.1 pref)
          (adaptiveOmega inst augAfterUpdate hn O o t.1 pref)
        evoRandEquiv tgt.1 ⟨0, hn⟩ tgt.2 o
    have hτ_pres : ∀ (t : Fin T) (pref : Fin t.1 → EvoStepRand V) (a : EvoStepRand V),
        evoStepPMF V hn (τ t pref a) = evoStepPMF V hn a :=
      fun t pref a ↦ evoStepPMF_evoRandEquiv hn _ _ _ _ a
    let E_u : Set (Fin T → EvoStepRand V) :=
      {u | (∑ t : Fin T, if u t = r₀ then (1 : ℝ) else 0) < (inst.maxFeasibleCard : ℝ)}
    have hsub :
        {r : Fin T → EvoStepRand V | ¬ (1 / 2 : ℝ) * inst.f O ≤ inst.f (outFn r)} ⊆
        triangularMap τ ⁻¹' E_u := by
      intro r hr
      have hinv := adaptiveOmega_invariant inst augAfterUpdate hn hO.feasible ho homax hfO_pos hfo
        T r
      rcases hinv with hwon | ⟨hωlt, _, _, _⟩
      · rw [EvoPool.bestVal_eq_f_output] at hwon
        exact absurd hwon hr
      · change (∑ t : Fin T, if triangularMap τ r t = r₀ then (1 : ℝ) else 0) <
          (inst.maxFeasibleCard : ℝ)
        have hsumEq :
            (∑ t : Fin T, if triangularMap τ r t = r₀ then (1 : ℝ) else 0) =
            (adaptiveOmega inst augAfterUpdate hn O o T r : ℝ) := by
          rw [adaptiveOmega_eq_sum inst augAfterUpdate hn O o T r]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only
          set pref := prefixOf r t
          set tgt := adaptiveTarget inst hn O o
            (evoRunPrefix inst augAfterUpdate t.1 pref)
            (adaptiveOmega inst augAfterUpdate hn O o t.1 pref)
          have hiff : triangularMap τ r t = r₀ ↔ r t = ((true, tgt.1), singleFlip tgt.2) := by
            rw [triangularMap_apply]
            change evoRandEquiv tgt.1 ⟨0, hn⟩ tgt.2 o (r t) = r₀ ↔ _
            dsimp only [r₀]
            rw [← evoRandEquiv_apply_target tgt.1 ⟨0, hn⟩ tgt.2 o]
            exact (evoRandEquiv tgt.1 ⟨0, hn⟩ tgt.2 o).injective.eq_iff
          by_cases hc : r t = ((true, tgt.1), singleFlip tgt.2)
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h ↦ hc (hiff.mp h)), ite_eq_right hc]
        rw [hsumEq]
        exact_mod_cast hωlt
    have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := π.toOuterMeasure) hsub)
    have hpre := congrArg ENNReal.toReal
      (pi_toOuterMeasure_preimage_triangularMap (evoStepPMF V hn) τ hτ_pres E_u)
    exact hle.trans (hpre.trans_le (hpi_bool_eq.trans_le htail_base))

/-- **Theorem 1** (`th:po`, `main.tex:796-800`): after
`T ≥ max(4 e n² K_β, 16 e n² log n)` iterations, **literal Algorithm 1 (`evo-SMC`)** outputs a
feasible subset `X` satisfying `f(X) ≥ (1 / 2) * f(OPT_β)` with probability at least
`1 - 1 / n`. -/
theorem evoSMC_half_approx {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V)
    {O : Finset V} (hO : inst.IsOptimal O) {T : ℕ}
    (hT1 : 4 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2 * (inst.maxFeasibleCard : ℝ) ≤ (T : ℝ))
    (hT2 : 16 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤ (T : ℝ)) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      ((evoSMC inst hn T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal :=
  evoSMCWithOrder_half_approx inst false hn hO hT1 hT2

/-- **Theorem 1** (`th:po`) for the corrected-order variant `evoSMCFixed` (`G_i ← S'` before
`Q`). -/
theorem evoSMCFixed_half_approx {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V)
    {O : Finset V} (hO : inst.IsOptimal O) {T : ℕ}
    (hT1 : 4 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2 * (inst.maxFeasibleCard : ℝ) ≤ (T : ℝ))
    (hT2 : 16 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤ (T : ℝ)) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      ((evoSMCFixed inst hn T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f O ≤ inst.f X}).toReal :=
  evoSMCWithOrder_half_approx inst true hn hO hT1 hT2

/-- Every output in the support of `evoSMC` is feasible (`c(X) ≤ β`). -/
theorem evoSMC_support_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (hn : 0 < Fintype.card V) (T : ℕ)
    {X : Finset V} (hX : X ∈ (evoSMC inst hn T).support) :
    inst.IsFeasible X := by
  unfold evoSMC evoSMCWithOrder at hX
  rw [PMF.support_map] at hX
  obtain ⟨r, _, rfl⟩ := hX
  exact EvoPool.isFeasible_output (evoRunPrefix_valid inst false T r).allFeasible

end Papers.arxiv_2405_05942

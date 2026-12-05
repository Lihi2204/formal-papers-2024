module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.GamblerRuin.GeneratingFunction
public import TauCeti.Probability.Process.MarkovChain

/-!
# Three-Player "All In" Betting Game: Markov Chain and Elimination Probabilities

This module formalizes the three-player "all in" betting game introduced by Angel and Holmes and
analyzed in Section 1, Section 2, and Appendix A of He and Holmes (`arXiv:2410.15329`).

Three players begin with positive real capital ("stack sizes") `(x, y, z) ∈ ℝ³`. At each round, if
all three players hold positive capital, two players are chosen uniformly at random (three pairs,
each with probability `1 / 3`) to bet on a fair coin toss (each outcome with probability `1 / 2`)
for the maximum allowed wager `min a b` equal to the poorer player's stack. The first player to
reach `0` capital is eliminated and declared the loser.

## Main declarations

* `Papers.arxiv_2410_15329.allInKernel`: the discrete-time Markov transition kernel on `ℝ × ℝ × ℝ`
  giving equal weight `1 / 6` to each of the six one-round outcomes.
* `Papers.arxiv_2410_15329.elimAtRound`, `Papers.arxiv_2410_15329.loseProb`: the probability
  `h_n(x, y, z)` that player 1 is eliminated in round `n` and the total probability `f(x, y, z)`
  that player 1 is eliminated first.
* `Papers.arxiv_2410_15329.roundElimFormula`,
  `Papers.arxiv_2410_15329.elimAtRound_eq_roundElimFormula`: the explicit recursive formula
  (`\eqref{h1}`, `\eqref{hrecursion}`) and its identity with `elimAtRound`.
* `Papers.arxiv_2410_15329.loseProb_swap_snd_trd`, `Papers.arxiv_2410_15329.loseProb_diag`,
  `Papers.arxiv_2410_15329.loseProb_smul`: symmetry in players 2 and 3, exact equal-stack
  value `1 / 3`, and positive scale invariance.
* `Papers.arxiv_2410_15329.loseProb_le_four_fifths`,
  `Papers.arxiv_2410_15329.loseProb_eq_stacks_le_two_thirds`: uniform upper bounds
  `f(x, y, z) ≤ 4 / 5` and `f(x, z, z) ≤ 2 / 3` (`\eqref{lem:frac15}`).
* `Papers.arxiv_2410_15329.loseProb_sub_loseProb_ge`: the `n`-round truncation lower bound on
  `f(x₁, y₁, z₁) - f(x₂, y₂, z₂)`.
* `Papers.arxiv_2410_15329.roundElimFormula_two_of_lt`,
  `Papers.arxiv_2410_15329.roundElimFormula_two_swap_of_lt`: the explicit two-round expansions
  on `0 < x < y < z`.

## Source correspondence

* `\label{fig:dtmc}` (`dtmc.tex` & Section 1): `step₁`–`step₆`, `allInKernel`.
* Section 1 (`arXiv:2410.15329`, lines 96, 125, 135): `loseProb_smul`, `loseProb_swap_snd_trd`,
  `loseProb_diag`.
* Section 2 unlabelled lemma & `\eqref{lem:frac15}`: `one_sub_loseProb_ge_one_fifth`,
  `loseProb_le_four_fifths`, `loseProb_eq_stacks_le_two_thirds`.
* `\eqref{h1}` and `\eqref{hrecursion}`: `roundElimFormula`, `elimAtRound_eq_roundElimFormula`.
* `\label{lem:use_me}`: `loseProb_sub_loseProb_ge`.
* `\label{sec:hrec-eg}` & `\label{fig:hrec-eg}` (`hrec.tex`): `roundElimFormula_two_of_lt`,
  `roundElimFormula_two_swap_of_lt`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal BigOperators

namespace Papers.arxiv_2410_15329

/-! ### 1. One-step transitions and discrete-time Markov chain on `ℝ × ℝ × ℝ` -/

/-- Outcome 1: players 1 and 2 compete and player 1 loses `min x y`. -/
def step₁ (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 - min s.1 s.2.1, s.2.1 + min s.1 s.2.1, s.2.2)

/-- Outcome 2: players 1 and 2 compete and player 1 wins `min x y`. -/
def step₂ (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + min s.1 s.2.1, s.2.1 - min s.1 s.2.1, s.2.2)

/-- Outcome 3: players 1 and 3 compete and player 1 loses `min x z`. -/
def step₃ (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 - min s.1 s.2.2, s.2.1, s.2.2 + min s.1 s.2.2)

/-- Outcome 4: players 1 and 3 compete and player 1 wins `min x z`. -/
def step₄ (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + min s.1 s.2.2, s.2.1, s.2.2 - min s.1 s.2.2)

/-- Outcome 5: players 2 and 3 compete and player 2 loses `min y z`. -/
def step₅ (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1, s.2.1 - min s.2.1 s.2.2, s.2.2 + min s.2.1 s.2.2)

/-- Outcome 6: players 2 and 3 compete and player 2 wins `min y z`. -/
def step₆ (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1, s.2.1 + min s.2.1 s.2.2, s.2.2 - min s.2.1 s.2.2)

private lemma measurable_step₁ : Measurable step₁ := by
  unfold step₁; fun_prop

private lemma measurable_step₂ : Measurable step₂ := by
  unfold step₂; fun_prop

private lemma measurable_step₃ : Measurable step₃ := by
  unfold step₃; fun_prop

private lemma measurable_step₄ : Measurable step₄ := by
  unfold step₄; fun_prop

private lemma measurable_step₅ : Measurable step₅ := by
  unfold step₅; fun_prop

private lemma measurable_step₆ : Measurable step₆ := by
  unfold step₆; fun_prop

/-- Total capital is conserved by all six one-step transitions. -/
theorem step_sum_eq (s : ℝ × ℝ × ℝ) :
    (step₁ s).1 + (step₁ s).2.1 + (step₁ s).2.2 = s.1 + s.2.1 + s.2.2 ∧
    (step₂ s).1 + (step₂ s).2.1 + (step₂ s).2.2 = s.1 + s.2.1 + s.2.2 ∧
    (step₃ s).1 + (step₃ s).2.1 + (step₃ s).2.2 = s.1 + s.2.1 + s.2.2 ∧
    (step₄ s).1 + (step₄ s).2.1 + (step₄ s).2.2 = s.1 + s.2.1 + s.2.2 ∧
    (step₅ s).1 + (step₅ s).2.1 + (step₅ s).2.2 = s.1 + s.2.1 + s.2.2 ∧
    (step₆ s).1 + (step₆ s).2.1 + (step₆ s).2.2 = s.1 + s.2.1 + s.2.2 := by
  simp only [step₁, step₂, step₃, step₄, step₅, step₆]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The one-step Markov transition kernel on `ℝ × ℝ × ℝ` assigning probability `1 / 6` to each of
the six possible head-to-head all-in outcomes. -/
noncomputable def allInKernel : Kernel (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  toFun s :=
    (1 / 6 : ℝ≥0∞) •
      (Measure.dirac (step₁ s) + Measure.dirac (step₂ s) + Measure.dirac (step₃ s) +
       Measure.dirac (step₄ s) + Measure.dirac (step₅ s) + Measure.dirac (step₆ s))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ hA, smul_eq_mul]
    have hm1 : Measurable (1 : ℝ × ℝ × ℝ → ℝ≥0∞) := measurable_const
    exact ((((((hm1.indicator hA).comp measurable_step₁).add
      ((hm1.indicator hA).comp measurable_step₂)).add
      ((hm1.indicator hA).comp measurable_step₃)).add
      ((hm1.indicator hA).comp measurable_step₄)).add
      ((hm1.indicator hA).comp measurable_step₅)).add
      ((hm1.indicator hA).comp measurable_step₆) |>.const_mul (1 / 6 : ℝ≥0∞)

private lemma allInKernel_apply (s : ℝ × ℝ × ℝ) :
    allInKernel s =
      (1 / 6 : ℝ≥0∞) •
        (Measure.dirac (step₁ s) + Measure.dirac (step₂ s) + Measure.dirac (step₃ s) +
         Measure.dirac (step₄ s) + Measure.dirac (step₅ s) + Measure.dirac (step₆ s)) :=
  rfl

/-- `allInKernel` is a Markov kernel on `ℝ × ℝ × ℝ`. -/
instance instIsMarkovKernelAllInKernel : IsMarkovKernel allInKernel where
  isProbabilityMeasure s := by
    refine ⟨?_⟩
    simp only [allInKernel_apply, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Expectation of a bounded measurable function under one step of `allInKernel`. -/
theorem integral_allInKernel {g : ℝ × ℝ × ℝ → ℝ} (hg : Measurable g)
    (hb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (s : ℝ × ℝ × ℝ) :
    ∫ y, g y ∂(allInKernel s) =
      (1 / 6 : ℝ) * (g (step₁ s) + g (step₂ s) + g (step₃ s) +
        g (step₄ s) + g (step₅ s) + g (step₆ s)) := by
  obtain ⟨_, _⟩ := hb
  have hint : ∀ f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Integrable g (Measure.dirac (f s)) :=
    fun _ ↦ integrable_dirac eNorm_lt_top
  have h12 : Integrable g (Measure.dirac (step₁ s) + Measure.dirac (step₂ s)) :=
    (hint step₁).add_measure (hint step₂)
  have h123 : Integrable g
      (Measure.dirac (step₁ s) + Measure.dirac (step₂ s) + Measure.dirac (step₃ s)) :=
    h12.add_measure (hint step₃)
  have h1234 : Integrable g
      (Measure.dirac (step₁ s) + Measure.dirac (step₂ s) + Measure.dirac (step₃ s) +
        Measure.dirac (step₄ s)) :=
    h123.add_measure (hint step₄)
  have h12345 : Integrable g
      (Measure.dirac (step₁ s) + Measure.dirac (step₂ s) + Measure.dirac (step₃ s) +
        Measure.dirac (step₄ s) + Measure.dirac (step₅ s)) :=
    h1234.add_measure (hint step₅)
  rw [allInKernel_apply, integral_smul_measure,
    integral_add_measure h12345 (hint step₆),
    integral_add_measure h1234 (hint step₅),
    integral_add_measure h123 (hint step₄),
    integral_add_measure h12 (hint step₃),
    integral_add_measure (hint step₁) (hint step₂),
    integral_dirac' (f := g) _ hg.stronglyMeasurable,
    integral_dirac' (f := g) _ hg.stronglyMeasurable,
    integral_dirac' (f := g) _ hg.stronglyMeasurable,
    integral_dirac' (f := g) _ hg.stronglyMeasurable,
    integral_dirac' (f := g) _ hg.stronglyMeasurable,
    integral_dirac' (f := g) _ hg.stronglyMeasurable]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Along the Markov chain trajectory started at `s`, total capital `x + y + z` is almost surely
preserved at every step `n`. -/
theorem ae_sum_eq_markovChainLaw (s : ℝ × ℝ × ℝ) (n : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) allInKernel,
      (ω n).1 + (ω n).2.1 + (ω n).2.2 = s.1 + s.2.1 + s.2.2 := by
  induction n with
  | zero =>
    have h0 : MeasurableSet {x : ℝ × ℝ × ℝ | x.1 + x.2.1 + x.2.2 = s.1 + s.2.1 + s.2.2} :=
      isClosed_eq (by fun_prop) continuous_const |>.measurableSet
    rw [ae_iff]
    change (markovChainLaw (Measure.dirac s) allInKernel)
      ((fun ω : ℕ → ℝ × ℝ × ℝ ↦ ω 0) ⁻¹'
        {x : ℝ × ℝ × ℝ | x.1 + x.2.1 + x.2.2 = s.1 + s.2.1 + s.2.2}ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) h0.compl,
      markovChainLaw_map_eval_zero, Measure.dirac_apply' s h0.compl]
    simp
  | succ n ih =>
    have hstep : ∀ x : ℝ × ℝ × ℝ, ∀ᵐ y ∂allInKernel x,
        y.1 + y.2.1 + y.2.2 = x.1 + x.2.1 + x.2.2 := by
      intro x
      rw [ae_iff]
      have h := step_sum_eq x
      simp [allInKernel_apply, Measure.dirac_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.1, h.2.2.2.2.2]
    have hrel : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) allInKernel,
        (ω (n + 1)).1 + (ω (n + 1)).2.1 + (ω (n + 1)).2.2 =
          (ω n).1 + (ω n).2.1 + (ω n).2.2 := by
      have hm : MeasurableSet {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
          p.2.1 + p.2.2.1 + p.2.2.2 = p.1.1 + p.1.2.1 + p.1.2.2} :=
        isClosed_eq (by fun_prop) (by fun_prop) |>.measurableSet
      have hpair := markovChainLaw_map_pair_succ (Measure.dirac s) allInKernel n
      rw [ae_iff]
      have hpre : {ω : ℕ → ℝ × ℝ × ℝ |
          ¬((ω (n + 1)).1 + (ω (n + 1)).2.1 + (ω (n + 1)).2.2 =
            (ω n).1 + (ω n).2.1 + (ω n).2.2)} =
          (fun ω : ℕ → ℝ × ℝ × ℝ ↦ (ω n, ω (n + 1))) ⁻¹'
            {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
              p.2.1 + p.2.2.1 + p.2.2.2 = p.1.1 + p.1.2.1 + p.1.2.2}ᶜ := rfl
      rw [hpre, ← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
        hm.compl, hpair, Measure.compProd_apply hm.compl]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards with x
      have hx := hstep x
      rw [ae_iff] at hx
      convert hx using 2
      ext y
      simp
    filter_upwards [ih, hrel] with ω h1 h2
    exact h2.trans h1

/-! ### 2. Elimination events, `elimAtRound`, `loseProb`, and the recursion `roundElimFormula` -/

/-- Absorbing state set where player 1 has been eliminated (`x ≤ 0`) while players 2 and 3 still
hold positive capital. -/
def player1ElimSet : Set (ℝ × ℝ × ℝ) :=
  {s | s.1 ≤ 0 ∧ 0 < s.2.1 ∧ 0 < s.2.2}

/-- Absorbing state set where the game has ended (`x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0`) without player 1 being
the unique eliminated player. -/
def otherElimSet : Set (ℝ × ℝ × ℝ) :=
  {s | s.1 ≤ 0 ∨ s.2.1 ≤ 0 ∨ s.2.2 ≤ 0} \ player1ElimSet

private lemma measurableSet_player1ElimSet : MeasurableSet player1ElimSet :=
  (isClosed_le continuous_fst continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet.inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).measurableSet)

private lemma measurableSet_otherElimSet : MeasurableSet otherElimSet := by
  have hunion : MeasurableSet {s : ℝ × ℝ × ℝ | s.1 ≤ 0 ∨ s.2.1 ≤ 0 ∨ s.2.2 ≤ 0} :=
    ((isClosed_le continuous_fst continuous_const).measurableSet.union
      ((isClosed_le (continuous_fst.comp continuous_snd) continuous_const).measurableSet.union
        (isClosed_le (continuous_snd.comp continuous_snd) continuous_const).measurableSet))
  exact hunion.diff measurableSet_player1ElimSet

private lemma disjoint_elimSets : Disjoint player1ElimSet otherElimSet :=
  disjoint_sdiff_self_right

private lemma union_elimSets :
    player1ElimSet ∪ otherElimSet = {s : ℝ × ℝ × ℝ | s.1 ≤ 0 ∨ s.2.1 ≤ 0 ∨ s.2.2 ≤ 0} := by
  ext s
  simp only [player1ElimSet, otherElimSet, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
  tauto

private lemma notMem_union_elimSets_iff {x y z : ℝ} :
    (x, y, z) ∉ player1ElimSet ∪ otherElimSet ↔ 0 < x ∧ 0 < y ∧ 0 < z := by
  rw [union_elimSets, Set.mem_ofPred_eq]
  push Not
  rfl

/-- Probability `h_n(x, y, z)` that player 1 is eliminated at exact round `n` when starting with
initial stacks `(x, y, z)`. -/
noncomputable def elimAtRound (n : ℕ) (x y z : ℝ) : ℝ :=
  allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (x, y, z) n

/-- Probability `f(x, y, z)` that player 1 is eliminated first when starting with initial stacks
`(x, y, z)`. -/
noncomputable def loseProb (x y z : ℝ) : ℝ :=
  allInKernel.hitBeforeProb player1ElimSet otherElimSet (x, y, z)

/-- Explicit recursive formula for the round-`n` elimination probability `h_n(x, y, z)`
(`\eqref{h1}` and `\eqref{hrecursion}`). -/
@[expose] noncomputable def roundElimFormula : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, x, y, z =>
      if 0 < x ∧ 0 < y ∧ 0 < z then
        (1 / 6 : ℝ) * ((if x ≤ y then 1 else 0) + (if x ≤ z then 1 else 0))
      else 0
  | n + 2, a, b, c =>
      if 0 < a ∧ 0 < b ∧ 0 < c then
        (1 / 6 : ℝ) *
          (roundElimFormula (n + 1) (2 * a) (b - a) c +
           roundElimFormula (n + 1) (2 * a) b (c - a) +
           roundElimFormula (n + 1) (a - b) (2 * b) c +
           roundElimFormula (n + 1) a (2 * b) (c - b) +
           roundElimFormula (n + 1) (a - c) b (2 * c) +
           roundElimFormula (n + 1) a (b - c) (2 * c))
      else 0

/-- Base equation `h₀(x, y, z) = 0`. -/
lemma roundElimFormula_zero (x y z : ℝ) : roundElimFormula 0 x y z = 0 := rfl

/-- One-round equation for `h₁(x, y, z)`. -/
lemma roundElimFormula_one (x y z : ℝ) :
    roundElimFormula 1 x y z =
      if 0 < x ∧ 0 < y ∧ 0 < z then
        (1 / 6 : ℝ) * ((if x ≤ y then 1 else 0) + (if x ≤ z then 1 else 0))
      else 0 := rfl

/-- Recursive equation for `h_{n+2}(a, b, c)`. -/
lemma roundElimFormula_succ_succ (n : ℕ) (a b c : ℝ) :
    roundElimFormula (n + 2) a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then
        (1 / 6 : ℝ) *
          (roundElimFormula (n + 1) (2 * a) (b - a) c +
           roundElimFormula (n + 1) (2 * a) b (c - a) +
           roundElimFormula (n + 1) (a - b) (2 * b) c +
           roundElimFormula (n + 1) a (2 * b) (c - b) +
           roundElimFormula (n + 1) (a - c) b (2 * c) +
           roundElimFormula (n + 1) a (b - c) (2 * c))
      else 0 := rfl

/-- `roundElimFormula n x y z` vanishes whenever any coordinate is non-positive. -/
lemma roundElimFormula_eq_zero_of_not_pos {n : ℕ} {x y z : ℝ} (h : ¬(0 < x ∧ 0 < y ∧ 0 < z)) :
    roundElimFormula n x y z = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp [roundElimFormula, h]
    | succ m => simp [roundElimFormula, h]

private lemma hitBeforeAtProb_zero_player1_of_pos {x y z : ℝ} (hx : 0 < x) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (x, y, z) 0 = 0 := by
  refine allInKernel.hitBeforeAtProb_zero_of_notMem measurableSet_player1ElimSet ?_
  simp only [player1ElimSet, Set.mem_ofPred_eq]
  rintro ⟨hle, _⟩
  linarith

private lemma hitBeforeAtProb_zero_player1_of_le_zero {x y z : ℝ} (hx : x ≤ 0) (hy : 0 < y)
    (hz : 0 < z) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (x, y, z) 0 = 1 := by
  refine allInKernel.hitBeforeAtProb_zero_of_mem measurableSet_player1ElimSet ?_
  exact ⟨hx, hy, hz⟩

private lemma hitBeforeAtProb_succ_eq_six_sum (n : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (a, b, c) (n + 1) =
      (1 / 6 : ℝ) *
        (allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₁ (a, b, c)) n +
         allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₂ (a, b, c)) n +
         allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₃ (a, b, c)) n +
         allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₄ (a, b, c)) n +
         allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₅ (a, b, c)) n +
         allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₆ (a, b, c)) n) := by
  rw [allInKernel.hitBeforeAtProb_succ_eq_integral measurableSet_player1ElimSet
    measurableSet_otherElimSet (notMem_union_elimSets_iff.mpr ⟨ha, hb, hc⟩) n]
  exact integral_allInKernel
    (allInKernel.measurable_hitBeforeAtProb
      measurableSet_player1ElimSet measurableSet_otherElimSet n)
    ⟨1, fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (allInKernel.hitBeforeAtProb_nonneg _ _ s n)]
      exact allInKernel.hitBeforeAtProb_le_one _ _ s n⟩
    (a, b, c)

private lemma hitBeforeAtProb_one_eq_roundElimFormula_one (x y z : ℝ) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (x, y, z) 1 =
      roundElimFormula 1 x y z := by
  by_cases hpos : 0 < x ∧ 0 < y ∧ 0 < z
  · obtain ⟨hx, hy, hz⟩ := hpos
    rw [hitBeforeAtProb_succ_eq_six_sum 0 hx hy hz]
    have h1 : allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₁ (x, y, z)) 0 =
        if x ≤ y then 1 else 0 := by
      simp only [step₁]
      split_ifs with hxy
      · rw [min_eq_left hxy]
        exact hitBeforeAtProb_zero_player1_of_le_zero (by linarith) (by linarith) hz
      · push Not at hxy
        rw [min_eq_right hxy.le]
        exact hitBeforeAtProb_zero_player1_of_pos (by linarith)
    have h2 : allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₂ (x, y, z)) 0 = 0 := by
      simp only [step₂]
      have hmin : 0 < min x y := lt_min hx hy
      exact hitBeforeAtProb_zero_player1_of_pos (by linarith)
    have h3 : allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₃ (x, y, z)) 0 =
        if x ≤ z then 1 else 0 := by
      simp only [step₃]
      split_ifs with hxz
      · rw [min_eq_left hxz]
        exact hitBeforeAtProb_zero_player1_of_le_zero (by linarith) hy (by linarith)
      · push Not at hxz
        rw [min_eq_right hxz.le]
        exact hitBeforeAtProb_zero_player1_of_pos (by linarith)
    have h4 : allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₄ (x, y, z)) 0 = 0 := by
      simp only [step₄]
      have hmin : 0 < min x z := lt_min hx hz
      exact hitBeforeAtProb_zero_player1_of_pos (by linarith)
    have h5 : allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₅ (x, y, z)) 0 = 0 :=
      hitBeforeAtProb_zero_player1_of_pos hx
    have h6 : allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₆ (x, y, z)) 0 = 0 :=
      hitBeforeAtProb_zero_player1_of_pos hx
    rw [h1, h2, h3, h4, h5, h6]
    simp only [roundElimFormula, hx, hy, hz, and_self, ↓reduceIte]
    ring
  · have hmem : (x, y, z) ∈ player1ElimSet ∪ otherElimSet :=
      not_not.mp (notMem_union_elimSets_iff.not.mpr hpos)
    rw [allInKernel.hitBeforeAtProb_succ_of_mem_union measurableSet_player1ElimSet
      measurableSet_otherElimSet hmem 0, roundElimFormula_eq_zero_of_not_pos hpos]

private lemma hitBeforeAtProb_succ_of_not_pos (m : ℕ) (u v w : ℝ)
    (hnot : ¬(0 < u ∧ 0 < v ∧ 0 < w)) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (u, v, w) (m + 1) = 0 :=
  allInKernel.hitBeforeAtProb_succ_of_mem_union measurableSet_player1ElimSet
    measurableSet_otherElimSet (not_not.mp (notMem_union_elimSets_iff.not.mpr hnot)) m

private lemma pair_step_sum_eq (m : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₁ (a, b, c)) (m + 1) +
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₂ (a, b, c)) (m + 1) =
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (2 * a, b - a, c) (m + 1) +
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (a - b, 2 * b, c) (m + 1) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : step₁ (a, b, c) = (0, b + a, c) := by simp [step₁, min_eq_left hlt.le]
    have h2 : step₂ (a, b, c) = (2 * a, b - a, c) := by
      simp only [step₂, min_eq_left hlt.le]; ring_nf
    rw [h1, h2, hitBeforeAtProb_succ_of_not_pos m 0 (b + a) c (by rintro ⟨h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (a - b) (2 * b) c (by rintro ⟨h, _⟩; linarith)]
    ring
  · have h1 : step₁ (a, a, c) = (0, 2 * a, c) := by simp only [step₁, min_self]; ring_nf
    have h2 : step₂ (a, a, c) = (2 * a, 0, c) := by simp only [step₂, min_self]; ring_nf
    rw [h1, h2, hitBeforeAtProb_succ_of_not_pos m 0 (2 * a) c (by rintro ⟨h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (2 * a) 0 c (by rintro ⟨_, h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (2 * a) (a - a) c (by rintro ⟨_, h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (a - a) (2 * a) c (by rintro ⟨h, _⟩; linarith)]
  · have h1 : step₁ (a, b, c) = (a - b, 2 * b, c) := by
      simp only [step₁, min_eq_right hgt.le]; ring_nf
    have h2 : step₂ (a, b, c) = (a + b, 0, c) := by simp [step₂, min_eq_right hgt.le]
    rw [h1, h2, hitBeforeAtProb_succ_of_not_pos m (a + b) 0 c (by rintro ⟨_, h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (2 * a) (b - a) c (by rintro ⟨_, h, _⟩; linarith)]
    ring

private lemma pair_step_sum_xz (m : ℕ) (a : ℝ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₃ (a, b, c)) (m + 1) +
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₄ (a, b, c)) (m + 1) =
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (2 * a, b, c - a) (m + 1) +
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (a - c, b, 2 * c) (m + 1) := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · have h3 : step₃ (a, b, c) = (0, b, c + a) := by simp [step₃, min_eq_left hlt.le]
    have h4 : step₄ (a, b, c) = (2 * a, b, c - a) := by
      simp only [step₄, min_eq_left hlt.le]; ring_nf
    rw [h3, h4, hitBeforeAtProb_succ_of_not_pos m 0 b (c + a) (by rintro ⟨h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (a - c) b (2 * c) (by rintro ⟨h, _⟩; linarith)]
    ring
  · have h3 : step₃ (a, b, a) = (0, b, 2 * a) := by simp only [step₃, min_self]; ring_nf
    have h4 : step₄ (a, b, a) = (2 * a, b, 0) := by simp only [step₄, min_self]; ring_nf
    rw [h3, h4, hitBeforeAtProb_succ_of_not_pos m 0 b (2 * a) (by rintro ⟨h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (2 * a) b 0 (by rintro ⟨_, _, h⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (2 * a) b (a - a) (by rintro ⟨_, _, h⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (a - a) b (2 * a) (by rintro ⟨h, _⟩; linarith)]
  · have h3 : step₃ (a, b, c) = (a - c, b, 2 * c) := by
      simp only [step₃, min_eq_right hgt.le]; ring_nf
    have h4 : step₄ (a, b, c) = (a + c, b, 0) := by simp [step₄, min_eq_right hgt.le]
    rw [h3, h4, hitBeforeAtProb_succ_of_not_pos m (a + c) b 0 (by rintro ⟨_, _, h⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m (2 * a) b (c - a) (by rintro ⟨_, _, h⟩; linarith)]
    ring

private lemma pair_step_sum_yz (m : ℕ) (b : ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₅ (a, b, c)) (m + 1) +
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₆ (a, b, c)) (m + 1) =
    allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (a, 2 * b, c - b) (m + 1) +
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (a, b - c, 2 * c) (m + 1) := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · have h5 : step₅ (a, b, c) = (a, 0, c + b) := by simp [step₅, min_eq_left hlt.le]
    have h6 : step₆ (a, b, c) = (a, 2 * b, c - b) := by
      simp only [step₆, min_eq_left hlt.le]; ring_nf
    rw [h5, h6, hitBeforeAtProb_succ_of_not_pos m a 0 (c + b) (by rintro ⟨_, h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m a (b - c) (2 * c) (by rintro ⟨_, h, _⟩; linarith)]
    ring
  · have h5 : step₅ (a, b, b) = (a, 0, 2 * b) := by simp only [step₅, min_self]; ring_nf
    have h6 : step₆ (a, b, b) = (a, 2 * b, 0) := by simp only [step₆, min_self]; ring_nf
    rw [h5, h6, hitBeforeAtProb_succ_of_not_pos m a 0 (2 * b) (by rintro ⟨_, h, _⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m a (2 * b) 0 (by rintro ⟨_, _, h⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m a (2 * b) (b - b) (by rintro ⟨_, _, h⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m a (b - b) (2 * b) (by rintro ⟨_, h, _⟩; linarith)]
  · have h5 : step₅ (a, b, c) = (a, b - c, 2 * c) := by
      simp only [step₅, min_eq_right hgt.le]; ring_nf
    have h6 : step₆ (a, b, c) = (a, b + c, 0) := by simp [step₆, min_eq_right hgt.le]
    rw [h5, h6, hitBeforeAtProb_succ_of_not_pos m a (b + c) 0 (by rintro ⟨_, _, h⟩; linarith),
      hitBeforeAtProb_succ_of_not_pos m a (2 * b) (c - b) (by rintro ⟨_, _, h⟩; linarith)]
    ring

/-- For every round `n ≥ 1` and initial stacks `(x, y, z) ∈ ℝ³`, the Markov-chain round-`n`
elimination probability `elimAtRound n x y z` equals `roundElimFormula n x y z`
(`\eqref{h1}`, `\eqref{hrecursion}`). -/
theorem elimAtRound_eq_roundElimFormula {n : ℕ} (hn : 1 ≤ n) (x y z : ℝ) :
    elimAtRound n x y z = roundElimFormula n x y z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m generalizing x y z with
  | zero => exact hitBeforeAtProb_one_eq_roundElimFormula_one x y z
  | succ k ih =>
    rw [elimAtRound]
    by_cases hpos : 0 < x ∧ 0 < y ∧ 0 < z
    · obtain ⟨hx, hy, hz⟩ := hpos
      rw [hitBeforeAtProb_succ_eq_six_sum (k + 1) hx hy hz]
      have hxy := pair_step_sum_eq k x hy z
      have hxz := pair_step_sum_xz k x hz y
      have hyz := pair_step_sum_yz k y hz x
      have hrearr :
          allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₁ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₂ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₃ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₄ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₅ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₆ (x, y, z)) (k + 1) =
          (allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₁ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₂ (x, y, z)) (k + 1)) +
          (allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₃ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₄ (x, y, z)) (k + 1)) +
          (allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₅ (x, y, z)) (k + 1) +
            allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (step₆ (x, y, z)) (k + 1)) := by
        ring
      rw [hrearr, hxy, hxz, hyz]
      simp only [elimAtRound] at ih
      have hk1 : 1 ≤ k.succ := Nat.succ_pos k
      rw [ih (2 * x) (y - x) z hk1, ih (x - y) (2 * y) z hk1, ih (2 * x) y (z - x) hk1,
        ih (x - z) y (2 * z) hk1, ih x (2 * y) (z - y) hk1, ih x (y - z) (2 * z) hk1]
      simp only [roundElimFormula, hx, hy, hz, and_self, ↓reduceIte]
      ring
    · have hmem : (x, y, z) ∈ player1ElimSet ∪ otherElimSet :=
        not_not.mp (notMem_union_elimSets_iff.not.mpr hpos)
      rw [allInKernel.hitBeforeAtProb_succ_of_mem_union measurableSet_player1ElimSet
        measurableSet_otherElimSet hmem (k + 1), roundElimFormula_eq_zero_of_not_pos hpos]

private lemma summable_hitBeforeAtProb_elim (x y z : ℝ) :
    Summable fun n : ℕ ↦ allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (x, y, z) n := by
  refine summable_of_sum_range_le (c := 1)
    (fun n ↦ allInKernel.hitBeforeAtProb_nonneg _ _ _ n) fun N ↦ ?_
  simp only [Kernel.hitBeforeAtProb_def, measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    ← measure_biUnion_finset (fun i _ j _ hij ↦
      pairwiseDisjoint_hitBeforeAtEvent player1ElimSet otherElimSet hij)
      (fun n _ ↦ measurableSet_hitBeforeAtEvent measurableSet_player1ElimSet
        measurableSet_otherElimSet n)]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `roundElimFormula n x y z` is nonnegative. -/
theorem roundElimFormula_nonneg (n : ℕ) (x y z : ℝ) : 0 ≤ roundElimFormula n x y z := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [roundElimFormula]
  · rw [← elimAtRound_eq_roundElimFormula (Nat.one_le_iff_ne_zero.mpr hn)]
    exact allInKernel.hitBeforeAtProb_nonneg _ _ (x, y, z) n

/-- `roundElimFormula n x y z` is at most `1`. -/
theorem roundElimFormula_le_one (n : ℕ) (x y z : ℝ) : roundElimFormula n x y z ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [roundElimFormula]
  · rw [← elimAtRound_eq_roundElimFormula (Nat.one_le_iff_ne_zero.mpr hn)]
    exact allInKernel.hitBeforeAtProb_le_one _ _ (x, y, z) n

/-- For positive initial stacks `(x, y, z)`, `loseProb x y z` equals the infinite series
`∑' n : ℕ, roundElimFormula (n + 1) x y z`. -/
theorem loseProb_eq_tsum_roundElimFormula {x y z : ℝ} (hx : 0 < x) :
    loseProb x y z = ∑' n : ℕ, roundElimFormula (n + 1) x y z := by
  have hgen := allInKernel.hitBeforeGenFun_one_eq_hitBeforeProb measurableSet_player1ElimSet
    measurableSet_otherElimSet disjoint_elimSets (x, y, z)
  rw [loseProb, ← hgen, Kernel.hitBeforeGenFun_def]
  simp only [one_pow, mul_one]
  rw [(summable_hitBeforeAtProb_elim x y z).tsum_eq_zero_add,
    hitBeforeAtProb_zero_player1_of_pos hx, zero_add]
  refine tsum_congr fun n ↦ ?_
  exact elimAtRound_eq_roundElimFormula (Nat.succ_pos n) x y z

/-- The round-by-round elimination series `n ↦ roundElimFormula (n + 1) x y z` is summable. -/
theorem summable_roundElimFormula (x y z : ℝ) :
    Summable fun n : ℕ ↦ roundElimFormula (n + 1) x y z := by
  have hshift : Summable (fun n : ℕ ↦
      allInKernel.hitBeforeAtProb player1ElimSet otherElimSet (x, y, z) (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_hitBeforeAtProb_elim x y z)
  refine hshift.congr fun n ↦ ?_
  exact elimAtRound_eq_roundElimFormula (Nat.succ_pos n) x y z

/-- `loseProb x y z` lies in `[0, 1]`. -/
theorem loseProb_nonneg (x y z : ℝ) : 0 ≤ loseProb x y z :=
  allInKernel.hitBeforeProb_nonneg _ _ (x, y, z)

/-- `loseProb x y z` is at most `1`. -/
theorem loseProb_le_one (x y z : ℝ) : loseProb x y z ≤ 1 :=
  allInKernel.hitBeforeProb_le_one _ _ (x, y, z)

/-! ### 3. Symmetry, equal-stack base case, and positive scale invariance -/

/-- Symmetry in opponents' stacks: `roundElimFormula n x y z = roundElimFormula n x z y`. -/
theorem roundElimFormula_swap_snd_trd (n : ℕ) (x y z : ℝ) :
    roundElimFormula n x y z = roundElimFormula n x z y := by
  induction n generalizing x y z with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : 0 < x ∧ 0 < y ∧ 0 < z
      · have h' : 0 < x ∧ 0 < z ∧ 0 < y := ⟨h.1, h.2.2, h.2.1⟩
        simp only [roundElimFormula, h, and_self, ↓reduceIte]
        ring
      · have h' : ¬(0 < x ∧ 0 < z ∧ 0 < y) := fun ⟨hx, hz, hy⟩ ↦ h ⟨hx, hy, hz⟩
        rw [roundElimFormula_eq_zero_of_not_pos h, roundElimFormula_eq_zero_of_not_pos h']
    | succ m =>
      by_cases h : 0 < x ∧ 0 < y ∧ 0 < z
      · have h' : 0 < x ∧ 0 < z ∧ 0 < y := ⟨h.1, h.2.2, h.2.1⟩
        simp only [roundElimFormula, h, and_self, ↓reduceIte]
        rw [ih (2 * x) (y - x) z, ih (2 * x) y (z - x), ih (x - y) (2 * y) z,
          ih x (2 * y) (z - y), ih (x - z) y (2 * z), ih x (y - z) (2 * z)]
        ring
      · have h' : ¬(0 < x ∧ 0 < z ∧ 0 < y) := fun ⟨hx, hz, hy⟩ ↦ h ⟨hx, hy, hz⟩
        rw [roundElimFormula_eq_zero_of_not_pos h, roundElimFormula_eq_zero_of_not_pos h']

/-- Player 1's elimination probability is symmetric in players 2 and 3:
`f(x, y, z) = f(x, z, y)`. -/
theorem loseProb_swap_snd_trd {x y z : ℝ} (hx : 0 < x) :
    loseProb x y z = loseProb x z y := by
  rw [loseProb_eq_tsum_roundElimFormula hx, loseProb_eq_tsum_roundElimFormula hx]
  exact tsum_congr fun n ↦ roundElimFormula_swap_snd_trd (n + 1) x y z

/-- Equal initial stacks `(x, x, x)` (`x > 0`) terminate in round 1 with elimination probability
`1 / 3` for each player. -/
theorem loseProb_diag {x : ℝ} (hx : 0 < x) : loseProb x x x = 1 / 3 := by
  rw [loseProb, allInKernel.hitBeforeProb_eq_integral measurableSet_player1ElimSet
    measurableSet_otherElimSet (notMem_union_elimSets_iff.mpr ⟨hx, hx, hx⟩),
    integral_allInKernel
      (allInKernel.measurable_hitBeforeProb measurableSet_player1ElimSet
        measurableSet_otherElimSet)
      ⟨1, fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (allInKernel.hitBeforeProb_nonneg _ _ s)]
        exact allInKernel.hitBeforeProb_le_one _ _ s⟩ (x, x, x)]
  have h1 : step₁ (x, x, x) = (0, 2 * x, x) := by simp only [step₁, min_self]; ring_nf
  have h2 : step₂ (x, x, x) = (2 * x, 0, x) := by simp only [step₂, min_self]; ring_nf
  have h3 : step₃ (x, x, x) = (0, x, 2 * x) := by simp only [step₃, min_self]; ring_nf
  have h4 : step₄ (x, x, x) = (2 * x, x, 0) := by simp only [step₄, min_self]; ring_nf
  have h5 : step₅ (x, x, x) = (x, 0, 2 * x) := by simp only [step₅, min_self]; ring_nf
  have h6 : step₆ (x, x, x) = (x, 2 * x, 0) := by simp only [step₆, min_self]; ring_nf
  rw [h1, h2, h3, h4, h5, h6]
  have g1 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (0, 2 * x, x) = 1 :=
    allInKernel.hitBeforeProb_of_mem_left measurableSet_player1ElimSet measurableSet_otherElimSet
      ⟨le_rfl, by linarith, hx⟩ (fun hm ↦ hm.2 ⟨le_rfl, by linarith, hx⟩)
  have g2 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (2 * x, 0, x) = 0 :=
    allInKernel.hitBeforeProb_of_mem_right measurableSet_otherElimSet
      ⟨Or.inr (Or.inl le_rfl), fun hm ↦ by linarith [hm.1]⟩
  have g3 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (0, x, 2 * x) = 1 :=
    allInKernel.hitBeforeProb_of_mem_left measurableSet_player1ElimSet measurableSet_otherElimSet
      ⟨le_rfl, hx, by linarith⟩ (fun hm ↦ hm.2 ⟨le_rfl, hx, by linarith⟩)
  have g4 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (2 * x, x, 0) = 0 :=
    allInKernel.hitBeforeProb_of_mem_right measurableSet_otherElimSet
      ⟨Or.inr (Or.inr le_rfl), fun hm ↦ by linarith [hm.1]⟩
  have g5 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (x, 0, 2 * x) = 0 :=
    allInKernel.hitBeforeProb_of_mem_right measurableSet_otherElimSet
      ⟨Or.inr (Or.inl le_rfl), fun hm ↦ by linarith [hm.1]⟩
  have g6 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (x, 2 * x, 0) = 0 :=
    allInKernel.hitBeforeProb_of_mem_right measurableSet_otherElimSet
      ⟨Or.inr (Or.inr le_rfl), fun hm ↦ by linarith [hm.1]⟩
  rw [g1, g2, g3, g4, g5, g6]
  norm_num

/-- Positive scale invariance of `roundElimFormula`: for `k > 0`,
`h_n(kx, ky, kz) = h_n(x, y, z)`. -/
theorem roundElimFormula_smul {k : ℝ} (hk : 0 < k) (n : ℕ) (x y z : ℝ) :
    roundElimFormula n (k * x) (k * y) (k * z) = roundElimFormula n x y z := by
  induction n generalizing x y z with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      simp only [roundElimFormula]
      have hpos : (0 < k * x ∧ 0 < k * y ∧ 0 < k * z) ↔ (0 < x ∧ 0 < y ∧ 0 < z) := by
        simp only [mul_pos_iff_of_pos_left hk]
      have hxy : k * x ≤ k * y ↔ x ≤ y := mul_le_mul_iff_right₀ hk
      have hxz : k * x ≤ k * z ↔ x ≤ z := mul_le_mul_iff_right₀ hk
      simp only [hpos, hxy, hxz]
    | succ r =>
      have hpos : (0 < k * x ∧ 0 < k * y ∧ 0 < k * z) ↔ (0 < x ∧ 0 < y ∧ 0 < z) := by
        simp only [mul_pos_iff_of_pos_left hk]
      by_cases hp : 0 < x ∧ 0 < y ∧ 0 < z
      · have hp' : 0 < k * x ∧ 0 < k * y ∧ 0 < k * z := hpos.mpr hp
        simp only [roundElimFormula, hpos, hp]
        have e1 : 2 * (k * x) = k * (2 * x) := by ring
        have e2 : k * y - k * x = k * (y - x) := by ring
        have e3 : k * z - k * x = k * (z - x) := by ring
        have e4 : k * x - k * y = k * (x - y) := by ring
        have e5 : 2 * (k * y) = k * (2 * y) := by ring
        have e6 : k * z - k * y = k * (z - y) := by ring
        have e7 : k * x - k * z = k * (x - z) := by ring
        have e8 : 2 * (k * z) = k * (2 * z) := by ring
        have e9 : k * y - k * z = k * (y - z) := by ring
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9,
          ih (2 * x) (y - x) z, ih (2 * x) y (z - x), ih (x - y) (2 * y) z,
          ih x (2 * y) (z - y), ih (x - z) y (2 * z), ih x (y - z) (2 * z)]
      · have hp' : ¬(0 < k * x ∧ 0 < k * y ∧ 0 < k * z) := fun h ↦ hp (hpos.mp h)
        rw [roundElimFormula_eq_zero_of_not_pos hp', roundElimFormula_eq_zero_of_not_pos hp]

/-- Positive scale invariance of `loseProb`: for `k > 0` and `x > 0`,
`f(kx, ky, kz) = f(x, y, z)`. -/
theorem loseProb_smul {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    loseProb (k * x) (k * y) (k * z) = loseProb x y z := by
  rw [loseProb_eq_tsum_roundElimFormula (mul_pos hk hx), loseProb_eq_tsum_roundElimFormula hx]
  exact tsum_congr fun n ↦ roundElimFormula_smul hk (n + 1) x y z

/-! ### 4. Uniform upper bounds and finite-horizon truncation inequality -/

/-- When players 2 and 3 start with equal stacks `z > 0` and `x > 0`, player 1's elimination
probability satisfies `f(x, z, z) ≤ 2 / 3`. -/
theorem loseProb_eq_stacks_le_two_thirds {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    loseProb x z z ≤ 2 / 3 := by
  rw [loseProb, allInKernel.hitBeforeProb_eq_integral measurableSet_player1ElimSet
    measurableSet_otherElimSet (notMem_union_elimSets_iff.mpr ⟨hx, hz, hz⟩),
    integral_allInKernel
      (allInKernel.measurable_hitBeforeProb measurableSet_player1ElimSet
        measurableSet_otherElimSet)
      ⟨1, fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (allInKernel.hitBeforeProb_nonneg _ _ s)]
        exact allInKernel.hitBeforeProb_le_one _ _ s⟩ (x, z, z)]
  have h5 : step₅ (x, z, z) = (x, 0, 2 * z) := by simp only [step₅, min_self]; ring_nf
  have h6 : step₆ (x, z, z) = (x, 2 * z, 0) := by simp only [step₆, min_self]; ring_nf
  rw [h5, h6]
  have g5 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (x, 0, 2 * z) = 0 :=
    allInKernel.hitBeforeProb_of_mem_right measurableSet_otherElimSet
      ⟨Or.inr (Or.inl le_rfl), fun hm ↦ by linarith [hm.1]⟩
  have g6 : allInKernel.hitBeforeProb player1ElimSet otherElimSet (x, 2 * z, 0) = 0 :=
    allInKernel.hitBeforeProb_of_mem_right measurableSet_otherElimSet
      ⟨Or.inr (Or.inr le_rfl), fun hm ↦ by linarith [hm.1]⟩
  rw [g5, g6]
  have b1 := allInKernel.hitBeforeProb_le_one player1ElimSet otherElimSet (step₁ (x, z, z))
  have b2 := allInKernel.hitBeforeProb_le_one player1ElimSet otherElimSet (step₂ (x, z, z))
  have b3 := allInKernel.hitBeforeProb_le_one player1ElimSet otherElimSet (step₃ (x, z, z))
  have b4 := allInKernel.hitBeforeProb_le_one player1ElimSet otherElimSet (step₄ (x, z, z))
  linarith

private lemma otherElim_hitBeforeProb_ge_partial (N : ℕ) (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 / 5 - (1 / 6 : ℝ) ^ N / 5 ≤
      allInKernel.hitBeforeProb otherElimSet player1ElimSet (x, y, z) := by
  induction N generalizing x y z with
  | zero =>
    have h0 := allInKernel.hitBeforeProb_nonneg otherElimSet player1ElimSet (x, y, z)
    norm_num at h0 ⊢
    exact h0
  | succ k ih =>
    have hunion : otherElimSet ∪ player1ElimSet = player1ElimSet ∪ otherElimSet :=
      Set.union_comm _ _
    have hnotmem : (x, y, z) ∉ otherElimSet ∪ player1ElimSet := by
      rw [hunion]; exact notMem_union_elimSets_iff.mpr ⟨hx, hy, hz⟩
    rw [allInKernel.hitBeforeProb_eq_integral measurableSet_otherElimSet
      measurableSet_player1ElimSet hnotmem,
      integral_allInKernel
        (allInKernel.measurable_hitBeforeProb measurableSet_otherElimSet
          measurableSet_player1ElimSet)
        ⟨1, fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (allInKernel.hitBeforeProb_nonneg _ _ s)]
          exact allInKernel.hitBeforeProb_le_one _ _ s⟩ (x, y, z)]
    have hnonneg : ∀ s, 0 ≤ allInKernel.hitBeforeProb otherElimSet player1ElimSet s :=
      fun s ↦ allInKernel.hitBeforeProb_nonneg _ _ s
    have h56 : 1 + (1 / 5 - (1 / 6 : ℝ) ^ k / 5) ≤
        allInKernel.hitBeforeProb otherElimSet player1ElimSet (step₅ (x, y, z)) +
          allInKernel.hitBeforeProb otherElimSet player1ElimSet (step₆ (x, y, z)) := by
      rcases lt_trichotomy y z with hlt | rfl | hgt
      · have hs5 : step₅ (x, y, z) = (x, 0, z + y) := by simp [step₅, min_eq_left hlt.le]
        have hs6 : step₆ (x, y, z) = (x, 2 * y, z - y) := by
          simp only [step₆, min_eq_left hlt.le]; ring_nf
        have hm5 : (x, 0, z + y) ∈ otherElimSet :=
          ⟨Or.inr (Or.inl le_rfl), fun hm ↦ by linarith [hm.1]⟩
        rw [hs5, hs6, allInKernel.hitBeforeProb_of_mem_left measurableSet_otherElimSet
          measurableSet_player1ElimSet hm5 (fun hm ↦ by linarith [hm.1])]
        linarith [ih x (2 * y) (z - y) hx (by linarith) (by linarith)]
      · have hs5 : step₅ (x, y, y) = (x, 0, 2 * y) := by simp only [step₅, min_self]; ring_nf
        have hs6 : step₆ (x, y, y) = (x, 2 * y, 0) := by simp only [step₆, min_self]; ring_nf
        have hm5 : (x, 0, 2 * y) ∈ otherElimSet :=
          ⟨Or.inr (Or.inl le_rfl), fun hm ↦ by linarith [hm.1]⟩
        have hm6 : (x, 2 * y, 0) ∈ otherElimSet :=
          ⟨Or.inr (Or.inr le_rfl), fun hm ↦ by linarith [hm.1]⟩
        rw [hs5, hs6,
          allInKernel.hitBeforeProb_of_mem_left measurableSet_otherElimSet
            measurableSet_player1ElimSet hm5 (fun hm ↦ by linarith [hm.1]),
          allInKernel.hitBeforeProb_of_mem_left measurableSet_otherElimSet
            measurableSet_player1ElimSet hm6 (fun hm ↦ by linarith [hm.1])]
        have hkpos : 0 ≤ (1 / 6 : ℝ) ^ k := by positivity
        linarith
      · have hs5 : step₅ (x, y, z) = (x, y - z, 2 * z) := by
          simp only [step₅, min_eq_right hgt.le]; ring_nf
        have hs6 : step₆ (x, y, z) = (x, y + z, 0) := by simp [step₆, min_eq_right hgt.le]
        have hm6 : (x, y + z, 0) ∈ otherElimSet :=
          ⟨Or.inr (Or.inr le_rfl), fun hm ↦ by linarith [hm.1]⟩
        rw [hs5, hs6, allInKernel.hitBeforeProb_of_mem_left measurableSet_otherElimSet
          measurableSet_player1ElimSet hm6 (fun hm ↦ by linarith [hm.1])]
        linarith [ih x (y - z) (2 * z) hx (by linarith) (by linarith)]
    have b1 := hnonneg (step₁ (x, y, z))
    have b2 := hnonneg (step₂ (x, y, z))
    have b3 := hnonneg (step₃ (x, y, z))
    have b4 := hnonneg (step₄ (x, y, z))
    rw [pow_succ']
    linarith

/-- For any positive initial stacks `x, y, z > 0`, the probability that player 1 is NOT
eliminated first satisfies `1 - f(x, y, z) ≥ 1 / 5` (`\eqref{lem:frac15}`). -/
theorem one_sub_loseProb_ge_one_fifth {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 / 5 ≤ 1 - loseProb x y z := by
  have hlim : Tendsto (fun N : ℕ ↦ 1 / 5 - (1 / 6 : ℝ) ^ N / 5) atTop (nhds (1 / 5)) := by
    have hpow : Tendsto (fun N : ℕ ↦ (1 / 6 : ℝ) ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub (hpow.div_const 5)
  have hother : 1 / 5 ≤ allInKernel.hitBeforeProb otherElimSet player1ElimSet (x, y, z) :=
    le_of_tendsto' hlim fun N ↦ otherElim_hitBeforeProb_ge_partial N x y z hx hy hz
  have hsum := allInKernel.hitBeforeProb_add_symm measurableSet_player1ElimSet
    measurableSet_otherElimSet disjoint_elimSets (x, y, z)
  have hprob_le : (markovChainLaw (Measure.dirac (x, y, z)) allInKernel).real
      {ω | hittingAfter (fun k ω ↦ ω k) (player1ElimSet ∪ otherElimSet) 0 ω ≠ ⊤} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [loseProb]
  linarith

/-- For any positive initial stacks `x, y, z > 0`, `f(x, y, z) ≤ 4 / 5`
(Section 2 unlabelled lemma). -/
theorem loseProb_le_four_fifths {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    loseProb x y z ≤ 4 / 5 := by
  linarith [one_sub_loseProb_ge_one_fifth hx hy hz]

private lemma tsum_roundElimFormula_tail_le (n : ℕ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∑' k : ℕ, roundElimFormula (n + k + 1) x y z ≤ (1 / 2 : ℝ) ^ n * (4 / 5) := by
  induction n generalizing x y z with
  | zero =>
    simp only [zero_add, pow_zero, one_mul]
    rw [← loseProb_eq_tsum_roundElimFormula hx]
    exact loseProb_le_four_fifths hx hy hz
  | succ m ih =>
    have hs : ∀ a b c : ℝ, Summable fun k : ℕ ↦ roundElimFormula (m + k + 1) a b c := by
      intro a b c
      refine ((summable_nat_add_iff m).mpr (summable_roundElimFormula a b c)).congr fun k ↦ ?_
      congr 1; omega
    have hstep : (fun k : ℕ ↦ roundElimFormula (m + 1 + k + 1) x y z) =
        fun k : ℕ ↦ (1 / 6 : ℝ) *
          (roundElimFormula (m + k + 1) (2 * x) (y - x) z +
           roundElimFormula (m + k + 1) (2 * x) y (z - x) +
           roundElimFormula (m + k + 1) (x - y) (2 * y) z +
           roundElimFormula (m + k + 1) x (2 * y) (z - y) +
           roundElimFormula (m + k + 1) (x - z) y (2 * z) +
           roundElimFormula (m + k + 1) x (y - z) (2 * z)) := by
      ext k
      have hid : m + 1 + k + 1 = (m + k) + 2 := by omega
      rw [hid, roundElimFormula]
      simp only [hx, hy, hz, and_self, ↓reduceIte]
    rw [hstep, tsum_mul_left]
    have h12 := (hs (2 * x) (y - x) z).add (hs (2 * x) y (z - x))
    have h123 := h12.add (hs (x - y) (2 * y) z)
    have h1234 := h123.add (hs x (2 * y) (z - y))
    have h12345 := h1234.add (hs (x - z) y (2 * z))
    rw [h12345.tsum_add (hs x (y - z) (2 * z)),
      h1234.tsum_add (hs (x - z) y (2 * z)),
      h123.tsum_add (hs x (2 * y) (z - y)),
      h12.tsum_add (hs (x - y) (2 * y) z),
      (hs (2 * x) (y - x) z).tsum_add (hs (2 * x) y (z - x))]
    have hpair_bound : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
        (∑' k : ℕ, roundElimFormula (m + k + 1) (2 * a) (b - a) c) +
          (∑' k : ℕ, roundElimFormula (m + k + 1) (a - b) (2 * b) c) ≤
        (1 / 2 : ℝ) ^ m * (4 / 5) := by
      intro a b c ha hb hc
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hz2 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (a - b) (2 * b) c) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨h, _⟩; linarith)
        rw [hz2, tsum_zero, add_zero]
        exact ih (by linarith) (by linarith) hc
      · have hz1 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (2 * a) (a - a) c) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, h, _⟩; linarith)
        have hz2 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (a - a) (2 * a) c) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨h, _⟩; linarith)
        rw [hz1, hz2, tsum_zero, add_zero]
        positivity
      · have hz1 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (2 * a) (b - a) c) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, h, _⟩; linarith)
        rw [hz1, tsum_zero, zero_add]
        exact ih (by linarith) (by linarith) hc
    have hpair_xz :
        (∑' k : ℕ, roundElimFormula (m + k + 1) (2 * x) y (z - x)) +
          (∑' k : ℕ, roundElimFormula (m + k + 1) (x - z) y (2 * z)) ≤
        (1 / 2 : ℝ) ^ m * (4 / 5) := by
      rcases lt_trichotomy x z with hlt | rfl | hgt
      · have hz2 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (x - z) y (2 * z)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨h, _⟩; linarith)
        rw [hz2, tsum_zero, add_zero]
        exact ih (by linarith) hy (by linarith)
      · have hz1 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (2 * x) y (x - x)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, _, h⟩; linarith)
        have hz2 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (x - x) y (2 * x)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨h, _⟩; linarith)
        rw [hz1, hz2, tsum_zero, add_zero]
        positivity
      · have hz1 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) (2 * x) y (z - x)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, _, h⟩; linarith)
        rw [hz1, tsum_zero, zero_add]
        exact ih (by linarith) hy (by linarith)
    have hpair_yz :
        (∑' k : ℕ, roundElimFormula (m + k + 1) x (2 * y) (z - y)) +
          (∑' k : ℕ, roundElimFormula (m + k + 1) x (y - z) (2 * z)) ≤
        (1 / 2 : ℝ) ^ m * (4 / 5) := by
      rcases lt_trichotomy y z with hlt | rfl | hgt
      · have hz2 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) x (y - z) (2 * z)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, h, _⟩; linarith)
        rw [hz2, tsum_zero, add_zero]
        exact ih hx (by linarith) (by linarith)
      · have hz1 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) x (2 * y) (y - y)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, _, h⟩; linarith)
        have hz2 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) x (y - y) (2 * y)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, h, _⟩; linarith)
        rw [hz1, hz2, tsum_zero, add_zero]
        positivity
      · have hz1 : (fun k : ℕ ↦ roundElimFormula (m + k + 1) x (2 * y) (z - y)) = fun _ ↦ 0 :=
          funext fun k ↦ roundElimFormula_eq_zero_of_not_pos (by rintro ⟨_, _, h⟩; linarith)
        rw [hz1, tsum_zero, zero_add]
        exact ih hx (by linarith) (by linarith)
    have bxy := hpair_bound hx hy hz
    rw [pow_succ']
    linarith

/-- Finite-horizon truncation lower bound: for any positive initial stacks
`(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` and any horizon `n : ℕ`,
`f(x₁, y₁, z₁) - f(x₂, y₂, z₂) ≥ ∑_{j=1}^n (h_j(x₁, y₁, z₁) - h_j(x₂, y₂, z₂)) - (1/2)^n (4/5)`. -/
theorem loseProb_sub_loseProb_ge {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hz₁ : 0 < z₁)
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hz₂ : 0 < z₂) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      (roundElimFormula (j + 1) x₁ y₁ z₁ - roundElimFormula (j + 1) x₂ y₂ z₂)) -
      (1 / 2 : ℝ) ^ n * (4 / 5) ≤
    loseProb x₁ y₁ z₁ - loseProb x₂ y₂ z₂ := by
  have hs1 := summable_roundElimFormula x₁ y₁ z₁
  have hs2 := summable_roundElimFormula x₂ y₂ z₂
  have hsplit1 : loseProb x₁ y₁ z₁ =
      (∑ j ∈ Finset.range n, roundElimFormula (j + 1) x₁ y₁ z₁) +
        (∑' k : ℕ, roundElimFormula (n + k + 1) x₁ y₁ z₁) := by
    rw [loseProb_eq_tsum_roundElimFormula hx₁, ← hs1.sum_add_tsum_nat_add n]
    congr 1
    exact tsum_congr fun k ↦ by ring_nf
  have hsplit2 : loseProb x₂ y₂ z₂ =
      (∑ j ∈ Finset.range n, roundElimFormula (j + 1) x₂ y₂ z₂) +
        (∑' k : ℕ, roundElimFormula (n + k + 1) x₂ y₂ z₂) := by
    rw [loseProb_eq_tsum_roundElimFormula hx₂, ← hs2.sum_add_tsum_nat_add n]
    congr 1
    exact tsum_congr fun k ↦ by ring_nf
  have htail1 : 0 ≤ ∑' k : ℕ, roundElimFormula (n + k + 1) x₁ y₁ z₁ :=
    tsum_nonneg fun k ↦ roundElimFormula_nonneg (n + k + 1) x₁ y₁ z₁
  have htail2 := tsum_roundElimFormula_tail_le n hx₂ hy₂ hz₂
  have hnonneg₁ : 0 ≤ loseProb x₁ y₁ z₁ := by
    have := loseProb_le_four_fifths hx₁ hy₁ hz₁
    exact loseProb_nonneg x₁ y₁ z₁
  rw [hsplit1, hsplit2, Finset.sum_sub_distrib]
  linarith [hnonneg₁]

/-! ### 5. Explicit two-round expansions on `0 < x < y < z` (Appendix A) -/

/-- Explicit expansion of `h₂(x, y, z)` on the strict-order cone `0 < x < y < z`. -/
theorem roundElimFormula_two_of_lt {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    roundElimFormula 2 x y z =
      (1 / 36 : ℝ) *
        ((if x ≤ 2 * y then 1 else 0) +
         (if x ≤ z - y then 1 else 0) +
         (if 2 * x ≤ y - x then 1 else 0) +
         (if 2 * x ≤ z then 1 else 0) +
         (if 2 * x ≤ y then 1 else 0) +
         (if 2 * x ≤ z - x then 1 else 0)) := by
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have h2x : 0 < 2 * x := by linarith
  have hyx : 0 < y - x := by linarith
  have hzx : 0 < z - x := by linarith
  have h2y : 0 < 2 * y := by linarith
  have hzy : 0 < z - y := by linarith
  have hn1 : ¬(0 < x - y) := by linarith
  have hn2 : ¬(0 < x - z) := by linarith
  have hn3 : ¬(0 < y - z) := by linarith
  simp only [roundElimFormula, hx, hy, hz, h2x, hyx, hzx, h2y, hzy, hn1, hn2, hn3,
    false_and, and_false, and_self, ↓reduceIte]
  ring

/-- Explicit expansion of `h₂(y, x, z)` on the strict-order cone `0 < x < y < z`. -/
theorem roundElimFormula_two_swap_of_lt {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    roundElimFormula 2 y x z =
      (1 / 36 : ℝ) *
        ((if 2 * y ≤ x then 1 else 0) +
         (if 2 * y ≤ z - y then 1 else 0) +
         (if y - x ≤ 2 * x then 1 else 0) +
         (if y - x ≤ z then 1 else 0) +
         (if y ≤ 2 * x then 1 else 0) +
         (if y ≤ z - x then 1 else 0)) := by
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have h2x : 0 < 2 * x := by linarith
  have hyx : 0 < y - x := by linarith
  have hzx : 0 < z - x := by linarith
  have h2y : 0 < 2 * y := by linarith
  have hzy : 0 < z - y := by linarith
  have hn1 : ¬(0 < x - y) := by linarith
  have hn2 : ¬(0 < y - z) := by linarith
  have hn3 : ¬(0 < x - z) := by linarith
  simp only [roundElimFormula, hx, hy, hz, h2x, hyx, hzx, h2y, hzy, hn1, hn2, hn3,
    false_and, and_false, and_self, ↓reduceIte]
  ring

end Papers.arxiv_2410_15329

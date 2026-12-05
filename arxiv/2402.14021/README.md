# Betting on What Is Neither Verifiable Nor Falsifiable (`arXiv:2402.14021`)

Lean 4 formalization of *Betting on what is neither verifiable nor falsifiable* by Abhimanyu Pallavi Sudhir and Long Tran-Thanh (`arXiv:2402.14021v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

Every sound definition and result of Sections 1–3 (Theorem 1.1, Lemma 1.2, Lemma 3.1, Theorem 3.2, Lemma 3.3, and the `Δ₀ ∪ Σ₁` / `Δ₀ ∪ Π₁` scope of Theorem 3.4 and Corollary 3.5) is formalized and proved in full. The unrestricted claims of Theorem 3.4 (`thm:main`) and Corollary 3.5 (`cor:main`) are refuted under all standing market hypotheses by public compiling disproofs (`Papers.arxiv_2402_14021.refute_learning_constructive_truth` and `Papers.arxiv_2402_14021.refute_learning_constructive_falsehood`); see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Betting on what is neither verifiable nor falsifiable*
- **Author(s)**: Abhimanyu Pallavi Sudhir, Long Tran-Thanh
- **Copyright**: Copyright © 2024 Abhimanyu Pallavi Sudhir, Long Tran-Thanh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14021 (`arXiv:2402.14021v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two unrestricted headline claims in Section 3 are false under all standing hypotheses of Definition 2.2 (`def:vfmarket`) and are refuted by public `0`-`sorry` theorems under standard Lean axioms (paired with the standing-hypothesis joint non-vacuity witness `Papers.arxiv_2402_14021.vfMarket_nonvacuity`):

- **Theorem 3.4 (`thm:main`, `main.tex:582`, `arXiv:2402.14021v1`) — Learning constructive truth**: Refuted by `Papers.arxiv_2402_14021.refute_learning_constructive_truth`. For every atomic environment `env`, `counterexampleMarket env` is a valid `VFMarket env` on which the constructively true `Π₁` sentence `forallTop` (`∀ x, ⊤`) satisfies `M.eqPrice t forallTop ≤ 3 / 4` at every round `t` (`counterexampleMarket_eqPrice_forallTop_le`), hence `M.longRunPrice forallTop ≤ 3 / 4` and `M.longRunPrice forallTop ≠ 1`. The positive scope of Theorem 3.4 is proved for all `Δ₀` and `Σ₁` sentences (`Papers.arxiv_2402_14021.VFMarket.learning_constructive_truth_delta0`, `Papers.arxiv_2402_14021.VFMarket.learning_constructive_truth_sigma1`).
- **Corollary 3.5 (`cor:main`, `main.tex:590`, `arXiv:2402.14021v1`) — Learning constructive falsehood**: Refuted by `Papers.arxiv_2402_14021.refute_learning_constructive_falsehood`. In the same market `counterexampleMarket env`, the constructively false `Σ₁` sentence `existsBot` (`∃ x, ⊥`) satisfies `1 / 4 ≤ M.longRunPrice existsBot` and `M.longRunPrice existsBot ≠ 0`. The positive scope of Corollary 3.5 is proved for all `Δ₀` and `Π₁` sentences (`Papers.arxiv_2402_14021.VFMarket.learning_constructive_falsehood_delta0`, `Papers.arxiv_2402_14021.VFMarket.learning_constructive_falsehood_pi1`).

Downstream results not formalized (depend on refuted Theorem 3.4 / Corollary 3.5): None (Theorem 3.4 and Corollary 3.5 are the final mathematical claims of Section 3).

## Formalization Notes

1. **Passive-stalling obstruction in unrestricted Theorem 3.4 (`thm:main`, `main.tex:582`) and Corollary 3.5 (`cor:main`, `main.tex:590`, `arXiv:2402.14021v1`)**:
   In the Verification–Falsification game (Definition 2.1, `def:vfgame`), Verifier moves on `Σ` sentences while Falsifier moves on `Π` sentences. In Definition 2.2 (`def:vfmarket`), agents are permitted to pass (`none`, written `0̄` in the paper); this pass option is essential for Lemma 3.3 (`lem:correspondence`, `main.tex:565`) and is explicitly invoked in the proof of Theorem 3.2 (`thm:convergence`, `main.tex:555`, *"a trivial player (doesn't play at all; returns `0̄` each time)"*). On a `Π₁` tautology `∀ x, ⊤` (`forallTop`), a holder of `∀ x, ⊤` can only advance the game when its matched opponent holding `∃ x, ⊥` (`existsBot`) chooses to play a move. A solvent passive buyer (`passiveBuyer existsBot 10`) that bids on `∃ x, ⊥` below price `1/2`, never sells, and always outputs `none` as its player preserves weighted wealth `≥ 100` unconditionally (`VFMarket.passiveBuyer_zero_trajectory`), keeps cash `≥ 99`, and outbids all remaining agents combined whenever `ϖ*(t, ∀ x, ⊤) > 3/4`, forcing `ϖ*(t, ∀ x, ⊤) ≤ 3/4` for all `t` (`counterexampleMarket_eqPrice_forallTop_le`). This yields public compiling disproofs under all standing hypotheses (`Papers.arxiv_2402_14021.refute_learning_constructive_truth` for Theorem 3.4 and `Papers.arxiv_2402_14021.refute_learning_constructive_falsehood` for Corollary 3.5, paired with the joint non-vacuity witness `Papers.arxiv_2402_14021.vfMarket_nonvacuity`). Locally, `passive_half_price_setter_wealth_invariant` shows that fixing prices at `1/2` with a passive opponent leaves weighted wealth strictly invariant under arbitrary trades on `{∀ x, ⊤, ∃ x, ⊥}`. By contrast, on `Δ₀` and `Σ₁` sentences (and dually `Δ₀` and `Π₁` for falsehood), the Verifier moves first without waiting for an opponent, and we prove full convergence to `1` (resp. `0`).

2. **Market-clearing zero existence for piecewise-constant demand schedules (Definition 2.2, `def:vfmarket`, `main.tex:448, 476, 490`, `arXiv:2402.14021v1`)**:
   The source text writes demand schedules as non-increasing piecewise-constant functions `q : [0, 1] → ℝ` (`main.tex:448, 490`) and defines the equilibrium price `ϖ*(t, P)` as a solution `p` to `μ̂(t, P, p) - μ̂(t, ¬P, 1 - p) = 0` (`main.tex:476`). Literally piecewise-constant step functions can jump across `0` without attaining it, so the zero set can be empty; `Papers.arxiv_2402_14021.piecewiseConstant_no_zero_example` witnesses a non-increasing piecewise-constant function on `[0, 1]` with `f(0) = 1 > 0 > -1 = f(1)` and `∀ p, f(p) ≠ 0`. Formalizing demand schedules as continuous piecewise-linear antitone rational functions (`DemandSchedule`) preserves all ramp-trader constructions (`buyRamp`, `buySellRamp`), admits polynomial-time bit-word encoding (`encDemandSchedule`), and guarantees an exact rational market-clearing equilibrium price satisfying `μ̂(t, P)(p*) = μ̂(t, ¬P)(1 - p*)` (`DemandSchedule.eqPrice_spec`, `VFMarket.eqPrice_clears`).

## Modeling Details

- **Sequential four-phase round structure and inventory visibility (Definition 2.2, `def:vfmarket`, `main.tex:451–479`, Figure 3 / `fig:matchup`)**:
  To maintain nonnegativity (`VFMarket.state_nonneg`), exact aggregate `P`/`¬P` share symmetry (`VFMarket.state_pair_symm`), and exact global wealth conservation (`VFMarket.totalWealth_state`) simultaneously at every round, each round `VFMarket.step` executes four sequential phases: Phase 0 (birth endowment `b_t` to agent `t`), Phase 1 (budget-checked equilibrium trading), Phase 2 (VF-game moves on `Σ` sentences and Figure 3 opponent-sliced moves on `Π` sentences via `LabeledPartition.slice`), and Phase 3 (`ξ`-resolution payouts on tradable `Δ₀` sentences). Agent traders and labelers receive the agent's current inventory `inv` in addition to unary time `t` so polynomial-time budget-valid traders (`buyOnlyAgent`, `buySellAgent`, `buyPlayAgent`) can size bids within their cash and share holdings without triggering insolvency.
- **Single-step firing condition in the proof of Lemma 3.3 (`lem:correspondence`, `main.tex:570–579`)**:
  The displayed piecewise formula at `main.tex:572–578` outputs `α(P)` whenever `P ∈ {ζ(0), …, ζ(t)}` and `halts(α, P, t)` and `l = "foo"`, which repeats `α(P)` across consecutive rounds after halting rather than ensuring disjoint supports across distinct rounds (condition (1)). In `correspPlayerTM`, the machine fires at the unique round `t = max (encodeSentence P) h₀` (where `h₀` is the first halting step on `P`), satisfying finite support (`correspPlayerTM_finite_support`), pairwise disjoint supports across distinct rounds (`correspPlayerTM_disjoint_support`), exact halting/non-halting execution (`correspPlayerTM_executes`, `correspPlayerTM_nonhalting`), and genuine multi-tape TM polynomial-time computability (`correspPlayerTM_polyTime`).
- **Scoring-rule domain typing in Lemma 1.2 (`lem:nogo`, `main.tex:407`)**:
  Line 407 writes `$s : \mathbb{N} \times \text{Prop}$` (omitting the probability argument and real codomain) while immediately evaluating `$\lim_{t\to\infty} s(t, P, p) = \log(p)$` and `$\log(1 - p)$`. We formalize scoring rules faithfully with type `s : ℕ × P → ℚ → ℝ` for rational probabilities `p ∈ (0, 1)` (`IsScoringRuleMechanism`, `no_scoringRuleMechanism`).

## Formalized Results & Module Map

All declarations live inside `namespace Papers.arxiv_2402_14021` and are re-exported by `Papers/arxiv_2402_14021.lean`.

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Def. 1.3 `def:garrabrant` (L299–329) | `Garrabrant.lean` | `GarrabrantSystem`, `IsBudgetValid`, `plausibleValuations` | Formalized |
| Thm. 1.1 `thm:garrabrant` (L333–336) | `Garrabrant.lean` | `garrabrant_inexploitability`, `garrabrantSystemWitness` | Proved |
| Fig. 2 checkerboard (L359–404) | `NoGo.lean` | `checkerboard_false_globally`, `checkerboard_true_bounded` | Proved |
| Lemma 1.2 `lem:nogo` (L406–412) | `NoGo.lean`, `Sentences.lean` | `no_assetMechanism`, `no_scoringRuleMechanism`, `no_assetMechanism_sentence`, `no_scoringRuleMechanism_sentence` | Proved |
| Notation & Def. 2.1 `def:vfgame` (L416–428) | `Sentences.lean` | `Sentence`, `Sentence.play`, `vfGameOutcome` | Formalized |
| Def. 2.2 `def:vfmarket` (L436–482) | `Demand.lean`, `Agents.lean`, `Market.lean` | `DemandSchedule`, `LabeledPartition`, `EmpiricalReality`, `PolyTimeAgentCore`, `FatherOfAgents`, `VFMarket` | Formalized |
| Def. 3.1 `def:exploit` (L537–540) | `Results.lean` | `VFMarket.Exploits` | Formalized |
| Lemma 3.1 `lem:inexploit` (L542–548) | `Results.lean` | `VFMarket.inexploitability`, `VFMarket.cash_le_tsum_endowment` | Proved |
| Thm. 3.2 `thm:convergence` (L550–556) | `Results.lean` | `VFMarket.price_convergence`, `VFMarket.longRunPrice` | Proved |
| Def. 3.2 `def:constructive` (L560–563) | `Sentences.lean` | `IsConstructivelyTrue`, `IsConstructivelyFalse` | Formalized |
| Lemma 3.3 `lem:correspondence` (L565–580) | `Correspondence.lean` | `correspondence_polyTime`, `correspondence_partrec` | Proved |
| Thm. 3.4 `thm:main` (L582–588) | `Results.lean` | `refute_learning_constructive_truth` (refutation); `VFMarket.learning_constructive_truth_delta0`, `VFMarket.learning_constructive_truth_sigma1` (positive `Δ₀ ∪ Σ₁` scope) | Refuted (general) / Proved (`Δ₀ ∪ Σ₁`) |
| Cor. 3.5 `cor:main` (L590–596) | `Results.lean` | `refute_learning_constructive_falsehood` (refutation); `VFMarket.learning_constructive_falsehood_delta0`, `VFMarket.learning_constructive_falsehood_pi1` (positive `Δ₀ ∪ Π₁` scope) | Refuted (general) / Proved (`Δ₀ ∪ Π₁`) |

## Upstream Libraries Reused

- **`Mathlib`**: `Partrec` / `Computable` / `Primrec` / `Nat.Partrec.Code`, `Finsupp`, `Rat` / `Real` analysis (`CauchySeq`, `Filter.Tendsto`, `Summable`, `tsum`), `Denumerable` / `Encodable`, `Equiv.swap`.
- **`TauCeti`**: `TauCeti.ArithmeticalHierarchy` (`IsSigma`, `IsPi`, closure lemmas, strict hierarchy), `TauCeti.Data.Nat.BitIndices` (`Finset.equivBitIndices`).
- **`Cslib` & `CslibFrontier`**: `Turing.MultiTapeTM` genuine polynomial-time computability (`ComputableInPolyTime`, `encUnary`, `encNat`, `encIntBin`, `encRat`, `encList`, `encOption`, `encPair`, `Universal.Clocked.runWord`, `countable_setOf_isComputable`).

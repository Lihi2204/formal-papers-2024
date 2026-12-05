# Time-Bounded Resilience (`arXiv:2401.05585`)

Lean 4 formalization of *Technical Report: Time-Bounded Resilience* by Tajana Ban Kirigin, Jesse Comer, Max Kanovich, Andre Scedrov, and Carolyn Talcott (`arXiv:2401.05585`).

All mathematical definitions, propositions, remarks, worked examples, theorems, and corollaries from Sections 2–4 of `main.tex` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Section 5 (`sec:implementation`) reports empirical Maude rewriting-logic experiments (`Figure \ref{fig:exp-results-nab}`) containing no mathematical theorems and is outside the scope of formal proof.

## Source & Attribution

- **Title**: *Technical Report: Time-Bounded Resilience*
- **Author(s)**: Tajana Ban Kirigin, Jesse Comer, Max Kanovich, Andre Scedrov, Carolyn Talcott
- **Copyright**: Copyright © 2024 Tajana Ban Kirigin, Jesse Comer, Max Kanovich, Andre Scedrov, Carolyn Talcott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05585 (`arXiv:2401.05585`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on `Mathlib` and the complexity-theory and propositional-logic libraries of `Cslib` / `CslibFrontier`:

- Complexity classes and reductions: `Cslib.Complexity.P`, `Cslib.Complexity.SigmaP`, `Cslib.Complexity.SigmaPHard`, `Cslib.Complexity.SigmaPComplete`, `Cslib.Complexity.PolyTimeReducible` (`CslibFrontier.Computability.Complexity.Classes.{P, PH}`, `PH.{Closure, Collapse, Reduction}`).
- Multi-tape Turing machine polynomial-time combinators and encodings: `Turing.MultiTapeTM.ComputableInPolyTime`, `enc_structure`, `List.listsUpTo` (`CslibFrontier.Computability.Machines.Turing.MultiTape.{Encodings, Complexity.PolyTime.*}`).
- Quantified Boolean formulas and $\Sigma_k$-SAT completeness: `Cslib.Logic.PL.{CNF, Clause, QBF}`, `QBF.blocks`, `Cslib.Complexity.sigmaQBF_sigmaPComplete` (`CslibFrontier.Logics.Propositional.{CNF, QBF.Blocks}`, `CslibFrontier.Computability.Complexity.Problems.QBF`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2401_05585` | Public re-export of all 16 submodules. |
| `Papers.arxiv_2401_05585.Terms` | Sorted planning alphabets (`PlanningAlphabet`), FO terms/ground terms (`Term`, `GroundTerm`), Polish token streams, subterms, ground-constant renamings, type inference. |
| `Papers.arxiv_2401_05585.Syntax` | Atomic/timestamped formulas & facts, time constraints (`TimeConstraint`), `InstantaneousRule`, `Rule`, balanced/progressing/system/update (`SUR`/`GUR`) rules, `ConfigSpec`, `PlanningScenario`, `IsPPS`, `IsEtaSimple`, `IsInitBounded`. |
| `Papers.arxiv_2401_05585.Semantics` | Multiset configurations (`Config`), `StepTick`, `StepInst`, `Step`, `Trace`, Propositions `prop:balanced-config`, `prop:bounded-length`, `prop:small-traces`, Definition `d-trace-ab-recursive`, Remark `remark:parameter-observations`. |
| `Papers.arxiv_2401_05585.Equivariance` | $\mathcal{G}$-equivariance of transitions, goal/critical matching, and canonical fresh-constant allocation (`nextFreshIdx`) ensuring polynomial bit-length witnesses. |
| `Papers.arxiv_2401_05585.Encoding` | Binary encodings (`encPlanningAlphabet`, `encPlanningScenario`, etc.) via `enc_structure` and polynomial-time accessor combinators. |
| `Papers.arxiv_2401_05585.PolyTimeOps` | Polynomial-time certificates for type-checking, well-formedness, `isPPSBool`, `isEtaSimpleBool`, `isInitBoundedBool`, and `nextFreshIdx`. |
| `Papers.arxiv_2401_05585.Criticality` | Bounded-variable criticality checker and Proposition `prop:BPTS-poly` (`isCritical_mem_P_of_etaSimple`). |
| `Papers.arxiv_2401_05585.StepVerifier` | Witness types, framed binary decoders, canonical step executors (`execTickList`, `execInstCanon`, `execStepCanon`), and polynomial-time soundness/completeness. |
| `Papers.arxiv_2401_05585.ConfigBounds` | `ConfigBitBound` invariant bounding fact sizes, timestamps, and fresh-constant indices along bounded traces. |
| `Papers.arxiv_2401_05585.TraceReplay` | Type preservation along steps and polynomial-time trace prefix replay (`runTracePrefix`) with soundness and completeness. |
| `Papers.arxiv_2401_05585.UpperBound` | Quantifier-alternation verification procedures proving Theorem `thm:upper-bound` (`resilienceProblem_mem_SigmaP`) and Remark `main.tex:595-597` (`unboundedSimpleResilienceProblem_mem_SigmaP`). |
| `Papers.arxiv_2401_05585.Sigma3SAT` | `Prenex3CNF`, `SigmaThreeSAT n`, Tseitin reduction from `SigmaQBF (2 * n + 1)`, and `sigmaThreeSAT_sigmaPComplete`. |
| `Papers.arxiv_2401_05585.LowerBoundConstr` | Polynomial-time QBF-to-PPS reduction `qbfToScenario`, plus `computableInPolyTime_qbfToScenario`, `qbfToScenario_isPPS`, `qbfToScenario_isEtaSimple`, `qbfToScenario_isInitBounded`. |
| `Papers.arxiv_2401_05585.LowerBoundSteps` | Canonical configuration invariant `qbfConfigList` and exact one-step characterizations of every gadget rule. |
| `Papers.arxiv_2401_05585.LowerBound` | QBF game induction (`mem_sigmaThreeSAT_iff_isResilientOpt`), Theorem `thm:lower-bound`, and Corollary `thm:sigma2n+1-complete`. |
| `Papers.arxiv_2401_05585.Examples` | Worked conference-travel example (Sections 2.1 & 2.3), exact simplicity sharpness for Remark `remark: example-pts`, and non-degenerate complexity witnesses. |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2401_05585` | Notes |
| :--- | :--- | :--- |
| Section 2.1, Terms, Formulas, Rules (`eq:tick`, `eq:instantaneous`, `main.tex:297-334`) | `PlanningAlphabet`, `Term`, `GroundTerm`, `AtomicFormula`, `AtomicFact`, `TimestampedFormula`, `TimestampedFact`, `TimeConstraint`, `InstantaneousRule`, `Rule`, `Config`, `StepTick`, `StepInst`, `Step`, `Trace` | Sorted FO terms, discrete timestamps, linear time constraints in exact integer semantics, fresh ground-constant injection. |
| Worked travel example (`eq:ex-config1`, `eq:ex-rule`, `eq:ex-config2`, `main.tex:340-389, 469-505`) | `travelAlphabet`, `travelConfig1`, `travelConfig1After43Ticks`, `travelConfig2`, `travelBoardRule`, `travelBoardRule_not_applicable_config1`, `travelConfig1_43_ticks`, `travelBoardRule_step_config2`, `travelShuttleRule_valid`, `travelEventUpdateRule_valid`, `travelFlightDelayRule_valid` | Verifies inapplicability at `3d 14:42`, 43 `Tick` steps to `3d 15:25`, and exact substitution producing `eq:ex-config2`. |
| Definition `def:balanced` (`main.tex:408-411`) | `InstantaneousRule.IsBalanced`, `Rule.IsBalanced` | Equal counts of consumed and created facts (`tick` balanced). |
| Proposition `prop:balanced-config` (`main.tex:414-417`) | `trace_card_eq_of_balanced` | Faithful: all configurations along a trace of balanced rules have cardinality `m`. |
| Definition `def:progressing` & Remark `remark: pts` (`main.tex:424-442`) | `InstantaneousRule.IsProgressing`, `Rule.IsProgressing` | Balanced, explicit $T \ge T_i$ guards on consumed facts, at least one created offset $D_j \ge 1$. |
| Definitions `def:planning-config`, `def:critical-goal-config`, `def:compliant`, System/Update rules, Planning scenario, `def:progressing scenario`, `def:bounded-PTS` (`main.tex:448-520`) | `PredKind`, `ConfigSpec`, `IsCritical`, `IsGoal`, `Trace.IsCompliant`, `Rule.IsSystemRule`, `InstantaneousRule.IsSUR`, `InstantaneousRule.IsGUR`, `InstantaneousRule.IsUpdateRule`, `PlanningScenario`, `PlanningScenario.IsPPS`, `PlanningScenario.IsEtaSimple` | Faithful 1:1 definitions with decidable polynomial-time checkers (`isPPSBool`, `isEtaSimpleBool`, `isInitBoundedBool`). |
| Remark `remark: example-pts` (`main.tex:524-526`) | `travelScenario_isPPS`, `travelCritPair_varCount`, `travelScenario_not_isEtaSimple_three`, `travelScenario_isEtaSimple_sharp`, `travelCritSpec_nonvacuous` | Progressingness holds; see **Formalization Notes** below for the exact $\eta = 5$ simplicity threshold (vs. `3-simple`). |
| Definition `d-trace-ab-recursive` (`main.tex:533-542`) | `IsResilientTraceOpt`, `IsResilientTrace`, `IsResilientTraceBounded`, `IsResilientOpt`, `IsResilient`, `IsResilientBounded`, `ResilienceProblem` | Defined for all $a, b \in \mathbb{N}$ (subsuming $a \in \mathbb{Z}^+$ so recursive calls with $a - d_i = 0$ are total). |
| Remark `remark:parameter-observations` (`main.tex:549-552`) | `resilientTrace_globalTime_le`, `reactionTrace_globalTime_le`, `isResilientTrace_iff_forall_le_b`, `isResilientTrace_mono_n` | Total time bound $t' - t_0 \le a + b$, equivalence across $b' \ge b$, monotonicity in $n' \le n$. |
| Proposition `prop:bounded-length` (`main.tex:561-566`) | `subtrace_between_ticks_length_le` | Faithful: subtraces between consecutive `Tick`s satisfy $j - i \le m$. |
| Proposition `prop:small-traces` (`main.tex:570-573`) | `resilientTrace_length_le` | Faithful: configuration and step counts bounded by $(a + b + 1) m$. |
| Proposition `prop:BPTS-poly` (referenced at `main.tex:522`) | `isCritical_mem_P_of_etaSimple`, `computableInPolyTime_isCriticalBool` | Proved in `P` for every fixed $\eta \in \mathbb{N}$; inhabited by `travelCrit_mem_prop_BPTS_poly`. |
| Theorem `thm:upper-bound` (`main.tex:585-588`) | `resilienceProblem_mem_SigmaP` | Generalizes $a \in \mathbb{Z}^+$ to all $\eta, K, n, a, b \in \mathbb{N}$: `ResilienceProblem η K n a b ∈ SigmaP (2 * n + 1) encPlanningScenario`. |
| Remark (`main.tex:595-597`) | `unboundedSimpleResilienceProblem_mem_SigmaP` | Generalizes to all $K, n, a, b \in \mathbb{N}$: `UnboundedSimpleResilienceProblem K n a b ∈ SigmaP (2 * n + 2) encPlanningScenario`. |
| Remark (`main.tex:600-602`, polynomial-time $\eta$-simplicity check) | `computableInPolyTime_isEtaSimpleBool` | Verifying $\eta$-simplicity is computable in polynomial time. |
| $\Sigma_{2n+1}$-3SAT completeness (`main.tex:607`) | `SigmaThreeSAT`, `sigmaThreeSAT_mem_SigmaP`, `sigmaThreeSAT_sigmaPHard`, `sigmaThreeSAT_sigmaPComplete` | Proved from `Cslib.Complexity.sigmaQBF_sigmaPComplete` via a polynomial-time Tseitin transformation. |
| Theorem `thm:lower-bound` (`main.tex:613-616`) | `qbfToScenario`, `computableInPolyTime_qbfToScenario`, `qbfToScenario_isPPS`, `qbfToScenario_isEtaSimple`, `qbfToScenario_isInitBounded`, `mem_sigmaThreeSAT_iff_isResilientOpt`, `polyTimeReducible_sigmaThreeSAT_resilienceProblem`, `resilienceProblem_sigmaPHard`, `unboundedSimpleResilienceProblem_sigmaPHard` | Holds for all $\eta, n, a, b \in \mathbb{N}$ and $K \ge 2$ (and unbounded `bound = none`); every reduced instance is a $1$-simple PPS with fact size $\le 2$. |
| Corollary `thm:sigma2n+1-complete` (`main.tex:623-626`) | `resilienceProblem_sigmaPComplete` | Holds for all $\eta, n, a, b \in \mathbb{N}$ and $K \ge 2$; non-degenerate positive/negative witnesses in `Examples.lean`. |

## Formalization Notes

1. **Exact simplicity threshold in Remark `remark: example-pts` (`main.tex:524-526`, `arXiv:2401.05585`)**:
   In Section 2.3, Definition `def:bounded-PTS` (`main.tex:517-520`) defines a planning scenario to be $\eta$-simple when the total number of variables (including both first-order and time variables) appearing in each pair $\langle \mathcal{S}_i, \mathcal{C}_i \rangle \in \mathcal{CS}$ is strictly less than $\eta$. For the expository travel-planning example, the critical configuration specification displayed at `main.tex:472-475` is
   $$\{\langle \{\mathsf{Time}@T, \mathsf{Attended}(\mathrm{main}, \mathrm{no})@T_1, \mathsf{Event}(\mathrm{main}, x)@T_2\}, \{T > T_2\} \rangle\},$$
   which contains four distinct variables: one first-order variable ($x$) and three time variables ($T, T_1, T_2$). Remark `remark: example-pts` (`main.tex:524-526`) states that this example is `3-simple` and progressing. Under Definition `def:bounded-PTS`, because $4 < 3$ (and $4 < 4$) is false while $4 < 5$ holds, the least $\eta$ for which the displayed scenario is $\eta$-simple is $\eta = 5$. In `Papers/arxiv_2401_05585/Examples.lean`, we verify that the assembled expository scenario is indeed a valid progressing planning scenario (`travelScenario_isPPS`) with a non-vacuous critical specification (`travelCritSpec_nonvacuous`), and prove both the literal disproof (`travelCritPair_varCount`, `travelScenario_not_isEtaSimple_three`) and the sharp repair (`travelScenario_isEtaSimple_sharp`: $\neg \text{IsEtaSimple}\ 4 \land \text{IsEtaSimple}\ 5$). This affects only the expository remark and has no impact on any proposition, theorem, or corollary in Sections 3–4.
2. **Parameter domains**:
   In Definition `d-trace-ab-recursive` (`main.tex:535`) and Theorems `thm:upper-bound` and `thm:lower-bound`, $a$ is assumed in $\mathbb{Z}^+$ and $b, n \in \mathbb{N}$ (with $\eta \in \mathbb{Z}^+$). Because recursive calls subtract elapsed time $d_i \le a$ and may pass $a - d_i = 0$, our formalization defines `IsResilientTraceOpt` and proves all complexity bounds for all $a, b, n, \eta \in \mathbb{N}$, strictly subsuming $a, \eta \in \mathbb{Z}^+$. The lower-bound reduction `qbfToScenario` produces facts of size at most $2$ (arity-$1$ boolean facts), so Theorems `thm:lower-bound` and Corollary `thm:sigma2n+1-complete` require fact-size bound $K \ge 2$ (the paper fixes a sufficiently large constant fact-size bound $K$ implicitly).
3. **Section 5 (Maude implementation)**:
   Section 5 (`sec:implementation`, `main.tex:629-837`) describes a Maude specification of the travel-planning scenario and reports runtime measurements in `Figure \ref{fig:exp-results-nab}`. It contains no mathematical claims or theorems to formalize.

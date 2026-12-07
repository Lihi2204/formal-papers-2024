# Certifying Phase Abstraction (`arXiv:2405.04297`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Nils Froleyks, Emily Yu, Armin Biere, and Keijo Heljanko,
*Certifying Phase Abstraction* (`arXiv:2405.04297`).

## Source & Attribution

- **Title**: *Certifying Phase Abstraction*
- **Author(s)**: Nils Froleyks, Emily Yu, Armin Biere, Keijo Heljanko
- **Copyright**: Copyright © 2024 Nils Froleyks, Emily Yu, Armin Biere, Keijo Heljanko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04297 (`arXiv:2405.04297v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Cslib.Logic.PL.Proposition` (`Cslib.Logics.Propositional.Defs`) — propositional formula carrier
  underlying `Papers.arxiv_2405_04297.Form`.
- `Cslib.Logic.PL.Literal` (`CslibFrontier.Logics.Propositional.CNF`, wrapping `Std.Sat.Literal`) —
  Boolean literal carrier underlying `Papers.arxiv_2405_04297.Cube` and
  `Papers.arxiv_2405_04297.SignalTarget`.
- `Mathlib.Logic.Function.DependsOn` — bridged to `Papers.arxiv_2405_04297.SemIndep` via
  `semIndep_iff_dependsOn_compl` and `dependsOn_of_forall_semIndep`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2405_04297` across the following modules:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2405_04297/Basic.lean` | Boolean formulas, cofactors, semantic equivalence/implication/independence, cubes, stratified circuits, unrollings, safety, inductive invariants, cube simulations, cube lassos, and `Circuit.map`. |
| `Papers/arxiv_2405_04297/RestrictedSimulation.lean` | Restricted simulation (`def:ressim`), support/extension lemmas (`lem:konly`, `lem:resext`, `lem:konly_f`, `lem:fext`), safety preservation (`thm:safety`), witness circuits (`def:wit`), stratified simulation comparison (`prop:strat`, `prop:kwit`), rewrite circuits, and COI reduction (`def:reduced`, `thm:reduced`). |
| `Papers/arxiv_2405_04297/Unfolding.lean` | Periodic signals (`def:ps`), `d`-step circuit forwarding, and repaired `n`-step unfolded circuits (`def:unfold`) with exact safety equivalence. |
| `Papers/arxiv_2405_04297/Factoring.lean` | Unfolded cube lassos and loop invariants (Lemmas 5–6 in the Appendix), factor circuits (`def:fac`), and composite witness circuits (`def:compwit`, `thm:compwit`). |
| `Papers/arxiv_2405_04297/FoldedWitnessDefs.lean` | `n = 1` witness folding (`foldedWitnessOne_isWitness`), repaired `n`-folded witness circuit (`def:unfoldwit`), stratification, restricted simulation, and property decomposition. |
| `Papers/arxiv_2405_04297/FoldedWitness.lean` | Inductive-invariant proof for `n ≥ 2` (`thm:nfolded`, `foldedWitnessCircuit_isWitness`) and end-to-end certification soundness (`phaseAbstraction_certification_sound`). |
| `Papers/arxiv_2405_04297/Counterexamples.lean` | Compiling counterexamples for the five source-text notes described in `## Formalization Notes`. |
| `Papers/arxiv_2405_04297/Witnesses.lean` | Non-degenerate joint non-vacuity witnesses: the Figure 6 clock-copy circuit (`d = 0, n = 2`) and an input-bearing delayed circuit (`d = 1`, `n = 2` and `n = 1`) with strict COI reduction, rewriting, and auxiliary witness variables. |

## Paper-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2405.04297`):

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2405_04297` | Status |
| :--- | :--- | :--- |
| Def. Circuit (`L248-260`), Stratification (`L267-284`), Unrolling/Safety (`L263-290`), Cube simulation & lasso (`L291-303`) | `Circuit`, `Circuit.Stratified`, `Circuit.IsResetState`, `Circuit.IsStep`, `Circuit.Unrolling`, `Circuit.IsSafe`, `Circuit.InductiveInvariant`, `Cube`, `CubeSimulation`, `CubeLasso` | Faithful |
| Def. Periodic Signal `def:ps` (`L346-362`) | `SignalTarget`, `PeriodicSignal` | Repaired (Note 2) |
| Circuit forwarding (`L388-389`, `L454`) | `forwardedCircuit`, `forwardedCircuit_stratified`, `forwardedCubeLasso`, `isSafe_iff_bmc_and_forwardedCircuit_isSafe` | Faithful |
| Def. Unfolded circuit `def:unfold` (`L420-435`) | `unfoldedCircuit`, `unfoldedCircuit_stratified`, `unfoldedCircuit_isResetState_iff`, `unfoldedCircuit_isStep_iff`, `isSafe_iff_unfoldedCircuit_isSafe` | Repaired (Note 3) |
| Def. Factor circuit `def:fac` (`L452-479`) | `Circuit.factorCircuit`, `unfoldedSignalMap` | Faithful |
| Def. Rewrite circuit (`L491-494`) | `IsRewriteCircuit` | Faithful |
| Def. Reduced circuit `def:reduced` (`L500-527`) | `Circuit.coi`, `Circuit.coiStep_coi`, `Circuit.coi_subset_of_closed`, `Circuit.reducedCircuit`, `Circuit.Stratified.reducedCircuit` | Faithful |
| Def. Restricted Simulation `def:ressim` (`L559-578`) | `RestrictedSim` | Faithful |
| Def. Semantic independence (`L627-634`) | `SemIndep`, `semIndep_iff_dependsOn_compl`, `dependsOn_of_forall_semIndep` | Faithful |
| Lemma `lem:konly` (`L652-658`, `L1241-1271`) | `reset_semIndep_of_resetEquiv`, `resetFormulaOn_common_dependsOn` | Faithful |
| Theorem `thm:safety` (`L670-676`, `L1348-1370`) | `safe_of_restrictedSim`, `safe_of_isWitnessCircuit` | Faithful |
| Def. Witness circuit `def:wit` (`L686-693`) | `IsWitnessCircuit` | Faithful |
| Theorem `thm:reduced` (`L726-731`, `L1377-1396`) | `isWitnessCircuit_of_reduced`, `isWitnessCircuit_freshened_of_reduced`, `isSafe_of_witness_reduced` | Repaired (Note 1) |
| Proposition Rewrite witness (`L742-746`) | `isWitnessCircuit_of_rewrite` | Faithful |
| Def. Composite witness circuit `def:compwit` (`L752-784`) | `compositeWitnessCircuit` | Faithful |
| Theorem `thm:compwit` (`L787-792`, `L1447-1468`) | `compositeWitnessCircuit_isWitness`, `compositeWitnessCircuit_unfolded_isWitness` | Faithful |
| Def. `n`-folded witness circuit `def:unfoldwit` (`L810-889`) | `foldedWitnessCircuit` (`n ≥ 2`), `foldedWitnessOne_isWitness` (`n = 1`) | Repaired (Note 4) |
| Theorem `thm:nfolded` (`L900-908`, `L1470-1594`) | `foldedWitnessCircuit_isWitness`, `foldedWitnessOne_isWitness` | Repaired (Note 4) |
| End-to-end certification pipeline (`fig:pa`, `fig:pacert`, `L391-412`, `L910-911`) | `phaseAbstraction_certification_sound` | Proves `C.IsSafe` via `forwardedCircuit` + BMC (omitting only the external `[fmcad23]` backward witness `W_0`) |
| Prop. `prop:strat` (`L1215-1221`) | `StratifiedSim`, `restrictedSim_of_stratifiedSim` | Faithful |
| Prop. `prop:kwit` (`L1228-1233`) | `StratifiedKWitness`, `isWitnessCircuit_of_stratifiedKWitness` | Faithful |
| Lemma `lem:resext` (`L1274-1294`) | `reset_extension_of_resetEquiv` | Faithful |
| Lemma `lem:konly_f` (`L1299-1309`) | `trans_semIndep_of_transEquiv`, `trans_dependsOn_common` | Faithful (includes common inputs $I \cap I'$; see Note 5) |
| Lemma `lem:fext` (`L1310-1346`) | `step_extension_of_transEquiv` | Faithful |
| Def. Unfolded cube lasso (`L1398-1408`) & Lemma 5 (`L1419-1421`) | `unfoldedCubeLasso`, `unfoldedForwardedCubeLasso` | Repaired (Notes 2–3) |
| Def. Unfolded loop invariant (`L1409-1417`) & Lemma 6 (`L1422-1434`) | `lassoLoopInvariant`, `unfoldedLoopInvariant`, `unfoldedLoopInvariant_inductive` | Repaired (Notes 2–3) |

## Formalization Notes

Five localized differences between the literal formulas in `main.tex`
(`arXiv:2405.04297`) and the sound constructions needed for machine-checked proofs arose during
formalization. Each is accompanied by a compiling counterexample in
`Papers/arxiv_2405_04297/Counterexamples.lean` under standard Lean axioms and a minimal repair:

1. **Latch freshness in Theorem `thm:reduced` (`main.tex:726-731`, `1388-1396`).**
   The proof at `main.tex:1388-1389` asserts $L' \cap M' = L \cap M'$ when lifting a witness
   circuit $W'$ of the COI-reduced circuit $C'$ back to $C$. If $W'$ reuses a latch name dropped
   from $C$ by COI reduction ($l \in (L \setminus L') \cap M'$), then $L' \cap M' \neq L \cap M'$
   and $W'$ can disagree with $C$ on $r_l$ or $f_l$, failing `RestrictedSim`.
   - *Counterexamples*: `Papers.arxiv_2405_04297.reducedCex_inter_ne` and
     `Papers.arxiv_2405_04297.reducedCex_not_isWitness`.
   - *Repair*: `Papers.arxiv_2405_04297.isWitnessCircuit_of_reduced` adds the explicit
     freshness hypothesis `Disjoint (C.latches \ C.reducedCircuit.latches) W.latches` (satisfied
     automatically whenever backend auxiliary latches are fresh with respect to $C$).
     Up to alpha-renaming colliding dropped latches via `coiFreshenLatch`,
     `Papers.arxiv_2405_04297.isWitnessCircuit_freshened_of_reduced` and
     `Papers.arxiv_2405_04297.isSafe_of_witness_reduced` also hold unconditionally with no
     freshness hypothesis.

2. **Delay offset `+ d` in Definition `def:ps` (`main.tex:361`) and index bounds in Definition 12
   and Lemma 6 (`main.tex:1405`, `1431`).**
   Line 361 writes $c_{i + j \cdot n} \Rightarrow (l \simeq v^i)$ without the forwarding delay
   offset $+ d$ (and restricts $k^0 \in \mathbb{N}^+$, excluding $d = \delta$). When $d > 0$,
   indexing from $0$ rather than $d$ constrains pre-delay stem cubes instead of the delayed
   trajectory starting at $c_d$, so the periodic relation $l^0 \simeq v^0$ need not hold on the
   reset state of the $d$-forwarded, $n$-unfolded circuit (whether $k^0 = 0$ or $k^0 \ge 1$).
   Additionally, line 1405 writes $i \in [0, \delta' + \omega')$ rather than the inclusive
   $[0, \delta' + \omega']$, and line 1431 writes $i \in [0, n]$ rather than $i \in [0, n)$.
   - *Counterexamples*: `Papers.arxiv_2405_04297.periodicSignal_missing_delay_counterexample`
     ($k^0 = 0$) and `Papers.arxiv_2405_04297.periodicSignal_missing_delay_k0_pos_counterexample`
     ($k^0 = 1 \in \mathbb{N}^+$).
   - *Repair*: `Papers.arxiv_2405_04297.PeriodicSignal` uses $c_{d + i + j \cdot n}$ with
     `k0 : ℕ`, and `Papers.arxiv_2405_04297.unfoldedCubeLasso` and
     `Papers.arxiv_2405_04297.unfoldedLoopInvariant_inductive` use inclusive `[0, δ' + ω']` and
     half-open `p : Fin n` (`[0, n)`).

3. **Transition relation of Definition `def:unfold` (`main.tex:420-435`).**
   At `main.tex:432`, the transition for phases $i > 0$ is written $f'_{l^i} = f_{l^i}(I^i, L^{i-1})$,
   reading the current-step latch $L^{i-1}$ rather than the next-step state $L^{i-1}$ obtained by
   composing $F$ iteratively across $n$ steps. On an input-free 2-bit mod-4 counter with $n = 2$,
   this advances $(00, 01) \mapsto (10, 01)$ instead of $(10, 11)$, leaving the unfolded cube
   lasso and loop invariant (Lemmas 5–6) and breaking $n$-folded witness preservation
   (`thm:nfolded`) when $W'$ has an auxiliary latch. Moreover, when $|I| \ge 1$ and $n \ge 2$, a
   cardinality obstruction ($2^{n|I|} < 2^{(2n-1)|I|}$) shows that $n$ primary input blocks cannot
   encode the $2n - 1$ distinct input blocks governing both $(L^0, \dots, L^{n-1})$ at reset and
   $(L^n, \dots, L^{2n-1})$ after one unfolded transition unless $n - 1$ intermediate input blocks
   are latched.
   - *Counterexamples*: `Papers.arxiv_2405_04297.literalUnfolded_cubeLasso_and_loopInv_counterexample`,
     `Papers.arxiv_2405_04297.literalUnfolded_nfolded_counterexample`, and
     `Papers.arxiv_2405_04297.deterministic_nInput_unfolding_entropy_obstruction`.
   - *Repair*: `Papers.arxiv_2405_04297.unfoldedCircuit` latches the $n - 1$ phase inputs
     $K^0, \dots, K^{n-2}$ (`UnfoldLatch.histIn`) and composes `C.trans` iteratively via
     `unfoldStepForm`, establishing exact safety equivalence
     (`Papers.arxiv_2405_04297.isSafe_iff_unfoldedCircuit_isSafe`), Lemmas 5–6, and
     Theorem `thm:nfolded` for all input sets and all $n \ge 1$.

4. **Witness folding details in Definition `def:unfoldwit` (`main.tex:810-889`) and Theorem
   `thm:nfolded` (`main.tex:900-908`, `1470-1594`).**
   Four localized issues appear in the literal specification of the $n$-folded witness circuit:
   - *Case $n = 1$*: the phase-counter index set $[0, n - 2]$ is empty when $n = 1$. Handled
     separately by `Papers.arxiv_2405_04297.foldedWitnessOne_isWitness`.
   - *Conjunction bound (`L861`) and reversed indices in $q^3$ (`L868-870`)*: line 861 writes
     $\bigwedge_{i \in [0, 6]} q^i$ omitting $q^7, q^8$, and lines 868–870 write
     $L^i \simeq F(I^{i-1}, L^{i-1})$ instead of $L^{i-1} \simeq F(I^i, L^i)$ (counterexample:
     `Papers.arxiv_2405_04297.literalFoldedWitness_q3_counterexample`).
   - *Initialization of auxiliary latches $N = M' \setminus L'$ (`L837`)*: setting $s_l = s'_l$
     at $t = 0$ evaluates $s'_l$ on uninitialized shift latches $L^1, \dots, L^{n-1}$
     (counterexample: `Papers.arxiv_2405_04297.literalFoldedWitness_resetN_counterexample`).
   - *Input-dependent $Q'$ in $q^5$ (`L879`)*: evaluating $Q'(J^0, \dots)$ at a single free
     witness input $J^0$ across phases $i < n - 1$ (while $N$ holds its state) fails one-step
     consecution when $Q'$ depends on an input $j \in J'$ (counterexamples:
     `Papers.arxiv_2405_04297.literalFoldedWitness_inputDepQ_counterexample` and
     `Papers.arxiv_2405_04297.literalFoldedWitness_inputDepQ_full_q0_q8`, which additionally
     verifies $q^0\text{–}q^4, q^6\text{–}q^8$).
   - *Repair*: `Papers.arxiv_2405_04297.foldedWitnessCircuit` (for $n \ge 2$) uses shift length
     $m = 2n - 1$, delayed stratified initialization of $N$ via `W'.resetSubst` while $\neg b^m$,
     latched witness inputs `FoldLatch.holdJ`, corrected shift-consistency $q^3$, universal input
     quantification `forallInputProp` for phases $i < n - 1$ in $q^5$, and all nine conjuncts
     $q^0, \dots, q^8$, proved sound in `Papers.arxiv_2405_04297.foldedWitnessCircuit_isWitness`
     and composed end-to-end in `Papers.arxiv_2405_04297.phaseAbstraction_certification_sound`.

5. **Common inputs in Lemma `lem:konly_f` (`main.tex:1299-1309`).**
   Line 1304 literally writes that $f'_l(I', L')$ semantically only depends on latches in
   $L \cap L'$, omitting common inputs $I \cap I'$. The proof at `main.tex:1307-1308` ("follows the
   same logic as that of Lemma `lem:konly`") and Lemma `lem:fext` require semantic dependence on
   all common variables $(I \cap I') \cup (L \cap L')$.
   - *Counterexample*: `Papers.arxiv_2405_04297.lem_konly_f_common_input_counterexample`.
   - *Formalization*: `Papers.arxiv_2405_04297.trans_dependsOn_common` proves semantic dependence
     on `commonVars C C'` ($(I \cap I') \cup (L \cap L')$).

## Concrete Non-Vacuity Witnesses

`Papers/arxiv_2405_04297/Witnesses.lean` instantiates `phaseAbstraction_certification_sound` on
two non-degenerate circuits:

1. **Figure 6 clock-copy circuit (`main.tex:916-925`)**: `fig6Circuit` (`d = 0, n = 2`, 2
   latches, alternating clock `l_0` and delayed copy `l_1`, property `¬(l_0 ∧ l_1)`), certified via
   `fig6Circuit_isSafe`.
2. **Delayed input-bearing circuit with strict COI reduction**: `delayedInputCircuit` (`ι = Fin 1`,
   `κ = Fin 3`, delay `d = 1`, non-trivial De Morgan rewrite `delayedInputRewrite2`, strict COI
   latch removal `delayedInput_strict_coi_reduction`, non-empty extra witness input `J'` and
   auxiliary latch `N`), certified via both `delayedInputCircuit_isSafe` (`n = 2`) and
   `delayedInputCircuit_isSafe_n1` (`n = 1`).

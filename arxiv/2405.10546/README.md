# You Can't Solve These Super Mario Bros. Levels: Undecidable Mario Games (`arXiv:2405.10546`)

This Lean 4 formalization establishes **RE-completeness** for all nine formalizable compiled
theorems and corollaries of MIT Hardness Group, Erik D. Demaine, Lilly Hall, Hayashi Layers,
Ricardo Ruiz, and Naveen Venkat, *"You Can't Solve These Super Mario Bros. Levels: Undecidable
Mario Games"* (`arXiv:2405.10546`). All proofs are complete under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *You Can't Solve These Super Mario Bros. Levels: Undecidable Mario Games*
- **Author(s)**: MIT Hardness Group, Erik D. Demaine, Lilly Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat
- **Copyright**: Copyright © 2026 MIT Hardness Group, Erik D. Demaine, Lilly Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10546 (`arXiv:2405.10546`); DOI: https://doi.org/10.1016/j.tcs.2025.115549; Theoretical Computer Science
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Theorem Map

Every compiled theorem and corollary from `main.tex` is mapped 1-to-1
to a proved Lean 4 declaration in `namespace Papers.arxiv_2405_10546`:

| Source Result (`main.tex`) | Description | Lean Declaration | Module |
| :--- | :--- | :--- | :--- |
| Theorem (`main.tex:405`) | Reachability with `Inc-Dec-JZ` is RE-complete | `Papers.arxiv_2405_10546.incDecJZReach_reComplete` | `Papers/arxiv_2405_10546/GadgetReductions.lean` |
| Theorem (`main.tex:465`) | Reachability with `Inc-JZDec` is RE-complete | `Papers.arxiv_2405_10546.incJZDecReach_reComplete` | `Papers/arxiv_2405_10546/JZDecReduction.lean` |
| Corollary (`main.tex:487`) | Reachability with `Inc-DecNZ-PZ` is RE-complete | `Papers.arxiv_2405_10546.incDecNZPZReach_reComplete` | `Papers/arxiv_2405_10546/DecNZPZReduction.lean` |
| Theorem `\label{planar}` (`main.tex:503`) | Planar reachability with planar `Inc-DecNZ-PZ` systems is RE-complete | `Papers.arxiv_2405_10546.planarIncDecNZPZReach_reComplete` | `Papers/arxiv_2405_10546/PlanarGadgets.lean` |
| Theorem `\label{thm:incab-decnzcd-pz}` (`main.tex:542`) | Reachability with `Inc[a,b]-DecNZ[c,d]-PZ` (`0 < a ≤ b`, `0 < c ≤ d`) is RE-complete | `Papers.arxiv_2405_10546.incDecNZPZIntervalReach_reComplete` | `Papers/arxiv_2405_10546/IntervalTheorem.lean` |
| Theorem `\label{NSMBUndecidable}` (`main.tex:669`) | Level reachability across all *New Super Mario Bros.* games (`ds`, `wii`, `u`, `two`) is RE-complete | `Papers.arxiv_2405_10546.nsmbReachable_reComplete` | `Papers/arxiv_2405_10546/NSMB.lean` |
| Theorem (`main.tex:806`) | Level reachability across all four styles of *Super Mario Maker 1* is RE-complete | `Papers.arxiv_2405_10546.smm1Reachable_reComplete` | `Papers/arxiv_2405_10546/SMM1.lean` |
| Theorem (`main.tex:873`) | Level reachability across all four normal styles of *Super Mario Maker 2* is RE-complete | `Papers.arxiv_2405_10546.smm2NormalReachable_reComplete` | `Papers/arxiv_2405_10546/SMM2Normal.lean` |
| Theorem (`main.tex:1047`) | Level reachability in *Super Mario Maker 2* (*Super Mario 3D World* style) is RE-complete | `Papers.arxiv_2405_10546.smm3dwReachable_reComplete` | `Papers/arxiv_2405_10546/SMM3DW.lean` |

## Upstream Declarations Used

- `CslibFrontier.Foundations.Computability.ComputablePred`: `REPred`, `ManyOneReducible` (`≤₀`),
  `REComplete`, `ComputablePred.rePred_exists`, `ComputablePred.computable_iff`, `Primrec.to_comp`.
- `CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2`: universal `TM2` stack machine
  (`Turing.PartrecToTM2.finProgram`) compiled into 6-counter machines via base-5 stack encoding.
- `Mathlib.Computability.Reduce`, `Mathlib.Computability.Primrec.List`,
  `Mathlib.Computability.PartrecBasis`: computability primitives, `Primcodable`, and list/option
  primitive recursion combinators.
- `Mathlib.Logic.Relation`: `Relation.ReflTransGen` for finite reachability traces.

## Module Architecture

Root umbrella module: `Papers/arxiv_2405_10546.lean` (re-exporting all 56 submodules).

1. **Counter Gadgets & Counter Machines (`§2.1–§2.3`)**:
   - `Gadgets`: `REHard`, `REComplete`, `Gadget`, `System`, `ReachProblem`, `GadgetReach`,
     `incDecJZ`, `incJZDec`, `incDecNZPZ`, `incDecNZPZInterval`, `PlanarLayout`, and general `REPred`
     trace verification (`rePred_gadgetReach_of_computable`).
   - `CounterMachines`, `CounterCompilation`: 2-counter / multi-counter machines (`CounterHalts`)
     and unconditional proof of `counterHalts_reComplete` by compiling universal `TM2`.
   - `GadgetReductions`, `JZDecCompleteness`, `JZDecReduction`, `DecNZPZReduction`: many-one
     reductions proving `incDecJZReach_reComplete`, `incJZDecReach_reComplete`, and
     `incDecNZPZReach_reComplete`.
2. **Planar & Interval Gadgets (`§2.3–§2.4`)**:
   - `PlanarCells`, `PlanarCompiler`, `PlanarCompleteness`, `PlanarCompletenessEq`,
     `PlanarSoundness`, `PlanarGadgets`:
     orthogonal grid compilation with symmetric self-closing door crossovers from `Inc-DecNZ-PZ`,
     proving `planarIncDecNZPZReach_reComplete`.
   - `IntervalDisjointness`, `IntervalInvariant`, `IntervalReduction`, `IntervalSoundness`,
     `IntervalTheorem`: edge duplicator and `[max(G_0), min(G_1)]` interval simulation (`G_0`, `G_1`),
     proving `incDecNZPZIntervalReach_reComplete`.
3. **New Super Mario Bros. Series (`§3`)**:
   - `NSMBModel`, `NSMBCompiler`, `NSMBChambers`, `NSMBEdges`, `NSMBDec`, `NSMBInc`, `NSMBGadgets`,
     `NSMBCompleteness`, `NSMBSoundnessHelpers`, `NSMBSoundnessEnemyBase`, `NSMBSoundnessEnemy`,
     `NSMBSoundnessPlayerGridBase`, `NSMBSoundnessPlayerGrid`, `NSMBSoundnessPlayerRow0Mid`,
     `NSMBSoundnessPlayerRow0End`, `NSMBSoundnessPlayerRow0`, `NSMBSoundness`, `NSMB`:
     event- and location-controller grid semantics implementing `Inc[1,2]-DecNZ[1,2]-PZ` and
     event-based crossovers, proving `nsmbReachable_reComplete`.
4. **Super Mario Maker 1 & 2 (`§4`)**:
   - `SMMPlanar`, `SMMPlanarEq`: shared planar embedding verification, wire-segment walks, and `SmmNormalStyle`.
   - `SMM1Model`, `SMM1Compiler`, `SMM1Helpers`, `SMM1Completeness`, `SMM1Soundness`, `SMM1`:
     *Super Mario Maker 1* mechanics (P-switches, coins/bricks, global-ground track platforms,
     trampolines, Goombas, spikes, one-ways), proving `smm1Reachable_reComplete`.
   - `SMM2NormalModel`, `SMM2NormalCompiler`, `SMM2NormalHelpers`, `SMM2NormalCompleteness`,
     `SMM2NormalSoundness`, `SMM2Normal`: *Super Mario Maker 2* normal-style mechanics (on/off
     switches/blocks, conveyor-timed shells, P-switch clown cars, Thwomp/seesaw launch), proving
     `smm2NormalReachable_reComplete`.
   - `SMM3DWModel`, `SMM3DWCompiler`, `SMM3DWHelpers`, `SMM3DWCompleteness`, `SMM3DWSoundness`,
     `SMM3DW`: *Super Mario Maker 2* (*Super Mario 3D World* style) mechanics (global-ground cloud
     blocks, Koopas, clear pipes, snowballs, spike-activated red/blue spike blocks, donut blocks),
     proving `smm3dwReachable_reComplete`.

## Formalization Notes

- **Discrete transition semantics for Mario games**: The four Mario game formalizations (`NSMB`,
  `SMM1`, `SMM2Normal`, `SMM3DW`) model levels as finite 2D tile grids with explicit gadget
  chambers, timers, switches/events, and enemy multisets whose `step` relations are decidably
  checkable (`Primrec`), capturing the exact one-way, P-switch/on-off, enemy-counter, and
  global-ground invariants used by the paper's constructions.
- **Uncompiled comments in `main.tex`**: In `main.tex`, the
  constant-size theorem `\label{constantSize}` (`main.tex:613`) is enclosed in
  `\begin{comment}...\end{comment}` (and an earlier `\begin{corollary}\label{constantSize}` at
  `main.tex:605` is `%`-commented), placing it outside the compiled TeX document and hence outside
  compiled-TeX formalization scope. Similarly, the `%`-commented crossover paragraphs in Sections
  4.1 and 4.2 are unnecessary for the main theorems because `smm1Reachable_reComplete`,
  `smm2NormalReachable_reComplete`, and `smm3dwReachable_reComplete` reduce directly from planar
  `Inc-DecNZ-PZ` systems via `PlanarGadgets`.

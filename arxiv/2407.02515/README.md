# Formalization of *Functional variant of Polynomial Analogue of Gandy's Fixed Point Theorem*

## Formalization Notes

1. **Strictness on `false` in Term Evaluation (`main.tex`, lines 50–78, `eq:fiteration` and monotonicity of $\Gamma$)**
   - **Compiled source statement**: In `eq:fiteration` (`main.tex` lines 50–58), when $f_i(w) = \mathrm{false}$ and $\gamma_i(w) = t_j \neq \mathrm{false}$ with $|\overline{x}| = |\overline{w}|$, the $(n+1)$-th iterate $f_i^{(n+1)}(w)$ is defined by substituting the current approximations $f_r^{(n)}$ directly into the term $t_j(\overline{x})$, without specifying that $t_j$ must evaluate strictly to $\mathrm{false}$ when any recursive call $f_r^{(n)}(w_s)$ returns $\mathrm{false}$. Lines 63–74 then assert that $\Gamma$ is monotone ($g \subseteq h \implies \Gamma(g) \subseteq \Gamma(h)$) and yields an increasing chain $g^{(k)} \subseteq g^{(k+1)}$.
   - **Note**: Under literal non-strict base-structure evaluation (`rawEvalTerm` / `rawGammaStep`), an arbitrary polynomial-time base operation in $\sigma$ can distinguish the distinguished `false` element from non-`false` values and return a non-`false` value when a recursive argument is `false`, while returning `false` (or a different value) once that recursive call becomes defined (non-`false`) at a later iteration. Consequently, `rawGammaStep` is not monotone and $f^{(1)} \subseteq f^{(2)}$ fails even for genuine polynomial-time GNF-systems.
   - **Compiling counterexample (`Papers/arxiv_2407_02515/ErrataCounterexample.lean`)**: `errataSystem` constructs a $1$-function polynomial-time GNF-system over `HWList ℕ` with distinguished atom `0` (`false`), base language `errataLang` having a $0$-ary constant `.list []` and a $1$-ary check symbol mapping `.atom 0` to `.list []` and any non-`.atom 0` value to `.atom 0`, `f₀ 0 _ = .atom 0`, and `γ 0` assigning the constant term to `.atom 0` and the check-recursive term to `.list [.atom 0]`:
     - `instIsPolyGNFSystemErrataSystem` proves that `errataSystem` satisfies every condition of `IsPolyGNFSystem`.
     - `errataSystem_rawGammaStep_not_monotone` proves `∃ g h, tupleExtends 0 g h ∧ ¬ tupleExtends 0 (rawGammaStep errataSystem g) (rawGammaStep errataSystem h)`.
     - `errataSystem_rawIterFn_not_extends` proves `¬ tupleExtends 0 (rawIterFn errataSystem 1) (rawIterFn errataSystem 2)` (specifically `rawIterFn errataSystem 1 0 (.list [.atom 0]) = .list []` whereas `rawIterFn errataSystem 2 0 (.list [.atom 0]) = .atom 0`).
   - **Amended formalization**: `Defs.lean` and `FixedPoint.lean` define `strictEvalTerm` and `gammaStep` so that if any occurring recursive call `recCallTarget t r = some j` yields `.atom falseAtom`, `strictEvalTerm` returns `.atom falseAtom` directly before evaluating `toXYTerm t`. Under `gammaStep`, monotonicity (`gammaStep_monotone`), chain extension (`iterFn_step_extends`), and the fixed-point theorems (`gammaStep_fStar`, `fStar_least_fixedPoint`, `fStar_computableInPolyTime`, `polyGNF_leastFixedPoint_computableInPolyTime`) all hold unconditionally, and `errataSystem_strict_fixedPoint_eval` verifies the repaired behavior on `errataSystem`.

## Source & Attribution

- **Title**: *Functional variant of Polynomial Analogue of Gandy's Fixed Point Theorem*
- **Author(s)**: Andrey Nechesov
- **Copyright**: Copyright © 2024 Andrey Nechesov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02515 (`arXiv:2407.02515v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2407.02515v1` (`main.tex`).
- **Scope & statement repair**: Every definition, GNF condition, fixed-point property, simultaneous rank-induction size/work bound, and the main theorem (polynomial-time computability of the least fixed point of any polynomial-time GNF-system) from the compiled paper is formalized faithfully on canonical `FirstOrder.Language` terms (`Mathlib.ModelTheory.Semantics`), hereditary finite lists (`PaperLib.Computability.Complexity.HereditaryList`), and polynomial-time multi-tape Turing machines (`PaperLib.Computability.Complexity.PolynomialTime.*`). As documented in `## Formalization Notes`, the term evaluation in `eq:fiteration` (`main.tex` lines 50–78) requires strict propagation of the distinguished `false` atom across recursive calls; we prove a concrete counterexample (`ErrataCounterexample.lean`) refuting monotonicity and chain extension under literal non-strict evaluation and formalize the main results under the repaired strict operator `gammaStep`.

## Module Map

- `Papers/arxiv_2407_02515.lean` — Root module re-exporting the formalization.
- `Papers/arxiv_2407_02515/Defs.lean` — Re-exports extended first-order signature `withUnaryFuns`, partial extension ordering (`partialExtends`, `tupleExtends`), GNF normal-form predicates (`HasShallowRecCalls`, `IsGNFTerm`), reduced variable decomposition `toXYTerm`, strict term evaluation `strictEvalTerm`, and linear `HWList` encoding bounds from `PaperLib.Computability.Complexity.GNFSystem.Basic`, and defines the paper's `GNFSystem` and `IsPolyGNFSystem` structures.
- `Papers/arxiv_2407_02515/FixedPoint.lean` — Monotone step operator `gammaStep`, finite iterates `iterFn`, $\omega$-limit `fStar`, rank-`w.rank + 1` stabilization (`fStar_eq_iterFn_rank`), and least fixed-point theorems (`gammaStep_fStar`, `fStar_least_fixedPoint`).
- `Papers/arxiv_2407_02515/BitDecoding.lean` — Fixed-width symbol/list decoding (`decodeListFromBits`) and polynomial-time `encodeHWList` / `encodeBitChunks` combinators.
- `Papers/arxiv_2407_02515/ClockedMachine.lean` — Clocked step-bounded simulation of finite `TM2` computations yielding polynomial-time raw bit transducers (`exists_raw_of_computableInPolyTime`, `exists_rawBits_of_computableInPolyTime`).
- `Papers/arxiv_2407_02515/BottomUpBFS.lean` — Polynomial-time `HWList` accessors (`tailIter`, `arity`, `children`) and breadth-first tree linearization `postSubnodesOfDepth` ordering children strictly before parents.
- `Papers/arxiv_2407_02515/RankBounds.lean` — Simultaneous rank-induction output-size bound (`exists_rank_size_bound`) and call-tree work recurrence (`gnfEvalWork`, `exists_rank_size_and_work_bound`).
- `Papers/arxiv_2407_02515/ErrataCounterexample.lean` — Concrete counterexample `errataSystem` over `HWList ℕ` refuting monotonicity (`errataSystem_rawGammaStep_not_monotone`) and chain extension (`errataSystem_rawIterFn_not_extends`) under non-strict `rawGammaStep`.
- `Papers/arxiv_2407_02515/MainTheorem.lean` — Polynomial-time bottom-up dynamic programming proof of `fStar_computableInPolyTime` and `polyGNF_leastFixedPoint_computableInPolyTime`.
- `Papers/arxiv_2407_02515/ConcreteWitness.lean` — Mutually recursive `n = 2` witness system `witnessSystem` over `HWList ℕ` verifying `IsPolyGNFSystem`, depth-$\ge 2$ evaluation (`witnessSystem_fStar_depth2`), and joint instantiation of `polyGNF_leastFixedPoint_computableInPolyTime`.

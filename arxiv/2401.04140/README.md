# Generalizations of Quantum-Wajsberg Algebras (`arXiv:2401.04140`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lavinia Corina Ciungu, *Generalizations of quantum-Wajsberg algebras*
(`arXiv:2401.04140`), built directly on the canonical quantum-algebra carriers in `PaperLib`
(`BEAlgebra`, `BoundedBEAlgebra`, `InvolutiveBEAlgebra`, `QuantumWajsbergAlgebra`,
`LeftOrthomodularAlgebra`, `WajsbergAlgebra`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

The following two minor typographical discrepancies appear in the compiled LaTeX source
(`main.tex`, `arXiv:2401.04140`) and are formalized with both
counterexamples to the literal printed statements and proofs of the intended statements in
`Papers/arxiv_2401_04140/Generalizations.lean`:

1. **`Proposition \ref{gqw-30-10}(6)` (`main.tex`, line 376)**
   - **Printed statement**: Under `(IOM)`, $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)) = x$,
     omitting the outer complement on the second term $(z^* \to x^*)$.
   - **Note**: In the two-element Boolean involutive BE algebra `Bool` (which satisfies
     `(IOM)`), setting $x = y = z = \mathrm{false}$ yields
     $\mathrm{false} \Cup ((\mathrm{true} \to \mathrm{true})^* \Cup (\mathrm{true} \to \mathrm{true})) = \mathrm{false} \Cup (\mathrm{false} \Cup \mathrm{true}) = \mathrm{true} \neq \mathrm{false}$.
     This counterexample is formalized in `not_gqw_30_10_6_uncomplemented`.
   - **Formalized statement**: Both inner terms carry outer complements, matching the proof on
     line 428 (`(x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*))`):
     $$x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x.$$
     Proved in `cup_bCompl_imp_bCompl_cup`.

2. **`Proposition \ref{gqw-50}(4)` (`main.tex`, line 448)**
   - **Printed statement**: In an implicative-orthomodular algebra $X$,
     $(z \to y) \Cup (z \to x) = z \to y$ for all $x, y, z \in X$, omitting the hypothesis
     $x \le_Q y$.
   - **Note**: Without $x \le_Q y$, the identity fails in `Bool` at $x = \mathrm{true}$,
     $y = \mathrm{false}$, $z = \mathrm{true}$, where
     $(\mathrm{true} \to \mathrm{false}) \Cup (\mathrm{true} \to \mathrm{true}) = \mathrm{false} \Cup \mathrm{true} = \mathrm{true} \neq \mathrm{false} = \mathrm{true} \to \mathrm{false}$.
     This counterexample is formalized in `not_gqw_50_4_unrestricted`.
   - **Formalized statement**: Assuming $x \le_Q y$, right-monotonicity of $\to$ (`Proposition \ref{gqw-30-10}(3)`) gives $z \to x \le_Q z \to y$, and `Proposition \ref{gqw-30-10}(2)` yields
     $$(z \to y) \Cup (z \to x) = z \to y.$$
     Proved in `ImplicativeOrthomodularAlgebra.imp_cup_imp_of_leQ`.

## Source & Attribution

- **Title**: *Generalizations of quantum-Wajsberg algebras*
- **Author(s)**: Lavinia Corina Ciungu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.04140 (`arXiv:2401.04140v2`); arXiv math.LO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: All definitions, axioms, lemmas, propositions, theorems, corollaries, separating
  six-element examples, effect-algebra constructions, and HSP variety closures from Sections 2–7 of
  `main.tex` are formalized and proved under standard Lean axioms.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2401_04140` and are
  re-exported by `Papers/arxiv_2401_04140.lean`.
- **Formalization notes**: Two minor typographical omissions in the source preprint
  (`Proposition \ref{gqw-30-10}(6)` and `Proposition \ref{gqw-50}(4)`) are documented with
  formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_04140.lean` | Root export | Publicly imports all five submodules below. |
| `Papers/arxiv_2401_04140/Defs.lean` | Sections 2–3, 7 (`\ref{qmv-30}`, `\ref{qbe-30-1}`, `\ref{gqw-10}`–`\ref{gqw-20-10}`, `\ref{gqw-70}`, `\ref{gqw-100}`, `\ref{gqw-160-10}`) | `SatisfiesQW3`, `SatisfiesQW3'`, `SatisfiesQW2'`, `SatisfiesIOM`, `SatisfiesIOM'`, `SatisfiesIOM''`, `SatisfiesPimpl`, `PreWajsbergAlgebra`, `ImplicativeOrthomodularAlgebra` (`IOMAlgebra`), `MetaWajsbergAlgebra`, `PreMVAlgebra`, `MetaMVAlgebra`, `ImplicativeBEAlgebra`, `ImplicativeOrthomodularLattice`, `OrthomodularSoftlattice`, `OrthomodularWidelattice`, inclusion maps, and definitional equivalences. |
| `Papers/arxiv_2401_04140/Generalizations.lean` | Section 3 (`\ref{gqw-30}`–`\ref{gqw-200}`) | `involutiveBE_iom_tfae`, `iom_iff_satisfiesIOM`, `iom_iff_satisfiesQW2'`, `iom_qw_iff_metaWajsberg`, `equivQuantumWajsbergIOMOfPimpl`, `equivIOMPreWajsbergOfPimpl`, arithmetic rules (`\ref{gqw-30-10}`, `\ref{gqw-50}`, `\ref{gqw-50-10}`), 6-element separating models (`ExampleQW`, `ExamplePreW`, `ExampleIOM`, `ExampleMetaW`), and formalization notes repairs/counterexamples. |
| `Papers/arxiv_2401_04140/Commutative.lean` | Section 4 (`\ref{cgqw-10}`–`\ref{cgqw-60}`) | `WajsbergAlgebra.leQ_iff_wLe`, `WajsbergAlgebra.prop_cgqw_20`, `equivSupCommPreWajsbergAlgebra`, `equivSupCommIOMAlgebra`, `equivSupCommMetaWajsbergAlgebra`, `preWajsberg_isSupComm_iff_le_imp_leQ`, `preWajsberg_isSupComm_iff_le_antisymm`, `quantumWajsberg_isSupComm_iff_le_antisymm`, `iom_isSupComm_iff`, `metaWajsberg_isSupComm_iff_le_antisymm`. |
| `Papers/arxiv_2401_04140/CommutativeCenter.lean` | Sections 2, 5 (`\ref{qbe-30}(9)–(10)`, `\ref{ciom-10}`–`\ref{ciom-140}`) | `Commutes`, `commutativeCenter`, `commutes_tfae`, closure under complementation, $\Cup$, $\Cap$, and $\to$ (`commutes_bCompl`, `cup_assoc_of_commutes`, `cup_mem_commutativeCenter`, `cap_mem_commutativeCenter`, `cup_imp_eq_imp_cap_imp`, `imp_cap_eq_imp_cap_imp`, `imp_mem_commutativeCenter`), `commutativeCenterWajsbergAlgebra`, `quantumWajsberg_isSupComm_iff_commutativeCenter_eq_univ`. |
| `Papers/arxiv_2401_04140/LogicAndVariety.lean` | Section 6 (`\ref{liom-10}`–`\ref{liom-40}` and §2 HSP closure) | `EffectAlgebra`, `ImplicativeOrthomodularAlgebra.toEffectAlgebra`, `ExamplePreW.not_leQ_bCompl_symm`, `InvolutiveBEHom`, `InvolutiveBESubalgebra`, and `H`/`S`/`P` variety closure (`ofSurjectiveHom`, `subalgebra`, `pi`) for `PreWajsbergAlgebra`, `ImplicativeOrthomodularAlgebra`, `MetaWajsbergAlgebra`, and `QuantumWajsbergAlgebra`. |

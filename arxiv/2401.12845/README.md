# Implicative-Orthomodular Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lavinia Corina Ciungu, *"Implicative-orthomodular lattices"* (`arXiv:2401.12845v1`).

## Formalization Notes

The following discrepancies were identified between the compiled LaTeX statements in `main.tex` (`arXiv:2401.12845v1`) and the corresponding valid algebraic identities proved in the text.

### 1. Proposition 4.6(4) (`\label{ioml-50}`, `main.tex` lines 581 and 594)

- **Printed statement**: Under `(IOM)`, $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)) = x$.
- **Note**: The outer complement $^*$ on the second inner term $(z^* \to x^*)$ is omitted in the statement and final proof line, whereas the preceding dual step writes $x^* \Cup ((y \to x)^* \Cup (z \to x)^*) = x^*$ and Theorem 4.7 (`\label{ioml-60}`, line 615) applies the complemented form $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x$.
- **Counterexample**: In any nontrivial involutive BE algebra (including `Bool` and `TenElementIOML`), evaluating the printed left-hand side at $x = y = z = 0$ yields $0 \Cup (0 \Cup 1) = 1 \neq 0$ (`Papers.arxiv_2401_12845.InvolutiveBEAlgebra.not_forall_cup_cup_bCompl_imp_unrepaired`, `Papers.arxiv_2401_12845.Bool.not_prop46_part4_printed`, `Papers.arxiv_2401_12845.TenElementIOML.not_prop46_part4_printed`).
- **Formalized statement**: Under `(IOM)`, $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x$ (`Papers.arxiv_2401_12845.InvolutiveBEAlgebra.cup_cup_bCompl_imp_of_isIOM`, `Papers.arxiv_2401_12845.ImplicativeOrthomodularLattice.cup_cup_bCompl_imp`). (Note also that Proposition 4.6(1) states $x \to (y \Cap x) = x \to y$ while its proof derives $(x \to y) \to (y \Cap x) = x$; both hold under `(IOM)` and both are formalized.)

### 2. Remark 4.17 (`\label{ioml-150-20}`, `main.tex` lines 812–814)

- **Printed statement**: Using the mutually inverse transformations $\varphi$ ($x \to y := (x \wedge y')'$) and $\psi$ ($x \wedge y := (x \to y^*)^*$, $x' := x^*$) from Proposition 4.8, `(Imod)` and `(Wmod)` are equivalent and *"hence the implicative-modular algebras are definitionally equivalent to modular lattices"*.
- **Note**: Bare modular lattices $(X, \wedge, \vee)$ do not carry an involutive orthocomplementation $'$ needed to define $\varphi$ and recovered by $\psi$.
- **Counterexample**: The three-element chain `Fin 3` (`0 < 1 < 2`) is a bounded modular lattice that admits no ortholattice structure and hence no `ImplicativeModularAlgebra` structure (`Papers.arxiv_2401_12845.Fin.isModularLattice_three_and_not_nonempty_implicativeModularAlgebra`).
- **Formalized statement**: Restoring the ambient ortholattice data as in Proposition 4.8 and Iorgulescu's definition of modular ortholattices immediately preceding Remark 4.17 (`main.tex` lines 780–787), implicative-modular algebras are definitionally equivalent via $\varphi$ and $\psi$ to **modular ortholattices** (`Papers.arxiv_2401_12845.ImplicativeModularAlgebra.equivModularOrtholattice`), and on any ortholattice `(Imod)` is equivalent to `(Wmod)` (`Papers.arxiv_2401_12845.Ortholattice.isIMod_implicative_iff_wmod`).

### 3. Lemma 5.10(5) (`\label{gioml-150}`, `main.tex` lines 1046–1048)

- **Printed statement**: Under `(QW₂)`,
  $((y \to z^*) \to (x \to (y \to (y \to z^*)^*)^*)) \to ((y \to z^*) \to (x \to ((y \to z^*) \to (x \to (y \to (y \to z^*)^*))^*)))^* = ((y \to z^*) \to x^*)^*$.
- **Note**: In the second antecedent, the complement $^*$ is placed on $(x \to \cdots)$ rather than on $((y \to z^*) \to (x \to (y \to (y \to z^*)^*)^*))$, and the inner $(y \to (y \to z^*)^*)^*$ omits $^*$. The proof on line 1074 explicitly specifies substituting $x \mapsto y \to z^*$, $y \mapsto x$, and $z \mapsto y \to (y \to z^*)^*$ into Lemma 5.10(3).
- **Counterexample**: Refuted on `Bool` at $(x, y, z) = (\mathrm{true}, \mathrm{true}, \mathrm{false})$ (`Papers.arxiv_2401_12845.Bool.imp_printed_subst_ne`) and on `SixElementIOMWL` at $(a, a, 0)$ (`Papers.arxiv_2401_12845.SixElementIOMWL.imp_printed_subst_ne`).
- **Formalized statement**: The substitution specified on line 1074 holds under `(QW₂)` (`Papers.arxiv_2401_12845.InvolutiveBEAlgebra.imp_bCompl_imp_subst_of_satisfiesQW2`).

### 4. Lemma 5.11(3) and Lemma 5.11(5) (`\label{gioml-160}`, `main.tex` lines 1082 and 1084–1085)

- **Printed statements**: Under `(QW₂)` and `(Iabs-i)`:
  - Part (3): $x \to (y^* \to (y \to ((x \to y) \to ((y \to z)^* \to (x \to (x \to y)^*))))) = x \to y$.
  - Part (5): $(x \to (x \to y^*)^*) \to (y^* \to (y \to ((y \to x^*) \to (x \to (x \to y^*)^*)^*)^*)^*) = (x \to (x \to y^*)) \to y$.
- **Note**: Part (3) omits outer complements on the inner implications and writes $(y \to z)^*$ in place of $y \to z^*$; Part (5) omits the complement $^*$ on $(x \to y^*)^*$ on the right-hand side. The proofs on lines 1108 and 1110 explicitly specify the exact substitutions into Lemma 5.11(2) and Lemma 5.11(4).
- **Counterexamples**: Both literal formulas are refuted on `Bool` (`Papers.arxiv_2401_12845.Bool.imp_bCompl_imp_uncomplemented_ne`, `Papers.arxiv_2401_12845.Bool.imp_bCompl_imp_rhs_uncomplemented_ne`) and on `SixElementIOMWL` (`Papers.arxiv_2401_12845.SixElementIOMWL.imp_bCompl_imp_uncomplemented_ne`, `Papers.arxiv_2401_12845.SixElementIOMWL.imp_bCompl_imp_rhs_uncomplemented_ne`).
- **Amended statements**: The substitution instances specified on lines 1108 and 1110 hold under `(QW₂)` and `(Iabs-i)` (`Papers.arxiv_2401_12845.InvolutiveBEAlgebra.imp_bCompl_imp_subst_of_satisfiesQW2_of_isIAbsI`, `Papers.arxiv_2401_12845.InvolutiveBEAlgebra.imp_bCompl_imp_self_subst_of_satisfiesQW2_of_isIAbsI`).

## Source & Attribution

- **Title**: *Implicative-orthomodular lattices*
- **Author(s)**: Lavinia Corina Ciungu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.12845 (`arXiv:2401.12845v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, remarks, and finite table examples in Sections 2–5 of `arXiv:2401.12845v1` are formalized in Lean 4 and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All declarations in `Papers/arxiv_2401_12845/` live inside `namespace Papers.arxiv_2401_12845`, built on reusable algebraic carriers in `PaperLib.Logic.QuantumAlgebra`.

## Module Overview

### Reusable Quantum-Algebra Foundations (`PaperLib.Logic.QuantumAlgebra`)

- `PaperLib.Logic.QuantumAlgebra.SoftLattice`: algebraic lattice/ortholattice constructors (`Lattice.ofAlgebraic`, `Ortholattice.ofOneDeMorgan`, `ComplOrthomodularLattice.ofOM`), modularity characterizations `(Wmod)` and `(Vmod)`, softlattices, widelattices, orthosoftlattices, orthowidelattices, orthomodular softlattices/widelattices, modular ortholattices, modular algebras, and definitional equivalences with involutive left-m-BE algebras.
- `PaperLib.Logic.QuantumAlgebra.WeakWajsberg`: pre-Wajsberg (`(QW₁)`), implicative-orthomodular (`(QW₂)`), and meta-Wajsberg (`(QW₃)`) algebras, pairwise equivalence of `(IOM)`, `(IOM')`, `(IOM'')`, and `(QW₂)`, intersection identities $\mathbf{QW} = \mathbf{preW} \cap \mathbf{IOM} = \mathbf{metaW} \cap \mathbf{IOM}$, and finite separation models.
- `PaperLib.Logic.QuantumAlgebra.QuantumMV`: Giuntini's quantum-MV algebras (`QuantumMVAlgebra`), definitional equivalence with quantum-Wajsberg algebras (`QuantumMVAlgebra.equivQuantumWajsbergAlgebra`), the Dvurečenskij–Pulmannová characterization of orthomodular lattices (`Ortholattice.exists_quantumMVAlgebra_iff_orthomodular`), and Hilbert-space closed-subspace models (`ClosedSubmodule 𝕜 E`).

### Paper Formalization (`Papers.arxiv_2401_12845`)

- `Papers/arxiv_2401_12845.lean`: top-level public umbrella importing all four paper modules.
- `Papers/arxiv_2401_12845/ImplicativeBE.lean` (Section 3): implicative BE algebras (`ImplicativeBEAlgebra`, `(Impl)`), axiom characterizations via `(iG)`, `(Pimpl)`, and `(Iabs-i)`, implicative-ortholattices (`ImplicativeOrtholattice`), implicative-orthosoftlattices (`ImplicativeOrthosoftlattice`), implicative-orthowidelattices (`ImplicativeOrthowidelattice`), bundled `Equiv`s with `Ortholattice`, `Orthosoftlattice`, and `Orthowidelattice`, the intersection $\mathbf{IOL} = \mathbf{IOSL} \cap \mathbf{IOWL}$, and models on `Bool`, `BenzeneO6`, and `ClosedSubmodule 𝕜 E`.
- `Papers/arxiv_2401_12845/ImplicativeOrthomodularLattice.lean` (Section 4, Part A): implicative-orthomodular lattices (`ImplicativeOrthomodularLattice`), characterizations via `(IOM)`, `(IOM')`, `(IOM'')`, bundled `Equiv` with `ComplOrthomodularLattice`, equivalence of `(QW₁)`, `(QW₂)`, and `(QW)` under `(Impl)`, inclusions into quantum-Wajsberg, pre-Wajsberg, meta-Wajsberg, and quantum-MV algebras, the 10-element example (`TenElementIOML`), and infinite non-Boolean Hilbert-subspace models.
- `Papers/arxiv_2401_12845/ImplicativeModular.lean` (Section 4, Part B): implicative-modular algebras (`ImplicativeModularAlgebra`, `(Imod)`), equivalence with `(Imod')`, bundled `Equiv`s with `ModularAlgebra` and `ModularOrtholattice`, strict inclusion $\mathbf{IMOD} \subsetneq \mathbf{IOML}$ via `TenElementIOML`, the 6-element $MO_2$ model (`SixElementIMOD`), and the `Fin 3` separation counterexample.
- `Papers/arxiv_2401_12845/SoftAndWideLattices.lean` (Section 5): orthomodular condition `(Pom)`, implicative-orthomodular softlattices (`ImplicativeOrthomodularSoftlattice`) and widelattices (`ImplicativeOrthomodularWidelattice`), bundled `Equiv`s with `OrthomodularSoftlattice` and `OrthomodularWidelattice`, equivalence $\mathbf{IOMSL} = \mathbf{IOML}$, characterization $\mathbf{IOMWL} = \mathbf{QW} \cap \mathbf{IOWL}$, and the 6-element non-implicative `IOMWL` model (`SixElementIOMWL`).

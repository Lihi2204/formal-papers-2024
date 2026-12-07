# Formalization of `arXiv:2403.16762v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies and minor typographical notes observed when formalizing Lavinia Corina Ciungu, *"Foulis-Holland theorem for implicative-orthomodular lattices"* (`main.tex`, `arXiv:2403.16762v1`), together with the corresponding refutations and amended statements in `Papers/arxiv-2403.16762/Errata.lean`.

### Note

#### 1. Lemma 2.4(3) (label `qbe-20-10`, `main.tex:206, 217`): reflexivity of $\le_L$

- **Compiled source statement**: Asserts that $\le_L$ is an order relation on any involutive BE algebra $X$, remarking in the proof (`main.tex:217`) that *"obviously, $\le_L$ is reflexive"*.
- **Counterexample**: In any involutive BE algebra, transitivity (`leL_trans`) and antisymmetry (`leL_antisymm`) hold unconditionally, whereas global reflexivity $\forall x \in X,\; x \le_L x$ holds if and only if $X$ satisfies $(iG)$ ($x^* \to x = x$ for all $x \in X$; `leL_refl_iff_iG`). The canonical five-element involutive BE algebra `NonQWInvolutiveBE` (`PaperLib.Logic.QuantumAlgebra.BEAlgebra`) violates $\le_L$-reflexivity (`not_leL_nonQWInvolutiveBE`, `not_leL_refl_nonQWInvolutiveBE`, `erratum_qbe_20_10_refutation_nonQWInvolutiveBE`).
- **Formalized statement**: `leL_refl_iff_iG` and `leLPartialOrder_of_iG` (`Papers/arxiv-2403.16762/Preliminaries.lean`), as well as `ImplicativeInvolutiveBEAlgebra.leLPartialOrder` (`Papers/arxiv-2403.16762/IOML.lean`), which equips every implicative involutive BE algebra with the partial order $\le_L$.

#### 2. Proposition 3.8(6) (label `ioml-50`, `main.tex:314`): direction of the BE inequality

- **Compiled source statement**: States that in an implicative-orthomodular lattice $X$, $x \le_Q y$ and $x \le y$ imply $x = y$.
- **Counterexample**: In any nontrivial involutive BE algebra (including every nontrivial IOML, e.g., `Bool`), $0 \le_Q 1$ and $0 \le 1$ hold while $0 \neq 1$ (`not_forall_leQ_le_eq_of_nontrivial`, `erratum_ioml_50_6_refutation_bool`). Since $x \le_Q y$ already implies $x \le y$ (`le_of_leQ`), the hypothesis $x \le y$ is redundant rather than opposite to $x \le_Q y$.
- **Formalized statement**: The intended hypothesis is $y \le x$, matching Proposition 3.8's usage in Proposition 4.18 (`main.tex:699-701`). Under $x \le_Q y$ and $y \le x$, $x = y$ holds in every involutive BE algebra (`InvolutiveBEAlgebra.eq_of_leQ_of_le_swap` in `Papers/arxiv-2403.16762/IOMLTheory.lean`).

#### 3. Proposition 4.5 (label `dioml-10-05`, `main.tex:463-465`): missing `(IOM)` hypothesis

- **Compiled source statement**: States for an arbitrary implicative involutive BE algebra $X$ that $x\,\mathcal{C}\,y$ implies $x \Cap y = (x \to y^*)^*$.
- **Counterexample**: The proof in `main.tex:474` invokes Proposition 3.8(1) ($x \to (y \Cap x) = x \to y$), which requires orthomodularity `(IOM)`. In the six-element benzene implicative involutive BE algebra `BenzeneO6` ($\mathbf{O}_6$), `a` commutes with `bCompl` whereas `a ∩ bCompl = bCompl ≠ a = (a → bCompl^*)^*` (`benzeneO6_commutes_and_cap_ne_odot`, `erratum_dioml_10_05_refutation_benzeneO6`).
- **Formalized statement**: Restricted to `ImplicativeOrthomodularLattice X`, $x\,\mathcal{C}\,y$ implies $x \Cap y = (x \to y^*)^*$ (`ImplicativeOrthomodularLattice.cap_eq_odot_of_commutes` in `Papers/arxiv-2403.16762/Commutativity.lean`). Note that Corollary 4.6 (label `dioml-10-05-10`) still holds unconditionally for all implicative involutive BE algebras via Theorem 4.7 (`ImplicativeInvolutiveBEAlgebra.ioml_of_forall_commutes`).

#### 4. Proposition 4.18 (label `dioml-110`, `main.tex:675-677`): missing `(IOM)` hypothesis

- **Compiled source statement**: States for an arbitrary implicative involutive BE algebra $X$ that $(z, x) Idiv$ and $(z, y) Idiv$ imply $(x, y, z) Idis_1$.
- **Counterexample**: The proof in `main.tex:683, 701` invokes Lemma 3.9(2) and Proposition 3.8(6), which rely on `(IOM)`. In the eight-element non-orthomodular ortholattice `NonOML8` (viewed as an implicative involutive BE algebra via `Ortholattice.toImplicativeInvolutiveBEAlgebra`), `(e5, e4) Idiv` and `(e5, e6) Idiv` hold while `(e4, e6, e5) Idis_1` fails (`nonOML8_idiv_and_not_idis1`, `erratum_dioml_110_refutation_nonOML8`).
- **Formalized statement**: Restricted to `ImplicativeOrthomodularLattice X`, $(z, x) Idiv$ and $(z, y) Idiv$ imply $(x, y, z) Idis_1$ (`ImplicativeOrthomodularLattice.idis1_of_idivPair` in `Papers/arxiv-2403.16762/FoulisHolland.lean`).

#### 5. Proposition 5.9(3) (label `dioml-190`, `main.tex:869`): commutor of the full algebra

- **Compiled source statement**: States $X^c = X$ for an implicative-orthomodular lattice $X$.
- **Counterexample**: By Definition 5.8 (label `dioml-180`), $X^c = \{x \in X \mid \forall y \in X,\; x\,\mathcal{C}\,y\} = \mathcal{C}(X)$, which is strictly smaller than $X$ whenever $X$ has non-commuting elements. This fails in both the finite IOML `ModularM (Fin 2 ⊕ Fin 2)` and the Hilbert-space IOML `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` (`erratum_dioml_190_3_refutation_modularM`, `erratum_dioml_190_3_refutation_closedSubmodule`).
- **Formalized statement**: `commutor_univ_eq_center` ($X^c = \mathcal{C}(X)$) and `ImplicativeOrthomodularLattice.commutor_univ_eq_univ_iff` ($X^c = X \iff \text{SatisfiesIdiv } X$, i.e., $X$ is implicative-Boolean) in `Papers/arxiv-2403.16762/Center.lean`.

### Minor Typographical Notes in the Source TeX

None of the following typographical slips affect the theorem statements formalized:

- **`main.tex:345` (label `ioml-90-10` proof)**: Extra closing parenthesis in $((y \to x)^* \Cup (z \to x)^*))$.
- **`main.tex:577` (label `dioml-80` definition)**: Extra opening parenthesis in `((z^* \to x) \to (z^* \to y)^*` for $(Idis_2)$; the matching expression $(z^* \to x) \to (z^* \to y)^*$ is used in `FoulisHolland.lean` (`Idis2`).
- **`main.tex:652` (label `dioml-100` proof)**: Missing closing parenthesis in $(x \to y^*)^*$.
- **`main.tex:815` (label `dioml-160` proof)**: Missing closing parenthesis in $(x \to (z \to (z \to x^*)^*))$.
- **`main.tex:908` (label `dioml-120-10` proof)**: Missing `^*` in $((x^* \to y^*) \to (x^* \to y))^*$; the theorem statement (`main.tex:893`) and repaired line $((x^* \to y^*) \to (x^* \to y)^*)^*$ match `ioml_iff_bonzio_chajda`.
- **`main.tex:1026` (label `dioml-120-70` proof)**: Misprints $x \to (y \Cap y)$ for $x \to (y \Cap x)$ in the final equality of the proof of Proposition 6.7(1); the statement (`main.tex:1014`) reads $x \to (y \Cap x) = x \to y$.

## Source & Attribution

- **Title**: *Foulis-Holland theorem for implicative-orthomodular lattices*
- **Author(s)**: Lavinia Corina Ciungu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.16762 (`arXiv:2403.16762v1`, submitted 2024-03-25); arXiv math.LO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in `main.tex` (`arXiv:2403.16762v1`, Sections 2–6, lines 141–1049) inside `namespace Papers.arxiv_2403_16762` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Five statement discrepancies in the compiled source text were identified during formalization; each is refuted on a concrete model satisfying all stated assumptions and paired with a amended theorem in `Papers/arxiv-2403.16762/Errata.lean` and `## Formalization Notes`.

### Shared Canonical Carriers Reused

Rather than duplicating upstream definitions, all statements are built on shared canonical carriers from `PaperLib` and `Mathlib`:

- `BEAlgebra`, `BoundedBEAlgebra`, `InvolutiveBEAlgebra`, `NonQWInvolutiveBE` (`PaperLib.Logic.QuantumAlgebra.BEAlgebra`)
- `QuantumWajsbergAlgebra`, `SatisfiesQW1`, `SatisfiesQW2`, `qw_iff_satisfiesQW1_and_satisfiesQW2` (`PaperLib.Logic.QuantumAlgebra.QuantumWajsberg`)
- `Ortholattice`, `ComplOrthomodularLattice`, `Ortholattice.Commutes`, `Ortholattice.sasakiProj`, `BenzeneO6`, `ClosedSubmodule` (`PaperLib.Logic.NonClassical.OrthomodularLattice`)
- `ComplOrthomodularLattice.toQuantumWajsbergAlgebra` (`PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra`)
- `ModularM` (`ModularM (Fin 2 ⊕ Fin 2)` for $MO_2$, `PaperLib.Order.Lattice.Orthoposet.Constructions`)
- `BooleanAlgebra`, `Sublattice`, and `Bool` (`Mathlib`)

### Intended-Domain Non-Vacuity Witnesses

Every major structure and theorem is verified on genuine non-degenerate finite and infinite models in addition to `Bool`:

- **Finite non-distributive IOML**: `ModularM (Fin 2 ⊕ Fin 2)` ($MO_2$) via `ComplOrthomodularLattice.toImplicativeOrthomodularLattice`, witnessing non-commuting atoms, commuting orthogonal atoms satisfying Foulis–Holland distributivity, and `¬ IsDistributive (ModularM (Fin 2 ⊕ Fin 2))`.
- **Infinite Hilbert-space non-distributive IOML**: `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` via `ClosedSubmodule.toImplicativeOrthomodularLattice`, with concrete 1D subspaces `spanE0`, `spanE1`, and `spanDiag` witnessing non-commutativity, orthogonality-induced Foulis–Holland distributivity, and `¬ IsDistributive (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))`.
- **Finite countermodels**: `NonQWInvolutiveBE` (failing `(iG)` and $\le_L$-reflexivity), `BenzeneO6` ($\mathbf{O}_6$, failing orthomodularity and Proposition 4.5), and `NonOML8` (eight-element non-orthomodular ortholattice failing Proposition 4.18).

## Module Guide

| Module | Contents | Source coverage |
|:--- |:--- |:--- |
| `Papers/arxiv-2403.16762.lean` | Umbrella re-export module | Sections 2–6 |
| `Papers/arxiv-2403.16762/FiniteModels.lean` | `BenzeneO6` Cayley bridge and minimal 8-element `NonOML8` | Example 6.4, Remark 6.5, Proposition 4.18 |
| `Papers/arxiv-2403.16762/Preliminaries.lean` | Relation $\le_L$, 4-variable exchange, order properties, `≤` non-transitivity/non-antisymmetry | Section 2 (labels `qbe-10-10`, `qbe-20-10`) |
| `Papers/arxiv-2403.16762/IOML.lean` | `ImplicativeBEAlgebra`, `ImplicativeInvolutiveBEAlgebra`, `ImplicativeOrthomodularLattice`, equivalences with `Ortholattice` and `ComplOrthomodularLattice` | Section 3 (labels `iol-20`–`ioml-30-10`) |
| `Papers/arxiv-2403.16762/IOMLTheory.lean` | Arithmetic identities, Quantum-Wajsberg & $\le_L$ characterizations, `Bool` and `ClosedSubmodule` instances | Section 3 (labels `ioml-40`–`dioml-10-20`) |
| `Papers/arxiv-2403.16762/Commutativity.lean` | Divisibility `(Idiv)`, commutativity $\mathcal{C}$, symmetry equivalence, `IdivPair` and `Cap` characterizations | Section 4 (labels `dioml-05`–`dioml-70-10`) |
| `Papers/arxiv-2403.16762/FoulisHolland.lean` | `(Idis_1)`, `(Idis_2)`, distributive triples, Foulis–Holland theorem, characterization of distributivity via `(Idiv)` | Section 4 (labels `dioml-80`–`dioml-120`) |
| `Papers/arxiv-2403.16762/Center.lean` | Closure of $\mathcal{C}$, center $\mathcal{C}(X)$, `ImplicativeBooleanAlgebra ≃ BooleanAlgebra`, $\mathcal{K}(x)$ characterization, commutors $Y^c$ | Section 5 (labels `dioml-130`–`dioml-190`) |
| `Papers/arxiv-2403.16762/Applications.lean` | Bonzio–Chajda characterization, `BenzeneO6` non-embeddability, Foulis–Holland derivations, `ModularM` and Hilbert-space witnesses | Section 6 (labels `dioml-120-10`–`dioml-120-70`) |
| `Papers/arxiv-2403.16762/Errata.lean` | Counterexample proofs and amended theorems for the five statement discrepancies | Documented in `## Formalization Notes` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_16762'
lake exe axioms --module 'Papers.arxiv_2403_16762'
```

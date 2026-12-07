# Controlled Gates in the Clifford Hierarchy (`arXiv:2410.04711`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Controlled Gates in the Clifford Hierarchy*
- **Author(s)**: Jonas T. Anderson, Matthew Weippert
- **Copyright**: Copyright © 2024 Jonas T. Anderson, Matthew Weippert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04711 (`arXiv:2410.04711v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Controlled Gates in the Clifford Hierarchy* (`arXiv:2410.04711`) by Jonas T. Anderson and Matthew Weippert in Lean 4 (`v4.36.0`). All definitions, theorems, corollaries, single-qubit and diagonal sufficiency results, qudit generalizations, and sharp formalization-note witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers:
- `Matrix.unitaryGroup`, `Matrix.trace`, `QuotientGroup`, and `orderOf` from `Mathlib`;
- `Cslib.Quantum.Gate`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliString`, `Cslib.Quantum.Gate.hadamard`, and `Cslib.Quantum.Gate.controlled` from `CslibFrontier` (with `controlledGate_one_eq` identifying our $n$-qubit `controlledGate` with `Cslib.Quantum.Gate.controlled` on single-qubit gates).

## Module Structure

- `Papers/arxiv_2410_04711/Defs.lean`: multi-qubit Pauli gates (both $U(1)$ and $\{\pm 1, \pm i\}$ phase conventions and their equivalence `inCliffordLevel_iff_inFinitePhaseCliffordLevel` for all $k \ge 2$), the recursive Clifford hierarchy `InCliffordLevel` / `InCliffordHierarchy`, Clifford/SWAP invariance, and recursive Pauli conjugation `iterConj` ($\mathcal{F}_U[\vec{P}]$, Definition 2.1.1).
- `Papers/arxiv_2410_04711/DirectSum.lean`: block-diagonal direct sum `directSum` ($U_1 \oplus U_2$), controlled gate `controlledGate` (${\bf C}(U)$, matching `Cslib.Quantum.Gate.controlled` on single-qubit gates), tail embedding `onTailGate` ($I \otimes U$), control-qubit Paulis `xFirstGate`/`zFirstGate`, and tensor-product preservation of $\mathcal{CH}_k$.
- `Papers/arxiv_2410_04711/NecessaryConditions.lean`: Section 2 — Lemma 2.1, Theorem 2.1, Corollary 2.1.1, Lemma 2.2, Theorem 2.3, and Corollary 2.3.1, together with arbitrary-qubit / Clifford-basis control invariance and exact/projective power-of-two order consequences.
- `Papers/arxiv_2410_04711/AppendixCircuit.lean`: Appendix A — Lemma A.1, iterated circuit descent, sharp repaired Theorem A.2, and explicit counterexamples (`Gate.hadamard`, `1`) for the exact-order / smallest-$m$ wording of Theorem A.2.
- `Papers/arxiv_2410_04711/DiagonalGates.lean`: controlled multi-qubit Pauli gates in $\mathcal{CH}_2$, diagonal subgroup closure of $\mathcal{CH}_k$, power-of-two order and exact one-level climbing for normalized diagonal gates, and necessity and sufficiency for all diagonal unitaries (`main.tex:296`, stated with exact matrix order $2^k$ to handle arbitrary global phases).
- `Papers/arxiv_2410_04711/Qudits.lean`: Section 4 — generalizations of Lemma 2.1 and Theorem 2.1 to arbitrary local qudit dimension $d \ge 1$ (`[NeZero d]`) and $(n+1)$-qudit block-diagonal gates with $d$ blocks of size $d^n \times d^n$ (`quditBlockDiag_mem_cliffordLevel_one_iff`, `qudit_inCliffordHierarchy_of_blockDiag`), plus the open qudit order conjecture `QuditControlledOrderConjecture` stated as a `Prop`.
- `Papers/arxiv_2410_04711/SingleQubitGates.lean`: Section 3 single-qubit Pauli and $\pi/4$-rotation gates, the families $\mathcal{S}_H$, $\mathcal{S}_O$, $\mathcal{S}_4$, and $\mathcal{S}_4^\pm$, and multi-control Hadamard climbing ${\bf C}^m(U) \in \mathcal{CH}_{m+2} \setminus \mathcal{CH}_{m+1}$.
- `Papers/arxiv_2410_04711/SingleQubitSufficiency.lean`: Section 3 — odd-order family $\mathcal{S}_O$ with projective order $3$ and exclusion ${\bf C}(U) \notin \mathcal{CH}$, order-four family $\mathcal{S}_4^\pm$ climbing, complete single-qubit Clifford classification and witness for the missing inverse cosets, full necessity-and-sufficiency characterization for all single-qubit Clifford gates (arbitrary global phase), and joint non-vacuity witnesses.
- `Papers/arxiv_2410_04711.lean`: umbrella export module.

## Main Results

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2410_04711.*`) | Summary |
| :--- | :--- | :--- |
| Eq. `\label{CHdef}` (L46–49) | `InCliffordLevel`, `InCliffordHierarchy` | Recursive $k$-th level $\mathcal{CH}_k$ and union $\mathcal{CH}$ |
| Phase remark (L70) | `inCliffordLevel_iff_inFinitePhaseCliffordLevel` | Equivalence of $U(1)$ and $\{\pm 1, \pm i\}$ Pauli phases for $k \ge 2$ |
| Lemma 2.1 `\label{lem1}` (L67–68) | `directSum_mem_cliffordLevel_one_iff` | $U_1 \oplus U_2 \in \mathcal{CH}_1 \iff U_1 = \pm U_2 \land U_1, U_2 \in \mathcal{CH}_1$ |
| Definition 2.1.1 (L112–116) | `iterConj`, `inCliffordLevel_iff_forall_iterConj`, `exists_iterConj_not_inCliffordHierarchy` | Iterated Pauli conjugation $\mathcal{F}_U[\vec{P}]$ characterization |
| Theorem 2.1 `\label{thm1.1}` (L95–96) | `inCliffordLevel_of_directSum`, `inCliffordHierarchy_of_directSum` | $U_1 \oplus U_2 \in \mathcal{CH}_k \implies U_1, U_2 \in \mathcal{CH}_k$ |
| Corollary 2.1.1 `\label{cor1}` (L158–160) | `inCliffordHierarchy_of_controlledGate`, `inCliffordHierarchy_of_controlledOnQubit`, `inCliffordHierarchy_of_cliffordBasisControlled` | ${\bf C}(U) \in \mathcal{CH} \implies U \in \mathcal{CH}$ (any control qubit/basis) |
| Lemma 2.2 `\label{AB}` (L170–201) | `directSum_conj_xFirstGate` | $(U_1 \oplus U_2)(X \otimes I)(U_1^\dagger \oplus U_2^\dagger) = (U_1 U_2^\dagger \oplus U_2 U_1^\dagger)(X \otimes I)$ |
| Theorem 2.3 `\label{thm2.1}` (L203–204) | `directSum_inCliffordHierarchy_necessary`, `directSum_inCliffordHierarchy_necessary_finitePhase` | $U_1 \oplus U_2 \in \mathcal{CH} \implies \exists m > 0, (U_1 U_2^\dagger)^{2^m} = \pm(U_2 U_1^\dagger)^{2^m} \in \mathcal{CH}_1$ |
| Corollary 2.3.1 `\label{cor2.4}` (L263–269) | `controlledGate_inCliffordHierarchy_necessary`, `exists_orderOf_eq_pow_two_of_controlledGate_inCliffordHierarchy`, `exists_projOrder_eq_pow_two_of_controlledGate_inCliffordHierarchy` | ${\bf C}(U) \in \mathcal{CH} \implies U \in \mathcal{CH}$, $\exists m > 0, U^{2^m} \in \mathcal{CH}_1$, and $U$ has exact & projective order $2^r$ |
| Section 3 $\mathcal{S}_H$ (L276–280) | `hadamardLikeSet_multiControlled_climb` | Every $U \in \mathcal{S}_H$ has order $2$ and ${\bf C}^m(U) \in \mathcal{CH}_{m+2} \setminus \mathcal{CH}_{m+1}$ |
| Section 3 $\mathcal{S}_O$ (L282–286) | `oddOrderSet_projOrder_eq_three`, `oddOrderSet_controlled_not_inCliffordHierarchy` | Every $U \in \mathcal{S}_O$ has projective order $3$ and ${\bf C}(U) \notin \mathcal{CH}$ |
| Section 3 $\mathcal{S}_4, \mathcal{S}_4^\pm$ (L288–292) | `fullOrderFourSet_controlled_mem_cliffordLevel_three` | Every $U \in \mathcal{S}_4^\pm$ has projective order $4$ and ${\bf C}(U) \in \mathcal{CH}_3 \setminus \mathcal{CH}_2$ |
| Section 3 classification & iff (L274, L294) | `singleQubit_clifford_classification`, `controlledGate_singleQubit_clifford_iff` | For $U \in \mathcal{CH}_2(1)$, ${\bf C}(U) \in \mathcal{CH} \iff \exists k, \mathrm{orderOf}(U) = 2^k$ |
| Section 3 diagonal gates (L296) | `diag_normalized_pow_two_eq_one`, `controlledGate_diag_climb`, `controlledGate_diag_iff` | Diagonal order $2^k$, one-level climbing, and necessity/sufficiency |
| Section 4 qudits (L300–302) | `quditBlockDiag_mem_cliffordLevel_one_iff`, `qudit_inCliffordHierarchy_of_blockDiag`, `QuditControlledOrderConjecture` | Generalization of Lemma 2.1 & Theorem 2.1 to local dimension $d \ge 2$ |
| Lemma A.1 `\label{circ}` (L311–327) | `controlledGate_conj_xFirstGate`, `controlledGate_inv_conj_xFirstGate` | ${\bf C}(U)(X \otimes I){\bf C}(U)^\dagger = {\bf C}(U^2)(X \otimes U^\dagger)$ |
| Theorem A.2 `\label{adx2}` (L329–330) | `controlledGate_inCliffordHierarchy_circuit_necessary` | Sharp repaired circuit proof (see Formalization Notes) |

## Formalization Notes

1. **Appendix A, Theorem A.2 (`\label{adx2}`, `main.tex:329-330, 375`, `arXiv:2410.04711`)**:
   The proof in Appendix A derives that for ${\bf C}(U) \in \mathcal{CH}_k$, the iterated circuit gates ${\bf C}(U^{2^m})(X \otimes U^{-2^{m-1}})$ eventually reach $\mathcal{CH}_1$ for some integer $m > 0$, forcing $U^{2^m} = \pm I$ and $U^{2^{m-1}}, U^{-2^{m-1}} \in \mathcal{CH}_1$. The concluding sentence (`main.tex:375`) further asserts that $m$ can always be taken to be the *smallest* exponent with $U^{2^m} \propto I$ (so $U$ has exact order $2^m$ and $U^{-2^{m-1}}$ is a non-identity Pauli string). This stronger pairing of exact order $2^m$ with $U^{2^{m-1}} \in \mathcal{CH}_1$ does not hold in general:
   - In `Papers.arxiv_2410_04711.counterexample_adx2_hadamard`, the single-qubit Hadamard gate $H = \mathrm{Gate.hadamard}$ satisfies ${\bf C}(H) \in \mathcal{CH}_3 \subseteq \mathcal{CH}$ and has exact matrix order and exact projective order $2 = 2^1$, yet $H^{2^{1-1}} = H \notin \mathcal{CH}_1$ (the circuit recursion only reaches $\mathcal{CH}_1$ at $m = 2$, where $H^4 = I$ and $H^2 = I \in \mathcal{CH}_1$).
   - In `Papers.arxiv_2410_04711.counterexample_adx2_identity`, the identity gate $U = I$ satisfies ${\bf C}(I) = I \in \mathcal{CH}_1$, yet its exact order is $1 = 2^0$ rather than $2^m$ with $m > 0$.
   - The sharp statement established by the Appendix A circuit proof is formalized in `Papers.arxiv_2410_04711.controlledGate_inCliffordHierarchy_circuit_necessary`: $U$ has exact matrix order $2^r$ and projective order $2^s$ for some $r, s \in \mathbb{N}$, and there exists an integer $m > 0$ (possibly larger than $r$) such that $U^{2^m} = \pm 1$ and $U^{2^{m-1}}, U^{-2^{m-1}} \in \mathcal{CH}_1$.

2. **Section 3, single-qubit Clifford partition (`main.tex:290, 294`, `arXiv:2410.04711`)**:
   The text defines $\mathcal{S}_4 \equiv \{e^{i(\pi/4)\sigma} \mid \sigma \in \{X, Y, Z\}\}$ (`main.tex:290`) and states that $\{I, X, Y, Z\}$, $\mathcal{S}_H$, $\mathcal{S}_O$, and $\mathcal{S}_4$ together constitute all single-qubit Clifford gates (`main.tex:294`). Modulo $U(1)$ global phases, $\mathcal{CH}_2(1)/U(1)$ has order $24$, whereas $\{I, X, Y, Z\}$ ($4$), $\mathcal{S}_H$ ($6$), $\mathcal{S}_O$ ($8$), and $\mathcal{S}_4$ ($3$) cover $21$ cosets, omitting the three inverse order-four rotations $e^{-i(\pi/4)\sigma}$:
   - `Papers.arxiv_2410_04711.counterexample_S4_missing_inverses` proves that $e^{-i(\pi/4)Z} \in \mathcal{CH}_2(1)$ is not equal (even up to a $U(1)$ global phase) to any gate in $\{I, X, Y, Z\} \cup \mathcal{S}_H \cup \mathcal{S}_O \cup \mathcal{S}_4$.
   - Completing $\mathcal{S}_4$ to `fullOrderFourSet` ($\mathcal{S}_4^\pm = \{e^{\pm i(\pi/4)\sigma} \mid \sigma \in \{X, Y, Z\}\}$, $6$ cosets) yields the full 24-coset classification `Papers.arxiv_2410_04711.singleQubit_clifford_classification`, and all gates in $\mathcal{S}_4^\pm$ satisfy ${\bf C}(U) \in \mathcal{CH}_3 \setminus \mathcal{CH}_2$ (`fullOrderFourSet_controlled_mem_cliffordLevel_three`), establishing the complete single-qubit necessity-and-sufficiency equivalence `controlledGate_singleQubit_clifford_iff`.

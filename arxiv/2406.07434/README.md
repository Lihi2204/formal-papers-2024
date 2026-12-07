# RE-Algebras, Quasi-Determinants and the Full Toda System (`arXiv:2406.07434v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dmitry V. Talalaev's paper *RE-algebras, quasi-determinants and the full Toda system* (`arXiv:2406.07434v1`), built on canonical carriers from `Mathlib` and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Dmitry V. Talalaev, *RE-algebras, quasi-determinants and the full Toda system*, `arXiv:2406.07434v1` (`https://arxiv.org/abs/2406.07434`).

All main results of `arXiv:2406.07434v1` — Lemmas 2.1, 2.2, 2.3, and 2.4, the denominator-free identity $Y = -q^2 e_3^{(3)}$, Theorem 2.5, and the $n = 2$ specialization — hold as stated under standard Lean axioms. During formalization of the 36 Poincaré–Birkhoff–Witt (PBW) commutation relations displayed in Section 2.1 (`main.tex`), two typographical discrepancies in individual displayed PBW lines were identified and repaired:

1. **Sign on $\lambda l_1 c^+$ in the $b^+ a^+$ relation (`main.tex:252`, Section 2.1)**:
   - **Printed formula (`arXiv:2406.07434v1`, `main.tex:252`)**:
     $$b^+ a^+ = q a^+ b^+ - \lambda l_1 c^+, \qquad \lambda = q - q^{-1}.$$
   - **True relation from $R L_1 R L_1 = L_1 R L_1 R$**:
     Evaluating the $((0, 1), (1, 2))$ entry of the defining reflection equation $R L_1 R L_1 = L_1 R L_1 R$ gives $(R L_1 R L_1)_{(0,1),(1,2)} = b^+ a^+$ and $(L_1 R L_1 R)_{(0,1),(1,2)} = q a^+ b^+ + \lambda l_1 c^+$, so the sign of $\lambda l_1 c^+$ is $+$, not $-$. Note that downstream identities in Section 2.2 (such as `main.tex:320` and `main.tex:341`) already reflect the $+$ sign consistently.
   - **Counterexample and adjusted formulation (`Papers/arxiv_2406_07434/PBWRelations.lean`)**:
     - Counterexample over the quantum torus at $q = 2 \in \mathbb{Q}^\times$: `Papers.arxiv_2406_07434.errata252Matrix`, `Papers.arxiv_2406_07434.isReflectionMatrix_errata252Matrix`, `Papers.arxiv_2406_07434.errata252_printed_sign_false_matrix`, and in the universal reflection equation algebra itself `Papers.arxiv_2406_07434.errata252_printed_sign_false_universal`.
     - Repaired relation: `Papers.arxiv_2406_07434.pbw_bp_ap` and `Papers.arxiv_2406_07434.genMat3_pbw_bp_ap`.

2. **Typographical $a^{-1}$ for $q^{-1}$ in the $c^- c^+$ relation (`main.tex:267`, Section 2.1)**:
   - **Printed formula (`arXiv:2406.07434v1`, `main.tex:267`)**:
     $$c^- c^+ = c^+ c^- + \lambda a^{-1} a^+ a^- + \lambda q^{-1} l_1 (l_1 - l_3).$$
   - **True relation from $R L_1 R L_1 = L_1 R L_1 R$**:
     The generating matrix $L$ (`main.tex:217–221`) has entries $l_1, l_2, l_3, a^+, a^-, b^+, b^-, c^+, c^-$ and no scalar or generator $a$; evaluating the $((0, 2), (2, 0))$ entry of $R L_1 R L_1 = L_1 R L_1 R$ gives $q c^- c^+ + \lambda l_1 l_3 = q c^+ c^- + \lambda a^+ a^- + \lambda l_1^2$, so multiplying by $q^{-1}$ yields the coefficient $\lambda q^{-1}$ on $a^+ a^-$.
   - **Counterexample and adjusted formulation (`Papers/arxiv_2406_07434/PBWRelations.lean`)**:
     - Counterexample over the quantum torus at $q = 2 \in \mathbb{Q}^\times$ (where both $a^+$ and $a^-$ are units): `Papers.arxiv_2406_07434.errata267Matrix`, `Papers.arxiv_2406_07434.isReflectionMatrix_errata267Matrix`, `Papers.arxiv_2406_07434.errata267_undefined_a_false`, and `Papers.arxiv_2406_07434.errata267_omitted_qInv_false_universal`.
     - Repaired relation: `Papers.arxiv_2406_07434.pbw_cm_cp` and `Papers.arxiv_2406_07434.genMat3_pbw_cm_cp`.

## Source & Attribution

- **Title**: *RE-algebras, quasi-determinants and the full Toda system*
- **Author(s)**: Dmitry V. Talalaev
- **Copyright**: Copyright © 2024 Dmitry V. Talalaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07434 (`arXiv:2406.07434v1`); arXiv hep-th, math.QA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved definitions, lemmas, and theorems in this formalization rely strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. All results in `arXiv:2406.07434v1` (Section 1.3 classical $n = 3$ full Toda chopping polynomials, Section 2.1 Pyatov PBW relations, Lemmas 2.1–2.4, Theorem 2.5, the $n = 2$ specialization, and Hypothesis 2.6 for $n \le 3$) are proved unconditionally. Hypothesis 2.6 for general $n$ is formulated as an explicit named predicate `Papers.arxiv_2406_07434.TalalaevAntidiagHypothesis` (reflecting its status as an open hypothesis in the source paper for $n \ge 4$) together with its conditional transfer theorem and unconditional proofs for $n = 1, 2, 3$.

## Repository Structure

| Module / File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2406_07434.lean`](Papers/arxiv_2406_07434/) | Public umbrella module re-exporting all paper modules. |
| [`Papers/arxiv_2406_07434/Defs.lean`](Papers/arxiv_2406_07434/Defs.lean) | Section 1.3 classical full Toda chopping polynomials; $3 \times 3$ and $2 \times 2$ RE-algebras and localizations (`LocREAlgebra3`, `LocREAlgebra2`, `AntiDiagLocREAlgebra`); flag coordinates $\Delta^{ij}_{kl}$; antidiagonal quasideterminants $I_1, I_2, I_3$; $Y$; Pyatov elements $e_2^{(2)}, e_3^{(3)}$. |
| [`Papers/arxiv_2406_07434/PBWRelations.lean`](Papers/arxiv_2406_07434/PBWRelations.lean) | Full equivalence with Pyatov's 36 PBW straightening relations; exact proofs of all displayed relations of Section 2.1; quantum-torus counterexamples and adjusted formulations for the two printed PBW typos. |
| [`Papers/arxiv_2406_07434/QuasidetIdentities.lean`](Papers/arxiv_2406_07434/QuasidetIdentities.lean) | Unipotent row-shear invariance of flag coordinates; Lemmas 2.1–2.4; intermediate fraction-factoring and cancellation identities; $Y = -q^2 e_3^{(3)}$ and proportionality to the braided exterior quantum determinant; centrality in $\mathcal{A}$ and $\mathcal{A}_{\mathrm{loc}}$. |
| [`Papers/arxiv_2406_07434/MainTheorem.lean`](Papers/arxiv_2406_07434/MainTheorem.lean) | Theorem 2.5 ($I_1, I_2, I_3$ commute pairwise via $I_3 = Y I_1^{-1} I_2^{-1}$); $n = 2$ case; Hypothesis 2.6 predicate, unconditional proofs for $n = 1, 2, 3$, and conditional general-$n$ transfer; RTT-dressed quantum-torus non-vacuity and distinctness proofs. |
| `## Formalization Notes` | Statement discrepancies in two Section 2.1 PBW equations, with compiling quantum-torus counterexamples and adjusted formulations. |

### Shared Foundations Used (`PaperLib/`)

- `PaperLib.LinearAlgebra.NoncommMatrix.Quasideterminant` — noncommutative Gelfand–Retakh quasideterminants, $2 \times 2$ Schur-complement inversion, $3 \times 3$ Dodgson condensation, and lower-triangular unipotent invariance.
- `PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic` — Drinfeld Hecke $R$-matrix, quantum Yang–Baxter relation, `Matrix.IsReflectionMatrix`, RTT conjugation covariance, and universal reflection equation algebra `ReflectionEquation.REAlgebra`.
- `PaperLib.Algebra.QuantumGroup.ReflectionEquation.Localization` — Cohn's universal scalar and matrix noncommutative localizations and general localized reflection equation algebras.
- `PaperLib.Algebra.QuantumGroup.ReflectionEquation.PyatovPBW` — noncommutative polynomial straightening engine and Pyatov PBW equivalence for $2 \times 2$ and $3 \times 3$ reflection matrices.
- `PaperLib.Algebra.QuantumGroup.ReflectionEquation.QuantumDeterminant` — general-$n$ braided exterior Hecke quantum determinant, explicit $n = 0, 1, 2, 3$ formulas and centrality, and quantum-torus reflection matrix representations.

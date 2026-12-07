# Quantum CSS Duadic and Triadic Codes: New Insights and Properties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reza Dastbasteh, Olatz Sanz Larrarte, Josu Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, and Pedro Crespo Bofill, *Quantum CSS Duadic and Triadic Codes: New Insights and Properties* (`arXiv:2407.07753v1`).

## Formalization Notes

The notes below record statement discrepancies in Reza Dastbasteh, Olatz Sanz Larrarte, Josu Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, and Pedro Crespo Bofill, *Quantum CSS Duadic and Triadic Codes: New Insights and Properties* (`arXiv:2407.07753v1`).

### 1. Section 3, Proposition 1 (lines 300–306): Trivial Whole-Space Code $C = \mathbb{F}_2^n$

- **Source statement**: For any binary dual-containing linear cyclic code $C$ of length $n$, there exist even-like and odd-like duadic codes $D_1, C_1$ corresponding to a $2$-splitting of $\mathbb{Z}/n\mathbb{Z}$ given by $\mu_{-1}$ such that $C^\perp \subseteq D_1 \subseteq C_1 = D_1^\perp \subseteq C$ (Equation (4)).
- **Note**: When $C = \mathbb{F}_2^n$ (whose defining set is $A = \emptyset$), $C^\perp = \{0\} \subseteq C$ holds for every odd $n$, but a $2$-splitting of $\mathbb{Z}/n\mathbb{Z}$ given by $\mu_{-1}$ need not exist (as characterized in Theorem 3.1, such a splitting exists if and only if $\mathrm{Fix}_{-1}(n) \subsetneq \mathbb{Z}/n\mathbb{Z}$). For $n = 3$, $\mathrm{Fix}_{-1}(3) = \mathbb{Z}/3\mathbb{Z}$, so $C = \mathbb{F}_2^3$ is dual-containing and cyclic while no $\mu_{-1}$-splitting of $\mathbb{Z}/3\mathbb{Z}$ exists.
- **Counterexample & repair (`DuadicExistence.lean`)**:
  - Counterexample: `not_exists_negOne_twoSplitting_three` proves that `(⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))` is cyclic and dual-containing (`Submodule.euclideanDual ⊤ ≤ ⊤`), yet `¬ ∃ T : TwoSplitting 3, (T.b : ZMod 3) = -1`.
  - Adjusted formulation: `exists_duadic_between_dual_and_self` adds the hypothesis `C ≠ ⊤` (equivalently, nonempty defining set $A$), which guarantees $A \cap \mathrm{Fix}_{-1}(n) = \emptyset$ and constructs the desired $\mu_{-1}$-splitting and duadic codes $D_1 \subseteq C_1 = D_1^\perp$ between $C^\perp$ and $C$.

### 2. Section 2.2, Theorem 2.5 (`QuantumCSS.lean`): Strict Inclusion $C_2 \subsetneq C_1$ in the CSS Distance Formula

- **Source statement**: Theorem 2.5 assumes $C_2 \subseteq C_1$ and states that the CSS construction gives an $[\![n, k_1 - k_2, d]\!]_2$ quantum stabilizer code with $d = \min\{d(C_1 \setminus C_2), d(C_2^\perp \setminus C_1^\perp)\}$.
- **Note**: When $C_2 = C_1$, we have $k_1 - k_2 = 0$ and both coset differences $C_1 \setminus C_2$ and $C_2^\perp \setminus C_1^\perp$ are empty, whereas the stabilizer minimum distance for $k = 0$ is the minimum nonzero Pauli weight in $N(G) = G$.
- **Adjusted formulation (`QuantumCSS.lean`)**: `css_isQuantumStabilizerCode` and `cssStabilizerMinDist_eq` require the strict inclusion `C₂ < C₁` (`k₁ - k₂ > 0`), ensuring that both $C_1 \setminus C_2$ and $C_2^\perp \setminus C_1^\perp$ are nonempty and the relative minimum weight formula matches `stabilizerMinDist`.

### 3. Section 4, Corollary 1 (`ExtendedDuadicFamilies.lean`): Explicit $U_0 = \{0\}$ Hypothesis

- **Source statement**: Corollary 1 states that extending two splittings $T = (T_0, T_1, T_2)$ and $U = (U_0, U_1, U_2)$ of lengths $n_1, n_2$ with $n_1 / |T_0| \ge n_2$ yields a degenerate $[\![n_1 n_2, |T_0|, d > n_2]\!]_2$ quantum CSS duadic code, without repeating the hypothesis $U_0 = \{0\}$ from Definition 3.
- **Adjusted formulation (`ExtendedDuadicFamilies.lean`)**: `exists_degenerate_quantum_duadic_of_extended` explicitly includes `hU0 : U.X = {0}` (inherited from Definition 3, `extendedTwoSplitting`), which is needed for the extended splitting construction and the proof of $d > n_2$.

### 4. Section 5, Worked Example (`n = 31`, lines 639–640): Duplicate Coset in Printed $3$-Splitting Tuple

- **Source statement**: In Section 5 (lines 639–640), the example for $n = 31$ writes
  $$(X_\infty = Z(0),\, X_0 = Z(1) \cup Z(15),\, X_1 = Z(3) \cup Z(7),\, X_2 = Z(5) \cup Z(15))$$
  as a $3$-splitting of $\mathbb{Z}/31\mathbb{Z}$ given by $\mu_5$.
- **Note**: In $\mathbb{Z}/31\mathbb{Z}$, the $2$-cyclotomic cosets are $Z(0)$, $Z(1)$, $Z(3)$, $Z(5)$, $Z(7)$, $Z(11)$, and $Z(15)$ (each of size $5$ except $|Z(0)| = 1$). The printed tuple repeats $Z(15)$ in both $X_0$ and $X_2$ while omitting $Z(11)$, so $X_0 \cap X_2 = Z(15) \neq \emptyset$ and $\mu_5(X_0) = Z(5) \cup Z(11) \neq X_1$. Table 2 (line 654) lists the intended coset leaders $\{1, 3\}$ for $X_0$ under $\mu_5$, corresponding to $(Z(0),\, Z(1) \cup Z(3),\, Z(5) \cup Z(15),\, Z(7) \cup Z(11))$.
- **Counterexample & repair (`TriadicExamples.lean`)**:
  - Counterexample: `not_isThreeSplitting_31_paper_typo` proves `¬ IsThreeSplitting 31 5 (Z(0)) (Z(1) ∪ Z(15)) (Z(3) ∪ Z(7)) (Z(5) ∪ Z(15))`.
  - Repaired construction: `isThreeSplitting_31` and `quantumTriadicCode_31_parameters` verify that $(Z(0),\, Z(1) \cup Z(3),\, Z(5) \cup Z(15),\, Z(7) \cup Z(11))$ is a valid $3$-splitting of $\mathbb{Z}/31\mathbb{Z}$ given by $\mu_5$ and yields a $[\![31, 11, 5]\!]_2$ quantum CSS triadic code.

## Source & Attribution

- **Title**: *Quantum CSS Duadic and Triadic Codes: New Insights and Properties*
- **Author(s)**: Reza Dastbasteh, Olatz Sanz Larrarte, Josu Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill
- **Copyright**: Copyright © 2024 Reza Dastbasteh, Olatz Sanz Larrarte, Josu Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07753 (`arXiv:2407.07753v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and worked examples from Sections 2–5 of `arXiv:2407.07753v1` are formalized inside `namespace Papers.arxiv_2407_07753` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical parameter tables (`Table 1` and `Table 2`) and the empirical distance-versus-length scatter plot (`Figure 1`) are excluded except for the worked examples (`n = 7, 15, 21, 31, 43, 105`) and infinite families (`[[7^m, 1, 3^m]]_2` and `[[7^i * 15, 7, 3^(i + 1)]]_2`) verified in the modules below. Minor statement discrepancies and hypothesis clarifications in `arXiv:2407.07753v1` are documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2407_07753.lean`](Papers/arxiv_2407_07753/): Root umbrella importing all submodules.
- [`CyclicDefiningSet.lean`](Papers/arxiv_2407_07753/CyclicDefiningSet.lean): Binary cyclic codes via defining sets $A \subseteq \mathbb{Z}/n\mathbb{Z}$, generator polynomial and dimension correspondence, Euclidean dual defining sets, coordinate multipliers $\mu_b$, dual-containment criterion ($C^\perp \subseteq C \iff A \cap (-A) = \emptyset$), and the BCH minimum distance bound.
- [`QuantumCSS.lean`](Papers/arxiv_2407_07753/QuantumCSS.lean): Binary $n$-qubit Pauli group $\mathcal{P}_n$, stabilizer codes from isotropic Pauli subgroups, the Calderbank–Shor–Steane (CSS) construction $[[n, k_1 - k_2, d]]_2$ with $d = \min\{d(C_1 \setminus C_2), d(C_2^\perp \setminus C_1^\perp)\}$, and stabilizer degeneracy.
- [`DuadicCodes.lean`](Papers/arxiv_2407_07753/DuadicCodes.lean): $2$-splittings $(X, S_1, S_2)$ of $\mathbb{Z}/n\mathbb{Z}$, even-like and odd-like codewords and codes with respect to $X$, minimum odd-like weight $d_o(C)$, odd-like and even-like binary duadic codes, and all five structural properties (permutation equivalence, dimensions $(n \pm |X|)/2$, sum/intersection decompositions, dual characterization, and $d_o(C_i)^2 \ge d(C_1 \cap C_2)$).
- [`DuadicExistence.lean`](Papers/arxiv_2407_07753/DuadicExistence.lean): Minimality of $\mu_{-1}$-duadic codes among proper dual-containing cyclic codes, fixed-coset characterization $\mathrm{Fix}_b(n)$, existence criterion $\mathrm{Fix}_{-1}(n) \subsetneq \mathbb{Z}/n\mathbb{Z}$, quantum CSS duadic codes $[[n, |\mathrm{Fix}_b(n)|, d \ge \sqrt{d(C)}]]_2$, and the $n = 21$ BCH distance analysis.
- [`ExtendedSplitting.lean`](Papers/arxiv_2407_07753/ExtendedSplitting.lean): Extended splittings $(S_0, S_1, S_2)$ modulo $n_1 n_2$, Chinese remainder theorem multiplier gluing when $\gcd(n_1, n_2) = 1$, even-like distance inequality $0 < d(C_S) \le d(C_U) < n_2$, and minimum odd-like distance bounds $d_o(C_1) d(C_2) \le d_o(C) \le d_o(C_1) d_o(C_2)$.
- [`ExtendedDuadicFamilies.lean`](Papers/arxiv_2407_07753/ExtendedDuadicFamilies.lean): Degenerate quantum CSS duadic codes $[[n_1 n_2, |T_0|, d > n_2]]_2$ under $|T_0| n_2 \le n_1$, the $[[7, 1, 3]]_2$ quadratic residue duadic code, and the infinite degenerate families $[[7^m, 1, 3^m]]_2$ ($m \ge 1$) and $[[7^i \cdot 15, 7, 3^{i+1}]]_2$ ($i \ge 0$).
- [`TriadicCodes.lean`](Papers/arxiv_2407_07753/TriadicCodes.lean): $3$-splittings $(X_\infty, X_0, X_1, X_2)$ of $\mathbb{Z}/n\mathbb{Z}$, odd-like and even-like binary triadic codes, permutation equivalence, dimensions $(2n + |X_\infty|)/3$ and $(n - |X_\infty|)/3$, dual triadic distance equality $d(C_1 \setminus C_2) = d(C_2^\perp \setminus C_1^\perp)$, and quantum CSS triadic codes $[[n, (n + 2|X_\infty|)/3, d]]_2$ of rate at least $1/3$.
- [`TriadicExamples.lean`](Papers/arxiv_2407_07753/TriadicExamples.lean): Worked examples at $n = 43$ (existence of a $3$-splitting via $\mu_3$ and non-existence of any $2$-splitting) and $n = 31$ (the $[[31, 11, 5]]_2$ quantum triadic code under $\mu_5$).

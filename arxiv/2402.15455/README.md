# Rings with $u - 1$ Quasinilpotent for Each Unit $u$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of `arXiv:2402.15455v1` (*Rings with $u - 1$ quasinilpotent for each unit $u$*), by Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi, built in `namespace Papers.arxiv_2402_15455` atop canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`main.tex`).

## Source & Attribution

- **Title**: *Rings with $u-1$ Quasinilpotent for Each Unit $u$*
- **Author(s)**: Peter Danchev, Arash Javan, Omid Hasanzadeh, Ahmad Moussavi
- **Copyright**: Copyright © 2024 Peter Danchev, Arash Javan, Omid Hasanzadeh, Ahmad Moussavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15455 (`arXiv:2402.15455`, version `arXiv:2402.15455v1`); DOI: https://doi.org/10.1142/s0219498825502470; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in [`Papers/arxiv_2402_15455.lean`](Papers/arxiv_2402_15455/) and its submodules is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All 41 core lemmas, propositions, theorems, and corollaries together with all 3 multi-part examples across Sections 1–5 of `main.tex` (`arXiv:2402.15455v1`) are formalized in Lean 4, including formal counterexamples and sharp repairs for the source discrepancies documented in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2402_15455.lean`](Papers/arxiv_2402_15455/): Top-level export module re-exporting all 11 submodules.
- [`Defs.lean`](Papers/arxiv_2402_15455/Defs.lean): Section 1 and Section 2–3 core definitions (`IsUJRing`, `IsUQRing`, `IsGoodSubring`, `IsQuasiNilCleanElem`, `IsStronglyQuasiNilCleanElem`, `IsStronglyQuasiNilCleanRing`, `IsGSDrazinInvertible`, `IsGSDrazinRing`, `IsPotentRing`), basic quasinilpotent/Jacobson API, and Gürgün's equivalence (`isStronglyQuasiNilCleanElem_iff_isGSDrazinInvertible`).
- [`BasicConstructions.lean`](Papers/arxiv_2402_15455/BasicConstructions.lean): Section 2 preservation results and Section 4 radical quotients — good subrings (`Lemmas 2.2–2.3`), direct products (`Lemmas 2.4–2.5`), tail-constant subring $\mathcal{R}[R, S]$ (`Corollary 2.6`), corner rings (`Lemma 2.7`), trivial Morita context isomorphism (`trivialMoritaMatrixRingEquiv`), quasinilpotent sets and UQ characterizations for trivial extensions, formal triangular matrices, upper triangular matrices $T_n(R)$, truncated polynomials $R[X]/\langle X^n \rangle$, and formal power series $R\llbracket X \rrbracket$ (`Lemma 2.8`, `Corollary 2.9`), plus quotients modulo ideals $I \subseteq J(R)$ (`Lemma 4.1`, `Corollary 4.2`).
- [`Counterexamples.lean`](Papers/arxiv_2402_15455/Counterexamples.lean): Section 2 `Example 2.1` — inclusions $J(R), N(R) \subseteq QN(R)$ with strictness witnesses on $M_2(\mathbb{F}_2)$ (`allOnesMatrixF2`) and $\mathbb{F}_2\llbracket x \rrbracket$; intersections $QN(R) \cap U(R) = \emptyset$ (`[Nontrivial R]`) and repaired $QN(R) \cap Id(R) = \{0\}$ (with disproof of $\emptyset$); and separating counterexamples $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ (`SquareZeroGenF2`, UU and UQ, not UJ), $K = \mathbb{F}_2\llbracket x \rrbracket$ (UJ and UQ, not UU), and $L = S \times K$ (UQ, neither UJ nor UU).
- [`TwoPrimalAndUnits.lean`](Papers/arxiv_2402_15455/TwoPrimalAndUnits.lean): Section 3 Part 1 — polynomial rings over $2$-primal and reduced rings (`Theorem 3.1`, `Corollary 3.2`, `Corollary 3.3`), central closure of $QN(R)$ and non-central $M_2(\mathbb{Z})$ counterexample (`Lemma 3.4`), unit-sum criterion $U(R) + (U(R) \cap Z(R)) = QN(R)$ (`Lemma 3.5`), matrix obstruction $M_n(S)$ for nontrivial $S$ and $n \ge 2$ (`Lemma 3.6`), Dedekind finiteness (`Lemma 3.7`), and symmetry $1 - ab \in QN(R) \iff 1 - ba \in QN(R)$ (`Corollary 3.8`).
- [`StructureAndSemipotent.lean`](Papers/arxiv_2402_15455/StructureAndSemipotent.lean): Section 3 Part 2 — unit sums in $R$ and $R/J(R)$ (`Lemma 3.9`), $2 \in QN(R) \cap J(R)$, squares $x \in QN(R) \iff x^2 \in QN(R)$, and additive closure of $QN(R)$ (`Lemma 3.10`), $\mathbb{Z}_n$ classification (`Corollary 3.11`), division/local/semisimple UQ classifications (`Lemma 3.12`), Levitzki's $2 \times 2$ corner lemma and semipotent five-way equivalence (`Theorem 3.13`), and von Neumann regular equivalences (`Corollary 3.14`).
- [`CleanAndPotent.lean`](Papers/arxiv_2402_15455/CleanAndPotent.lean): Section 3 Part 3 — clean vs. quasi nil-clean elements (`Proposition 3.15`), repaired strongly-clean TFAE and formal-triangular counterexample (`Corollary 3.16`), strongly quasi nil-clean and gs-Drazin rings (`Corollary 3.17`, `Lemma 3.18`, `Corollary 3.19`), potent corner obstructions with $\mathbb{Z}_2$ boundary witnesses (`Lemma 3.20`), six-way potent UQ equivalence (`Corollary 3.21`), Artinian and finite equivalences (`Example 3.22`, `Corollary 3.23`), and potent UQ iff $J$-clean (`Corollary 3.24`).
- [`GroupRings.lean`](Papers/arxiv_2402_15455/GroupRings.lean): Section 4 — geometric partial sums of units (`Lemma 4.3`), necessary $2$-group condition (`Theorem 4.4`), Connell's nil-augmentation lemma and Chen–Nicholson's inclusion $J(R)G \subseteq J(RG)$ yielding $\Delta(RG) \subseteq J(RG)$ (`Lemma 4.5`), and locally finite $2$-group characterizations of UQ and UJ group rings (`Proposition 4.6`, `Theorem 4.7`).
- [`MatrixQuotientRings.lean`](Papers/arxiv_2402_15455/MatrixQuotientRings.lean): Section 5 presentations `CommQuotRingA` ($A_{n,m}(R)$), `NoncommQuotRingB` ($B_{n,m}(R)$), and `AltQuotRingC` ($C_n(R)$) with universal properties and induction principles, alongside matrix subrings `blockToeplitzSubringT` ($T_{n,m}(R)$), `overlapToeplitzSubringS` ($S_{n,m}(R)$), and `periodicToeplitzSubringU` ($U_n(R)$) and their unit/UQ API.
- [`MatrixQuotientEquivs.lean`](Papers/arxiv_2402_15455/MatrixQuotientEquivs.lean): Section 5 `Lemma 5.1(1)–(2)` — $A_{n,m}(R) \simeq T_{n,m}(R)$ and the repaired isomorphism $B_{n,m}(R) \simeq S_{m,n}(R)$ ($n, m \ge 1$), plus disproof $B_{2,3}(\mathbb{F}_2) \not\simeq S_{2,3}(\mathbb{F}_2)$ and degenerate index witnesses.
- [`PeriodicToeplitzEquiv.lean`](Papers/arxiv_2402_15455/PeriodicToeplitzEquiv.lean): Section 5 `Lemma 5.1(3)` — $C_n(R) \simeq U_n(R)$ for $n \ge 2$ and $n = 1$ boundary witness.
- [`SpecificUQClasses.lean`](Papers/arxiv_2402_15455/SpecificUQClasses.lean): Section 5 `Example 5.2` (explicit $4 \times 4$ and $3 \times 3$ matrix subrings and $C_4(R) \simeq T(T(R, R), M_2(R))$), `Corollary 5.3` ($\nabla_I, \nabla_J, \nabla_K$ unit descriptions), and `Lemma 5.4` (UQ equivalences and degenerate $\mathbb{F}_3$ witnesses).

## Formalization Notes

Four compiled statements/index conventions in `main.tex` (`arXiv:2402.15455v1`) require minor corrections; each has a standard-Lean-axioms disproof or boundary witness together with a proved sharp repair and all downstream claims verified:

1. **Example 2.1(2) (`main.tex:258`)**: $0 \in QN(R) \cap Id(R)$ in every ring $R$, so $QN(R) \cap Id(R) = \{0\} \neq \emptyset$ (`quasinilpotentSet_inter_setOf_isIdempotentElem_ne_empty`, repaired to `quasinilpotentSet_inter_setOf_isIdempotentElem_eq_singleton_zero`).
2. **Corollary 3.16(2) (`main.tex:645`)**: "Every clean element is a strongly quasi nil-clean" fails on a formal-triangular UQ ring (`exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem`); replacing "clean" by "strongly clean" yields the proved equivalence (`isUQRing_clean_tfae`).
3. **Lemma 3.20 (`main.tex:695–697`)**: Non-degeneracy assumptions $\bar{e} \neq 0$ in (1) and $S \neq 0$ in (2) are omitted (`exists_isPotentRing_isUQRing_zero_corner_units_add_eq_one`, `exists_isPotentRing_isUQRing_zero_corner_ringEquiv_matrix_two_zmod_one`); restored in `IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit` and `IsPotentRing.not_nonempty_corner_quotient_jacobson_ringEquiv_matrix_two`.
4. **Section 5 (`main.tex:923–1052`)**: `Lemma 5.1(2)` requires swapped indices $B_{n,m}(R) \simeq S_{m,n}(R)$ (`not_nonempty_noncommQuotRingB_two_three_ringEquiv_overlapToeplitzS_two_three`, repaired by `noncommQuotRingBEquivOverlapToeplitzS`), the proof of `Lemma 5.1(3)` (`main.tex:981`) misprints the codomain $U_n(R)$ as $S_{n,m}(R)$, and `Lemma 5.1`, `Corollary 5.3`, and `Lemma 5.4` require $n, m \ge 1$ for $A_{n,m}, B_{n,m}$ and $n \ge 2$ for $C_n$.

### 1. Intersection of Quasinilpotents and Idempotents (`Example 2.1(2)`, `main.tex:258`, `arXiv:2402.15455v1`)

- **Compiled claim**: In Example 2.1(2), the text states: *"We always have $QN(R) \cap U(R) = \emptyset$ and $QN(R) \cap Id(R) = \emptyset$ (see Cui 2018, Lemma 3.1)."*
- **Mathematical discrepancy**: In every ring $R$, the zero element $0$ is both quasinilpotent and idempotent, so $0 \in QN(R) \cap Id(R)$ and $QN(R) \cap Id(R) = \{0\}$ rather than $\emptyset$. (Separately, $QN(R) \cap U(R) = \emptyset$ holds for nontrivial rings.)
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2402_15455.quasinilpotentSet_inter_setOf_isIdempotentElem_ne_empty` ([`Counterexamples.lean`](Papers/arxiv_2402_15455/Counterexamples.lean)) proves $QN(R) \cap Id(R) \neq \emptyset$ for every ring $R$.
  - `Papers.arxiv_2402_15455.quasinilpotentSet_inter_setOf_isIdempotentElem_zmod_two_ne_empty` ([`Counterexamples.lean`](Papers/arxiv_2402_15455/Counterexamples.lean)) instantiates the counterexample on $R = \mathbb{Z}_2$.
- **Sharp repair**:
  - `Papers.arxiv_2402_15455.quasinilpotentSet_inter_setOf_isIdempotentElem_eq_singleton_zero` ([`Counterexamples.lean`](Papers/arxiv_2402_15455/Counterexamples.lean)) proves $QN(R) \cap Id(R) = \{0\}$ for every ring $R$.

### 2. Clean vs. Strongly Clean Elements (`Corollary 3.16(2)`, `main.tex:645`, `arXiv:2402.15455v1`)

- **Compiled claim**: In Corollary 3.16 (`main.tex:640–658`), condition (2) is stated as: *"Every clean element is a strongly quasi nil-clean."*
- **Mathematical discrepancy**: In a noncommutative UQ ring, a clean element need not be strongly clean and therefore need not be strongly quasi nil-clean. The compiled proof reflects this mismatch: at `main.tex:651`, `(1) ⇒ (2)` invokes Proposition 3.15, whose part (2) requires the element to be *strongly* clean; and at `main.tex:653`, `(2) ⇒ (1)` applies condition (2) only to units $u \in U(R)$, explicitly observing that $u$ is strongly clean.
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2402_15455.exists_isUQRing_and_isCleanElem_not_isStronglyQuasiNilCleanElem` and `Papers.arxiv_2402_15455.not_forall_isUQRing_isCleanElem_imp_isStronglyQuasiNilCleanElem` ([`CleanAndPotent.lean`](Papers/arxiv_2402_15455/CleanAndPotent.lean)) construct a formal triangular UQ ring $T = \begin{pmatrix} S_0 & M \\ 0 & S_0 \end{pmatrix}$—where $S_0 \subset \mathbb{F}_2(X)$ is the local UJ ring of rational functions with constant denominator $1$ and $M = \mathbb{F}_2(X)$ carries the left scalar action twisted by $X \mapsto X + 1$—and prove that $\begin{pmatrix} 1 + X & 1 \\ 0 & X \end{pmatrix} \in T$ is clean (`Ring.IsCleanElem`) but not strongly quasi nil-clean (`¬ IsStronglyQuasiNilCleanElem`).
- **Sharp repair**:
  - Replacing *"clean"* by *"strongly clean"* in condition (2) restores the equivalence: `Papers.arxiv_2402_15455.isUQRing_clean_tfae` and `Papers.arxiv_2402_15455.isUQRing_iff_forall_isStronglyCleanElem_imp_isStronglyQuasiNilCleanElem` ([`CleanAndPotent.lean`](Papers/arxiv_2402_15455/CleanAndPotent.lean)). All downstream results depending on this characterization (Corollary 3.17, Lemma 3.18, and Corollary 3.19) hold verbatim under the repaired condition.

### 3. Omitted Non-Degeneracy Hypotheses for Corner Rings (`Lemma 3.20`, `main.tex:692–698`, `arXiv:2402.15455v1`)

- **Compiled claim**: In Lemma 3.20 (`main.tex:692–698`), for a potent UQ ring $R$ with $\overline{R} = R / J(R)$:
  - `(1)` *"For any $\bar{e} = \bar{e}^2 \in \overline{R}$ and any $\bar{u}_1, \bar{u}_2 \in U(\bar{e}\overline{R}\bar{e})$, $\bar{u}_1 + \bar{u}_2 \neq \bar{e}$."*
  - `(2)` *"There does not exist $\bar{e} = \bar{e}^2 \in \overline{R}$ such that $\bar{e}\overline{R}\bar{e} \cong M_2(S)$ for some ring $S$."*
- **Mathematical discrepancy**: Taking $\bar{e} = 0$ in any potent UQ ring (such as $R = \mathbb{Z}_2$) gives the zero corner ring $\bar{e}\overline{R}\bar{e} = \{0\} \cong M_2(\mathbb{Z}_1)$, in which $\bar{0}$ is a unit satisfying $\bar{0} + \bar{0} = \bar{0} = \bar{e}$. Thus part (1) requires $\bar{e} \neq 0$ and part (2) requires $S \neq 0$ (both of which are present where Lemma 3.20 is invoked in the proof of Corollary 3.21 at `main.tex:734–736`).
- **Formal disproofs (standard Lean axioms)**:
  - `Papers.arxiv_2402_15455.exists_isPotentRing_isUQRing_zero_corner_units_add_eq_one` ([`CleanAndPotent.lean`](Papers/arxiv_2402_15455/CleanAndPotent.lean)) witnesses part (1) failing on $R = \mathbb{Z}_2$ at $\bar{e} = 0$.
  - `Papers.arxiv_2402_15455.exists_isPotentRing_isUQRing_zero_corner_ringEquiv_matrix_two_zmod_one` ([`CleanAndPotent.lean`](Papers/arxiv_2402_15455/CleanAndPotent.lean)) witnesses part (2) failing on $R = \mathbb{Z}_2$ with $\bar{e} = 0$ and $S = \mathbb{Z}_1$.
- **Sharp repairs**:
  - `Papers.arxiv_2402_15455.IsPotentRing.corner_quotient_jacobson_add_ne_one_of_isUnit` and `Papers.arxiv_2402_15455.IsPotentRing.val_corner_quotient_jacobson_add_ne_of_isUnit` assume `ebar ≠ 0`, and `Papers.arxiv_2402_15455.IsPotentRing.not_nonempty_corner_quotient_jacobson_ringEquiv_matrix_two` assumes `[Nontrivial S]` ([`CleanAndPotent.lean`](Papers/arxiv_2402_15455/CleanAndPotent.lean)). All downstream results (Corollary 3.21, Example 3.22, Corollary 3.23, and Corollary 3.24) hold with these hypotheses.

### 4. Index Order, Typo, and Non-Degeneracy Bounds in Section 5 (`Lemma 5.1`, `Corollary 5.3`, `Lemma 5.4`, `main.tex:923–1052`, `arXiv:2402.15455v1`)

### 4a. Swapped indices in `Lemma 5.1(2)` (`main.tex:928, 957–975`)

- **Compiled claim**: Lemma 5.1(2) (`main.tex:928`) states $B_{n,m}(R) \cong S_{n,m}(R)$, where $B_{n,m}(R) = R\langle x, y \mid x^n = xy = y^m = 0 \rangle$ (`main.tex:872`) and $S_{n,m}(R) \le T_{n+m-1}(R)$ (`main.tex:878–886`) has an $n \times n$ top-left Toeplitz block ($b_1, \dots, b_{n-1}$) and an $m \times m$ bottom-right Toeplitz block ($d_1, \dots, d_{m-1}$).
- **Mathematical discrepancy**: In the proof (`main.tex:957–975`), elements of $B_{n,m}(R)$ are expanded as $\sum_{i=0}^{m-1} \sum_{j=0}^{n-1} a_{ij} y^i x^j$, and $\psi$ places $a_{10}, \dots, a_{m-1,0}$ (the $y$-block, size $m \times m$) in the top-left Toeplitz block and $a_{01}, \dots, a_{0,n-1}$ (the $x$-block, size $n \times n$) in the bottom-right Toeplitz block. That matrix ring is $S_{m,n}(R)$, not $S_{n,m}(R)$. For $n \neq m$, $B_{n,m}(R)$ and $S_{n,m}(R)$ are not isomorphic as rings: for $(n, m, R) = (2, 3, \mathbb{F}_2)$, the left annihilator of the set of non-units has cardinality $2^3 = 8$ in $B_{2,3}(\mathbb{F}_2) \simeq S_{3,2}(\mathbb{F}_2)$ versus $2^2 = 4$ in $S_{2,3}(\mathbb{F}_2)$.
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2402_15455.not_nonempty_noncommQuotRingB_two_three_ringEquiv_overlapToeplitzS_two_three` ([`MatrixQuotientEquivs.lean`](Papers/arxiv_2402_15455/MatrixQuotientEquivs.lean)) proves $\neg\,\mathrm{Nonempty}\,(B_{2,3}(\mathbb{F}_2) \simeq+* S_{2,3}(\mathbb{F}_2))$.
- **Sharp repair**:
  - `Papers.arxiv_2402_15455.noncommQuotRingBEquivOverlapToeplitzS` ([`MatrixQuotientEquivs.lean`](Papers/arxiv_2402_15455/MatrixQuotientEquivs.lean)) proves $B_{n,m}(R) \simeq+* S_{m,n}(R)$ for all $n, m \ge 1$ and all rings $R$.

### 4b. Codomain misprint in the proof of `Lemma 5.1(3)` (`main.tex:981`)

- **Compiled text**: While Lemma 5.1(3) (`main.tex:930`) states $C_n(R) \cong U_n(R)$, line 981 defines the map $\phi$ with codomain written as $S_{n,m}(R)$ instead of $U_n(R)$.
- **Formalization**: `Papers.arxiv_2402_15455.altQuotRingCEquivPeriodicToeplitzU` ([`PeriodicToeplitzEquiv.lean`](Papers/arxiv_2402_15455/PeriodicToeplitzEquiv.lean)) establishes $C_n(R) \simeq+* U_n(R)$ for $n \ge 2$.

### 4c. Non-degenerate index bounds (`Lemma 5.1`, `Corollary 5.3`, `Lemma 5.4`, `main.tex:923–931, 1031–1052`)

- **Compiled statements**: Lemma 5.1 quantifies over $m, n \in \mathbb{N}$, and Corollary 5.3 / Lemma 5.4 omit explicit bounds on $n, m$. When $n = 1$ (even under $\mathbb{N} = \{1, 2, \dots\}$), the $(n-1)$-letter alternating relation in $C_1(R)$ is the empty word $1 = 0$, collapsing $C_1(R)$ to the zero ring while $U_1(R) \cong R$ is nontrivial for nontrivial $R$ (so $C_1(\mathbb{F}_2) \not\simeq U_1(\mathbb{F}_2)$ and $C_1(\mathbb{F}_3)$ is trivially UQ while $\mathbb{F}_3$ is not). Similarly, under $\mathbb{N} = \{0, 1, \dots\}$, setting $n = 0$ or $m = 0$ yields $x^0 = 1 = 0$ or $y^0 = 1 = 0$, collapsing $A_{n,m}(R)$ and $B_{n,m}(R)$ to $\{0\}$.
- **Formal boundary witnesses (standard Lean axioms)**:
  - `Papers.arxiv_2402_15455.not_nonempty_commQuotRingA_zero_one_ringEquiv_blockToeplitzT_zero_one` and `Papers.arxiv_2402_15455.not_nonempty_noncommQuotRingB_zero_two_ringEquiv_overlapToeplitzS_two_zero` ([`MatrixQuotientEquivs.lean`](Papers/arxiv_2402_15455/MatrixQuotientEquivs.lean)).
  - `Papers.arxiv_2402_15455.not_nonempty_altQuotRingC_one_ringEquiv_periodicToeplitzU_one` ([`PeriodicToeplitzEquiv.lean`](Papers/arxiv_2402_15455/PeriodicToeplitzEquiv.lean)).
  - `Papers.arxiv_2402_15455.isUQRing_commQuotRingA_zero_one_zmod_three`, `Papers.arxiv_2402_15455.isUQRing_noncommQuotRingB_zero_one_zmod_three`, and `Papers.arxiv_2402_15455.isUQRing_altQuotRingC_one_zmod_three` ([`SpecificUQClasses.lean`](Papers/arxiv_2402_15455/SpecificUQClasses.lean)).
- **Sharp repairs**:
  - Requiring `[NeZero n] [NeZero m]` ($n, m \ge 1$) for $A_{n,m}(R), B_{n,m}(R)$ and $n \ge 2$ for $C_n(R)$, all statements in Lemma 5.1, Corollary 5.3, and Lemma 5.4 are proved cleanly across `MatrixQuotientEquivs.lean`, `PeriodicToeplitzEquiv.lean`, and `SpecificUQClasses.lean`.

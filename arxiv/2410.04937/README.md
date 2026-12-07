# Riemannian-Geometric Generalizations of Quantum Fidelities and Bures-Wasserstein Distance (`arXiv:2410.04937`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Afham and Chris Ferrie, *"Riemannian-geometric generalizations of
quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937` (*Journal of Mathematical
Physics*, 2025, DOI: https://doi.org/10.1063/5.0252803).

## Source & Attribution

- **Title**: *Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance*
- **Author(s)**: A. Afham, Chris Ferrie
- **Copyright**: Copyright © 2025 A. Afham, Chris Ferrie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04937 (`arXiv:2410.04937v2`); DOI: https://doi.org/10.1063/5.0252803; *Journal of Mathematical Physics* (Rank #112)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, biconditionals,
uniqueness claims, and mathematical examples of the paper are formalized inside
`namespace Papers.arxiv_2410_04937` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
matrix-analytic and quantum-information carriers:

- **Sections 1–2 & Table 2** (`Defs.lean`, `BuresGeometry.lean`, `PolarFidelity.lean`): polar
  factors, positive-spectrum square roots, classical, Uhlmann, Holevo, Matsumoto, Log-Euclidean,
  and $z$-fidelities (including $\mathrm{F}^{1/2} = \mathrm{F}^{\mathrm{U}}$,
  $\mathrm{F}^1 = \mathrm{F}^{\mathrm{H}}$, classical diagonal reductions, and the limit
  $\lim_{z \to \infty} \mathrm{F}^z(P, Q) = \mathrm{F}^{\mathrm{LE}}(P, Q)$), together with the
  Euclidean, Bures-Wasserstein, and Affine-invariant Riemannian tangent metrics, exponential and
  logarithmic maps (`aiExp_posDef`), geodesics (`aiGeodesic_eq_sqrt_rpow_symmDiv`), and squared
  distances (`isMinOn_buresDistSq_unitaryGroup`) on positive definite complex matrices
  (`Matrix.posDefOpens`).
- **Section 3.1 & Appendix B** (`BasicProperties.lean`): all thirteen algebraic and analytic
  properties of generalized fidelity $\mathrm{F}_R(P, Q)$ (including orthogonal-range vanishing
  `orthogonal_range_iff_mul_eq_zero`) alongside explicit `Fin 2` density-matrix witnesses for the
  mathematical phenomena illustrated in Figure 1 (negative real part, non-zero imaginary part, and
  base dependence for commuting states).
- **Section 3.2** (`BuresGeometry.lean`): tangent-space linearization
  $\mathrm{B}_R(P, Q) = \|\mathrm{Log}_R^{\mathrm{BW}}(P) -
  \mathrm{Log}_R^{\mathrm{BW}}(Q)\|_R^2$ (Theorem 3.3), Frobenius-norm representations
  (Proposition 3.4 and Remark), metric axioms, and the `MetricSpace` structure for generalized
  Bures distance $\mathrm{b}_R$ (Theorem 3.5).
- **Section 4, Figure 2 & Appendix D** (`GeometricPaths.lean`): invariance and covariance of
  generalized fidelity along all eleven Bures-Wasserstein, Affine-invariant, and Euclidean geodesic
  curves (Theorems 4.1–4.9 / D.1–D.8), $x$-polar fidelity endpoint recoveries of Uhlmann, Holevo,
  and Matsumoto fidelities, and the complete fidelity inequality chain
  $\mathrm{F}^{\mathrm{M}}(P, Q) \le \mathrm{F}^{\mathrm{H}}(P, Q) \le
  \mathrm{F}^{\mathrm{U}}(P, Q)$ (`matsumotoFidelity_le_holevoFidelity_le_uhlmannFidelity`).
- **Section 5** (`PolarFidelity.lean`): special-unitary containment $U_Q U_P^* \in \mathrm{SU}(d)$
  (Proposition 5.1), symmetry and averaged-unitary trace representations of $x$-polar fidelities,
  classical diagonal and mutually-commuting reductions of interior fidelities (Definition 5.2),
  weighted-average representation of induced interior Bures-Wasserstein divergences, spectral-norm
  unit-ball containment of mean unitary factors, and a concrete `Fin 2` witness with strict
  interior norm $\|\overline{V}\|_\infty < 1$ (`exists_norm_meanUnitaryFactor_lt_one_fin_two`).
- **Section 6** (`BlockMatrixSDP.lean`, `BlockMatrixExtraction.lean`): $3d \times 3d$ block-matrix
  SDP characterization of total Uhlmann fidelity $\mathrm{F}^{\mathrm{U}}(P, R) +
  \mathrm{F}^{\mathrm{U}}(Q, R)$ and strict uniqueness of $X_\star$
  (Proposition 6.1) and linear inner-product extraction of $\mathrm{F}_R(P, Q)$,
  $\mathrm{Re}\,\mathrm{F}_R(P, Q)$, and $\mathrm{B}_R(P, Q)$ (Theorem 6.2).
- **Section 7 & Appendix A.2** (`MultivariateFidelity.lean`): Bures-Wasserstein barycenter fixed
  points, global optimality, `↔` fixed-point characterization, and strict `∃!` uniqueness,
  closed-form two-point Bures-Wasserstein geodesics, strict `∃!` uniqueness of total-fidelity
  maximizers, and the optimal total-fidelity identity for generalized multivariate fidelity
  (Theorem 7.1).
- **Section 8** (`UhlmannPurification.lean`): bipartite purifications via right partial trace,
  orthonormal and unitary `↔` characterizations (Definition 8.1,
  `mem_purifications_iff_exists_unitary`), Uhlmann's variational overlap theorem on purifications,
  and the generalized Uhlmann overlap theorem (Theorem 8.2).
- **Section 9** (`RenyiDivergence.lean`): base-dependent quantum Rényi divergence
  $\hat{D}_{\alpha, R}(P \| Q)$ (Definition 9.1), classical diagonal and commuting-base reductions,
  unification of Petz-Rényi, sandwiched, reverse sandwiched, and $\alpha$-geometric Rényi
  divergences (Theorem 9.2), $D_{1/2, z} = -2 \log \mathrm{F}^z$, $\alpha \to 1$ limits to Umegaki
  (`Matrix.relativeEntropy`) and Belavkin–Staszewski relative entropies, $\alpha \to \infty$ limit
  to max-relative entropy (`maxRelativeEntropy`), and joint intended-domain non-vacuity on
  non-commuting `Fin 2` density matrices (`intended_domain_nonvacuity_fin_two`).
- **Appendix A.1 & Appendix C** (`PolarIdentities.lean`): operator geometric mean symmetry,
  inversion, and Riccati characterization (Proposition A.2), polar factor identities (Lemma C.1),
  unitary representations and uniqueness for named fidelities (Proposition C.2, Corollary C.3),
  geodesic identities (Lemmas C.4–C.5), and Matsumoto commutativity equivalences (Lemma C.6,
  Corollary C.7).

Section 10 poses seven open research questions without theorem claims, and
Figures 1 and 3 present numerical plots whose mathematical endpoint and existence properties are
proved formally. Minor typographical discrepancies in five source expressions are documented with
formal qubit counterexamples and repaired theorems in `## Formalization Notes`.

## Module Map

| Module | Source Sections | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2410_04937/Defs.lean` | Secs. 1–5, Tables 1–2 | Core definitions and algebraic APIs for fidelities, distances, and Riemannian metrics |
| `Papers/arxiv_2410_04937/PolarIdentities.lean` | App. A.1, App. C | Operator geometric mean, polar factor identities, named-fidelity unitaries, commutativity criteria |
| `Papers/arxiv_2410_04937/BasicProperties.lean` | Sec. 3.1, Fig. 1, App. B | All 13 properties of generalized fidelity, orthogonal-range iff, and `Fin 2` witnesses |
| `Papers/arxiv_2410_04937/BuresGeometry.lean` | Sec. 2, Sec. 3.2 | Riemannian Exp/Log/geodesics, Theorem 3.3 linearization, Proposition 3.4, Theorem 3.5 `MetricSpace` |
| `Papers/arxiv_2410_04937/GeometricPaths.lean` | Sec. 4, Fig. 2, App. D | Invariance and covariance along Paths 1–11, $x$-polar recoveries, and $\mathrm{F}^{\mathrm{M}} \le \mathrm{F}^{\mathrm{H}} \le \mathrm{F}^{\mathrm{U}}$ |
| `Papers/arxiv_2410_04937/PolarFidelity.lean` | Secs. 1, 5 | Proposition 5.1 $\mathrm{SU}(d)$ factor, $x$-polar/interior fidelities, strict unit-ball witness, and $z$-fidelity / $\mathrm{F}^{\mathrm{LE}}$ limit |
| `Papers/arxiv_2410_04937/BlockMatrixSDP.lean` | Sec. 6 (Prop. 6.1) | $3d \times 3d$ total-fidelity SDP optimality, uniqueness, and polar-order counterexample |
| `Papers/arxiv_2410_04937/BlockMatrixExtraction.lean` | Sec. 6 (Thm. 6.2) | Inner-product extraction of $\mathrm{F}_R(P, Q)$ and $\mathrm{B}_R(P, Q)$ from $X_\star$ |
| `Papers/arxiv_2410_04937/MultivariateFidelity.lean` | Sec. 7, App. A.2 | Bures-Wasserstein barycenter optimality & uniqueness and Theorem 7.1 multivariate fidelity relation |
| `Papers/arxiv_2410_04937/UhlmannPurification.lean` | Sec. 8 | Definition 8.1 purifications, unitary `↔` characterization, Uhlmann bound, and Theorem 8.2 |
| `Papers/arxiv_2410_04937/RenyiDivergence.lean` | Sec. 9 | Definition 9.1, Theorem 9.2 quantum Rényi recoveries, Umegaki/BS/max limits, joint `Fin 2` non-vacuity |
| `Papers/arxiv_2410_04937.lean` | Umbrella | Public export of the formalization |

## Formalization Notes

This document records minor typographical and statement discrepancies encountered while formalizing
the staged source (`main.tex`) of A. Afham and Chris Ferrie,
*"Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance"*,
`arXiv:2410.04937` (*Journal of Mathematical Physics*, 2025, DOI:
https://doi.org/10.1063/5.0252803). Each item below is accompanied by a machine-checked
counterexample on positive definite qubit (`Fin 2`) matrices satisfying the paper's standing
assumptions, together with the repaired theorem matching the paper's proof.

---

### 1. Section 4.1, Equation 57 (`main.tex`, line 750): Transposed Symbols in Barycenter Fixed-Point Display

- **Compiled statement**: In the introductory paragraph of Section 4.1 (`main.tex`, line 750), the
  two-point Bures-Wasserstein barycenter fixed-point equation for $C = \gamma_{AB}^{\mathrm{BW}}(t)$
  is displayed as
  $$C = (1 - t)\sqrt{C^{1/2} A C^{1/2}} + t\sqrt{B^{1/2} A B^{1/2}}.$$
- **Analysis**: In the second summand, $B^{1/2} A B^{1/2}$ is a typographical transposition of
  $C^{1/2} B C^{1/2}$. Both Appendix A.2 (Equation 162, `main.tex`, line 1686) and Appendix C
  (Lemma C.4, Equation 209, `main.tex`, line 2040) state and use the intended fixed-point identity
  $$C = (1 - t)\sqrt{C^{1/2} A C^{1/2}} + t\sqrt{C^{1/2} B C^{1/2}}.$$
  At $t = 1$ on distinct positive definite qubit density matrices $A = \mathrm{diag}(16/25, 9/25)$
  and $B = \mathrm{diag}(9/25, 16/25)$, $C = \gamma_{AB}^{\mathrm{BW}}(1) = B$, whereas the
  displayed right-hand side evaluates to $\sqrt{B^{1/2} A B^{1/2}} = \mathrm{diag}(12/25, 12/25)
  \neq B$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2410_04937.eq_57_barycenter_typo_counterexample`
    (`Papers/arxiv_2410_04937/GeometricPaths.lean`).
  - Intended fixed-point theorem and uniqueness:
    `Papers.arxiv_2410_04937.bwGeodesic_fixedPoint` and
    `Papers.arxiv_2410_04937.eq_bwGeodesic_of_fixedPoint`
    (`Papers/arxiv_2410_04937/PolarIdentities.lean`).

---

### 2. Proposition 6.1 (`main.tex`, line 1159): Factor Order in Polar Unitaries $U_P$ and $U_Q$

- **Compiled statement**: In Proposition 6.1 (`\label{Prop:TotalFidelitySDP}`, `main.tex`,
  lines 1142–1160), the optimal primal matrix $X_\star$ has $(0, 2)$ and $(1, 2)$ blocks
  $P^{1/2} U_P R^{1/2}$ and $Q^{1/2} U_Q R^{1/2}$, where line 1159 writes
  $U_P := \mathrm{Pol}(R^{1/2} P^{1/2})$ and $U_Q := \mathrm{Pol}(R^{1/2} Q^{1/2})$.
- **Analysis**: In the proof immediately following Proposition 6.1 (`main.tex`, line 1168) and in
  the proof of Theorem 6.2 (`main.tex`, line 1280), the authors define and use the reversed polar
  factors $U_P := \mathrm{Pol}(P^{1/2} R^{1/2})$ and $U_Q := \mathrm{Pol}(Q^{1/2} R^{1/2})$, so
  that $\mathrm{Tr}[P^{1/2} U_P R^{1/2}] = \mathrm{Tr}[\sqrt{R^{1/2} P R^{1/2}}] =
  \mathrm{F}^{\mathrm{U}}(P, R)$. Because $\mathrm{Pol}(R^{1/2} P^{1/2}) =
  \mathrm{Pol}(P^{1/2} R^{1/2})^*$, the order printed in line 1159 produces a primal feasible block
  matrix whose objective value is strictly smaller than $\mathrm{F}^{\mathrm{U}}(P, R) +
  \mathrm{F}^{\mathrm{U}}(Q, R)$ whenever $P$ and $R$ do not commute on `Fin 2`.
- **Formalization**:
  - Counterexample to the printed factor order (`sdpPrintedX`):
    `Papers.arxiv_2410_04937.prop_6_1_printed_polar_order_counterexample`
    (`Papers/arxiv_2410_04937/BlockMatrixSDP.lean`).
  - Optimality and strict uniqueness with $U_P = \mathrm{Pol}(P^{1/2} R^{1/2})$,
    $U_Q = \mathrm{Pol}(Q^{1/2} R^{1/2})$ (`sdpOptimalX`):
    `Papers.arxiv_2410_04937.sdp_objective_sdpOptimalX` and
    `Papers.arxiv_2410_04937.existsUnique_sdpOptimalX`
    (`Papers/arxiv_2410_04937/BlockMatrixSDP.lean`).

---

### 3. Theorem 6.2(1) (`main.tex`, lines 1253 and 1259): Complex Conjugate in $\langle K, X_\star \rangle$

- **Compiled statement**: Theorem 6.2(1) (`main.tex`, line 1253) states $\langle K, X_\star \rangle
  = \mathrm{F}_R(P, Q)$ for the block matrix $K$ with $\mathbb{I}$ in block $(0, 1)$ (`\label{Eqn:KandJ}`,
  line 1259) under the Hilbert-Schmidt pairing $\langle K, X_\star \rangle =
  \mathrm{Tr}[K^* X_\star]$ (used explicitly on line 1286).
- **Analysis**: Since $K^*$ has $\mathbb{I}$ in block $(1, 0)$, $\mathrm{Tr}[K^* X_\star]$ extracts
  the $(0, 1)$ block $P^{1/2} U_P U_Q^* Q^{1/2}$ of $X_\star$, whose trace equals
  $\mathrm{Tr}[Q^{1/2} P^{1/2} U_P U_Q^*] = \mathrm{F}_R(Q, P) = \overline{\mathrm{F}_R(P, Q)}$
  rather than $\mathrm{F}_R(P, Q) = \mathrm{Tr}[P^{1/2} Q^{1/2} U_Q U_P^*]$ (in line 1288 of the
  proof, the order of $P, U_P$ and $Q, U_Q$ is tacitly swapped). Whenever
  $\mathrm{Im}\,\mathrm{F}_R(P, Q) \neq 0$, $\langle K, X_\star \rangle \neq \mathrm{F}_R(P, Q)$;
  pairing with $K^*$ (or taking $\mathrm{Tr}[K X_\star]$) recovers $\mathrm{F}_R(P, Q)$, while the
  symmetrized real-part and squared-Bures pairings in Theorem 6.2(2)–(3) hold unchanged.
- **Formalization**:
  - Exact evaluation $\langle K, X_\star \rangle = \overline{\mathrm{F}_R(P, Q)}$ and qubit
    density-matrix counterexample:
    `Papers.arxiv_2410_04937.inner_sdpExtractK_sdpOptimalX` and
    `Papers.arxiv_2410_04937.thm_6_2_extractK_conjugate_counterexample`
    (`Papers/arxiv_2410_04937/BlockMatrixExtraction.lean`).
  - Repaired extraction identities:
    `Papers.arxiv_2410_04937.inner_conjTranspose_sdpExtractK_sdpOptimalX` and
    `Papers.arxiv_2410_04937.trace_sdpExtractK_mul_sdpOptimalX`, alongside Theorem 6.2(2)–(3)
    (`inner_symm_sdpExtractK_sdpOptimalX`, `inner_sdpExtractJ_sdpOptimalX`).

---

### 4. Section 9, Equation 137 (`main.tex`, line 1465): Omitted Outer $1 - \alpha$ Exponent in $D_\alpha^{\mathrm{RS}}$

- **Compiled statement**: Equation 137 (`main.tex`, line 1465) writes
  $$D_\alpha^{\mathrm{RS}}(P \| Q) = D_{\alpha, 1-\alpha}(P \| Q) =
    \frac{1}{\alpha - 1} \log \mathrm{Tr}\!\left[P^{\frac{\alpha}{2(1-\alpha)}} Q
    P^{\frac{\alpha}{2(1-\alpha)}}\right].$$
- **Analysis**: Substituting $z = 1 - \alpha$ into Equation 134 ($D_{\alpha, z}$) retains the outer
  power $z = 1 - \alpha$ inside the trace, giving
  $\mathrm{Tr}[(P^{\alpha/(2(1-\alpha))} Q P^{\alpha/(2(1-\alpha))})^{1-\alpha}]$, which is the
  expression derived and used in the proof of Theorem 9.2 (Equation 151, `main.tex`, line 1549).
  Without the outer $1 - \alpha$ exponent, for normalized positive definite qubit density matrices
  $P = Q = \frac{1}{2} I_2$ and $\alpha = \frac{1}{2}$, the printed expression evaluates to
  $-2 \log(\frac{1}{2}) = 2 \log 2 \neq 0$, whereas $D_{1/2, 1/2}(P \| Q) = 0$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2410_04937.eq_137_unexponentiated_counterexample`
    (`Papers/arxiv_2410_04937/RenyiDivergence.lean`).
  - Repaired definition and Theorem 9.2 recovery:
    `Papers.arxiv_2410_04937.reverseSandwichRenyiDiv`,
    `Papers.arxiv_2410_04937.alphaZRenyiDiv_one_sub`, and
    `Papers.arxiv_2410_04937.generalizedRenyiDiv_reverseSandwich`
    (`Papers/arxiv_2410_04937/RenyiDivergence.lean`).

---

### 5. Proposition C.2 (`main.tex`, line 1963): Positivity Condition for Uniqueness of Polar Unitary

- **Compiled statement**: The concluding sentence of Proposition C.2
  (`\label{Prop:NamedFidelitiesUnitary}`, `main.tex`, line 1963) states that
  $V = \mathrm{Pol}(P^{-1/2} Q^{1/2})$ is the unique unitary matrix such that
  $P^{1/2} V Q^{1/2}$ is Hermitian.
- **Analysis**: Whenever $P^{1/2} V Q^{1/2} = P \# Q$ is Hermitian and nonzero (in particular for
  all $P, Q \in \mathbb{P}_d$ with $d \ge 1$), the negated unitary $W = -V$ satisfies
  $W \neq V$ and makes $P^{1/2} W Q^{1/2} = -(P \# Q)$ Hermitian as well. Both the proof of
  Proposition C.2 (`main.tex`, line 1977) and its downstream invocation (`main.tex`, line 2107)
  establish and use uniqueness among unitaries making $P^{1/2} V Q^{1/2}$ positive definite (or
  positive semidefinite).
- **Formalization**:
  - Counterexample to Hermitian-only uniqueness:
    `Papers.arxiv_2410_04937.prop_c2_hermitian_uniqueness_counterexample`
    (`Papers/arxiv_2410_04937/PolarIdentities.lean`).
  - Repaired uniqueness theorems under positive definiteness / positive semidefiniteness:
    `Papers.arxiv_2410_04937.existsUnique_unitary_sqrt_mul_posDef` and
    `Papers.arxiv_2410_04937.existsUnique_unitary_sqrt_mul_posSemidef`
    (`Papers/arxiv_2410_04937/PolarIdentities.lean`).

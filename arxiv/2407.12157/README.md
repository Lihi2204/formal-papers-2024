# `arXiv:2407.12157v3` — Parity-Deformed $sl(2,R)$, $su(2)$, and $so(3)$ Algebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records five local formula discrepancies found while formalizing W. S. Chung, H. Hassanabadi, L. M. Nieto, and S. Zarrinkamar, *"Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum Optics and Quantum Communications Applications"*, `arXiv:2407.12157v3` (`main.tex`). In each case, the paper's underlying construction is sound (Case 1): the formalization includes both standard-Lean-axioms disproofs of the literal stated equations under all standing assumptions and proofs of the sharp repaired relations.

---

### 1. $Z_2$-Graded Quasi-Polynomial Operators (`main.tex:269, 285, 290`, Subsection 2.2)

- **Source statement** (`main.tex:269, 285, 290`, labels `loweringandraising`, `samaholl`):
  On the $Z_2$-graded quasi-polynomials $\phi_n^\nu(x) = \prod_{k=0}^{n-1}(x - k - \nu(-1)^k)$, the paper defines the parameter-reflecting shift operators
  $$a = T_\nu e^{\partial_x} - 1, \qquad a^\dagger = (x - \nu) T_\nu e^{-\partial_x}, \qquad T_\nu F(\nu) = F(-\nu),$$
  and asserts $[a, a^\dagger]\phi_n^\nu = (1 + 2\nu R)\phi_n^\nu$ and $N = a^\dagger a - \nu + \nu R$ (with $R\phi_n^\nu = (-1)^n \phi_n^\nu$).
- **Note**:
  While $a \phi_n^\nu = [n]_\nu \phi_{n-1}^\nu$, $a^\dagger \phi_n^\nu = \phi_{n+1}^\nu$, and $(a^\dagger)^n 1 = \phi_n^\nu$ hold verbatim (`litQuasiA_wignerQuasiPoly`, `litQuasiAd_wignerQuasiPoly`, `litQuasiAd_pow_one`), direct expansion on bivariate parameter-dependent polynomials $F(x, \nu)$ shows
  $$[a, a^\dagger] F(x, \nu) = (1 + 2\nu) F(x, \nu)$$
  identically (`litQuasi_comm_a_ad`), because $T_\nu$ acts on $\nu$ in $(x - \nu)$ and flips $-\nu$ back to $+\nu$ rather than introducing $(-1)^n$. Likewise, $(a^\dagger a)\phi_n^\nu = [n]_{-\nu}\phi_n^\nu$, so $(a^\dagger a - \nu + \nu R)\phi_n^\nu = (n - 2\nu + 2\nu(-1)^n)\phi_n^\nu$, which equals $(n - 4\nu)\phi_n^\nu \neq n \phi_n^\nu$ whenever $\nu \neq 0$ and $n$ is odd (`litQuasiN_wignerQuasiPoly`). Moreover, no linear operator $R$ on parameter-dependent polynomials can satisfy $[a, a^\dagger] = 1 + 2\nu R$ together with $R\phi_1^\nu = -\phi_1^\nu$ when $\nu \neq 0$.
- **Lean disproofs & adjusted formulation** (`Papers/arxiv-2407.12157/CoordinateRealizations.lean`):
  - Disproofs & witness (standard Lean axioms): `Papers.arxiv_2407_12157.erratum_quasiPoly_comm_false_of_odd`, `erratum_quasiPoly_comm_false`, `erratum_quasiPoly_num_false_of_odd`, `erratum_quasiPoly_num_false`, `erratum_quasiPoly_no_graded_R`, and `erratum_quasiPoly_witness` (valid for every $\nu \neq 0$, including the standing parameter range $\nu > -1/2$, e.g. $\nu = 1$).
  - Adjusted formulation: treating $\{\phi_n^\nu\}_{n \in \mathbb{N}}$ for fixed $\nu$ as an $\mathbb{R}$-basis `wignerQuasiPolyBasis ν` of $\mathbb{R}[X]$ and defining `wignerQuasiA ν`, `wignerQuasiAd ν`, `wignerQuasiN ν`, `wignerQuasiR ν` on that basis yields the full single-mode Wigner algebra `wignerQuasi_isSingleModeWigner` and `wignerQuasiAd_mul_wignerQuasiA` ($a^\dagger a = N + \nu(1 - R)$).

---

### 2. Odd-$2j$ Jordan–Schwinger Commutator Coefficient (`main.tex:445`, Subsection 4.1.1)

- **Source statement** (`main.tex:435, 445`):
  For odd $2j$, substituting $Q = 0$, $K = R_J$, and $P = 2j R_J$ into $[J_+, J_-] = 2J_0 + 2\nu P + 2\nu(2\nu + 1)K$ (`main.tex:374`), the paper writes
  $$[J_+, J_-] = 2 J_0 + 2\nu(2\nu + j + 1) R_J.$$
- **Note**:
  Substituting $P = 2j R_J$ and $K = R_J$ gives $2\nu(2j R_J) + 2\nu(2\nu + 1)R_J = 2\nu(2\nu + 2j + 1)R_J$, so the coefficient inside parentheses should be $2\nu + 2j + 1$ rather than $2\nu + j + 1$ (a missing factor of $2$ in front of $j$). The two expressions differ on the diagonal $(0,0)$ entry by $2\nu j \neq 0$ for every odd $2j$ and $\nu \neq 0$.
- **Lean disproofs & adjusted formulation** (`Papers/arxiv-2407.12157/JordanSchwinger.lean`):
  - Disproof & witness (standard Lean axioms): `Papers.arxiv_2407_12157.erratum_odd_slNu2_comm_false` (all odd `twoJ`, $\nu > -1/2$, $\nu \neq 0$) and `Papers.arxiv_2407_12157.erratum_odd_slNu2_comm_witness` (`twoJ = 1`, $\nu = 1$).
  - Adjusted formulation: `Papers.arxiv_2407_12157.spin_odd_comm_Jp_Jm` proves $[J_+, J_-] = 2 J_0 + 2\nu(2\nu + 2j + 1) R_J$.

---

### 3. Spin-$1$ ($j = 1$) Reflection Identity and Quadratic Algebra Claim (`main.tex:510, 514, 698`, Subsection 4.1.3 & Section 7)

- **Source statement** (`main.tex:510, 514, 698`, label `64` and Conclusion (b)):
  In the three-dimensional $j = 1$ matrix representation (`L_z^ν = diag(1, 0, -1)`), the paper writes $R_J = L_z^\nu$ (`main.tex:514`) and hence
  $$[L_+^\nu, L_-^\nu] = 2 L_z^\nu (1 + 2\nu L_z^\nu)$$
  (`main.tex:510`), describing the $j = 1$ case as "the quadratic algebra" (`main.tex:516, 698`).
- **Note**:
  Here $R_J = (-1)^{1 - L_z^\nu} = \operatorname{diag}(1, -1, 1) \neq \operatorname{diag}(1, 0, -1) = L_z^\nu$: the exact polynomial relation is $R_J = 2 (L_z^\nu)^2 - I$. Moreover, since $L_z^\nu R_J = \operatorname{diag}(1, 0, -1) = L_z^\nu$, the even-$2j$ commutator $2 L_z^\nu(I + 2\nu R_J)$ simplifies to the linear relation
  $$[L_+^\nu, L_-^\nu] = 2(1 + 2\nu) L_z^\nu,$$
  which differs from $2 L_z^\nu (1 + 2\nu L_z^\nu)$ at the $(2, 2)$ diagonal entry by $8\nu \neq 0$ whenever $\nu > -1/2$ and $\nu \neq 0$. Thus the $j = 1$ representation satisfies a rescaled linear $su(2)$ / $sl(2, R)$ commutator rather than the nonlinear quadratic relation (40)/(`64`).
- **Lean disproofs & adjusted formulation** (`Papers/arxiv-2407.12157/SpinExamples.lean`):
  - Disproofs & witness (standard Lean axioms): `Papers.arxiv_2407_12157.erratum_spin1_RJ_ne_Lz`, `Papers.arxiv_2407_12157.erratum_spin1_quad_false` (all $\nu > -1/2$, $\nu \neq 0$), and `Papers.arxiv_2407_12157.erratum_spin1_quad_witness` ($\nu = 1$).
  - Adjusted formulations: `Papers.arxiv_2407_12157.exOneRJ_eq` ($R_J = 2 J_0^2 - I$) and `Papers.arxiv_2407_12157.exOne_comm_Jp_Jm` ($[J_+, J_-] = 2(1 + 2\nu) J_0$).

---

### 4. Parity Sign in the Deformed Holstein–Primakoff Realization for Odd $2j$ (`main.tex:599, 603, 608–613`, Subsection 4.2)

- **Source statement** (`main.tex:599, 603, 608–613`):
  In mapping the two-mode Jordan–Schwinger generators to the single-mode Fock space ($N_1 = 2j - N$, $N_2 = N$), the paper sets $R_1 = R_2 = R = (-1)^N$ (`main.tex:599`), states $[J_+, J_-] = 2 J_0(1 + 2\nu R)$ (`main.tex:603`), and defines
  $$J_+ = \sqrt{\frac{(2j - N)(N + 1) + \nu(1 + 2j + R(-1 + 2j - 2N))}{N + 1 + \nu(1 + R)}}\ a, \qquad J_- = a^\dagger \sqrt{\cdots}$$
  (`main.tex:610–612`).
- **Note**:
  Because $N_1 = 2j - N$, one has $R_1 = (-1)^{2j - N} = (-1)^{2j} R$, so $R_1 = R_2$ holds only when $2j$ is even (`hpRadicand_eq_dunklGamma_of_even`, `hpDef_even_comm_Jp_Jm_trunc`). When $2j$ is odd, $R_1 = -R_2$, and on the top state $|2j\rangle$ the paper's radicand evaluates to $2\nu$ instead of $[0]_\nu = 0$ (`hpRadicand_odd_at_top`), while at $|2j + 1\rangle$ it evaluates to $-1$ (`hpRadicand_odd_at_top_succ`):
  1. For $\nu > 0$, $J_- |2j\rangle \neq 0$, breaking closure/truncation on the $(2j+1)$-dimensional subspace (`erratum_hp_odd_pos_no_trunc`).
  2. For $-1/2 < \nu < 0$, the radicand at $|2j\rangle$ is strictly negative (`erratum_hp_odd_neg_radicand`), and equation (`603`) fails on $|2j\rangle$ (`erratum_hp_odd_comm_false`).
  3. For all $\nu > -1/2$, equation (`603`) fails on $|2j + 1\rangle$ (`erratum_hp_odd_comm_succ_false`), and for all $\nu > -1/2$ with $\nu \neq 0$, `[J_+, J_-]` also fails the true odd-$2j$ `sl_\nu(2, R)` relation at $|2j\rangle$ (`erratum_hp_odd_slNu2_comm_false`).
- **Lean disproofs & adjusted formulation** (`Papers/arxiv-2407.12157/HolsteinPrimakoff.lean`):
  - Disproofs & witnesses (standard Lean axioms): `erratum_hp_odd_pos_no_trunc`, `erratum_hp_odd_neg_radicand`, `erratum_hp_odd_comm_false`, `erratum_hp_odd_comm_succ_false`, `erratum_hp_odd_slNu2_comm_false`, and `erratum_hp_odd_witnesses`.
  - Adjusted formulation: replacing $R$ with $(-1)^{2j} R$ turns the radicand into $[2j - N]_\nu = (2j - N) + \nu(1 - (-1)^{2j} R)$ (`dunklGamma_sub_eq_pow`), defining `hpRepairedJp` and `hpRepairedJm` which preserve `hpTruncSubspace twoJ` (`hpRepaired_preserves_trunc`), intertwine `spinJp`/`spinJm`, and realize `IsSlNu2` for every `twoJ : ℕ` (`hpRepaired_isSlNu2`).

---

### 5. Missing $i/2$ Factor in $[L_x, L_y]$ for $so_\nu(3)$ (`main.tex:627, 643, 653`, Section 6)

- **Source statement** (`main.tex:621, 627, 643, 653`):
  From $L_z = J_0$, $L_x = \frac{1}{2}(J_+ + J_-)$, and $L_y = \frac{i}{2}(J_- - J_+)$, the paper writes:
  - General $so_\nu(3)$ (`main.tex:627`): $[L_x, L_y] = 2 L_z + 2\nu P + 2\nu(2\nu + 1)K$.
  - Odd $2j$ (`main.tex:643`): $[L_x, L_y] = 2 L_z + 2\nu(2\nu + j + 1) R_L$.
  - Even $2j$ (`main.tex:653`): $[L_x, L_y] = 2 L_z (1 + 2\nu R_L)$.
- **Note**:
  Expanding $[L_x, L_y] = [\frac{1}{2}(J_+ + J_-), \frac{i}{2}(J_- - J_+)] = \frac{i}{2}[J_+, J_-]$ introduces a factor of $i/2$ on the right-hand side (and for odd $2j$, `main.tex:643` also inherits the missing factor of $2$ on $j$ from Note 2). Thus the true commutators are purely imaginary-Hermitian times $i$, whereas the paper's right-hand sides are real diagonal matrices and fail even at $\nu = 0$ (where the standard $so(3)$ relation is $[L_x, L_y] = i L_z$, not $2 L_z$).
- **Lean disproofs & adjusted formulation** (`Papers/arxiv-2407.12157/SoNu3.lean`):
  - Disproofs & witnesses (standard Lean axioms): `erratum_soNu3_comm_false` / `erratum_soNu3_comm_witness` (for all $1 \le 2j$ and $\nu > -1/2$, including $\nu = 0$), `erratum_odd_soNu3_comm_false` / `erratum_odd_soNu3_comm_witness` (all odd $2j$, $\nu > -1/2$), and `erratum_even_soNu3_comm_false` / `erratum_even_soNu3_comm_witness` (all even $2j \ge 2$, $\nu > -1/2$).
  - Adjusted formulations: `IsSoNu3` (`[L_x, L_y] = i(L_z + \nu P + \nu(2\nu+1)K)`), `isSlNu2_iff_isSoNu3`, `spin_odd_comm_Lx_Ly` (`i(L_z + \nu(2\nu + 2j + 1) R_L)`), and `spin_even_comm_Lx_Ly` (`i L_z(1 + 2\nu R_L)`).

## Source & Attribution

- **Title**: *Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum Optics and Quantum Communications Applications*
- **Author(s)**: W. S. Chung, H. Hassanabadi, L. M. Nieto, S. Zarrinkamar
- **Copyright**: Copyright © 2025 W. S. Chung, H. Hassanabadi, L. M. Nieto, S. Zarrinkamar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12157 (`arXiv:2407.12157v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, realizations, disproofs, and adjusted formulations are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_12157`, with zero `sorry`s, zero `megatheorem` axioms, and zero conjecture axioms.
- **Classification (Case 1 — repaired source discrepancies)**: Every sound definition, algebraic realization, representation, and example in Sections 2–7 of `arXiv:2407.12157v3` (`main.tex`) is faithfully formalized, and five local formula discrepancies in the preprint are refuted under standard Lean axioms and replaced with their sharp verified identities in [Formalization Notes](#formalization-notes). (The purely heuristic discussion and bibliography in Sections 1 and 7 outside Conclusions (a)–(c) contain no additional formalizable claims.)

## Canonical Shared Carriers

The formalization reuses shared carriers and API from `Mathlib`, `TauCeti`, and `PaperLib`:
- Deformed numbers $[n]_\nu$ and the Dunkl monomial operator: `Polynomial.dunklGamma`, `Polynomial.dunklOp`, `Polynomial.dunklOpLM` (`PaperLib.Analysis.OrthogonalPolynomials.DunklOperator`), and polynomial parity involution `Polynomial.compNegXAlgEquiv` (`PaperLib.Algebra.Polynomial.Parity`).
- Quasi-polynomial falling-factorial basis and Gamma identities: `descPochhammer` (`Mathlib.RingTheory.Polynomial.Pochhammer`) and `Real.Gamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`).
- Fock spaces: `Fock1 := ℕ →₀ ℂ` and `Fock2 := (ℕ × ℕ) →₀ ℂ` with explicit Hermitian pairings `fockInner` / `fock2Inner` and bundled `InnerProductSpace.Core` structures.
- Lie triples and Pauli matrices: `IsSl2Triple` (`Mathlib.Algebra.Lie.Sl2`) and `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`).

## Module Map

| Module | Source Section(s) | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2407.12157.lean`](Papers/arxiv_2407_12157/) | All | Top-level barrel module re-exporting all eight submodules |
| [`DeformedNumbers.lean`](Papers/arxiv_2407_12157/DeformedNumbers.lean) | Sec. 2 (eqs. `5`–`10`) | `[n]_ν` on `ℕ` (`dunklGamma`) & `ℤ` (`dunklNumZ`), shift identities, 4-case parity commutator split |
| [`SingleModeWigner.lean`](Papers/arxiv_2407_12157/SingleModeWigner.lean) | Sec. 2 (eqs. `1`–`4`) | `IsSingleModeWigner`, single-mode `Fock1` operators `fockA`, `fockAd`, `fockN`, `fockR`, Hermiticity & adjointness |
| [`CoordinateRealizations.lean`](Papers/arxiv_2407_12157/CoordinateRealizations.lean) | Sec. 2, 2.1, 2.2 | Ordinary boson & Wigner monomial and quasi-polynomial realizations on `ℝ[X]`, Note 1 disproofs (`erratum_quasiPoly_witness`) & `wignerQuasiPolyBasis` repair |
| [`TwoModeWigner.lean`](Papers/arxiv_2407_12157/TwoModeWigner.lean) | Sec. 3 | `IsTwoModeWigner`, `HasTwoModeNumberRelation`, `Fock2` realization `fock2A₁..fock2R₂`, Hermiticity & adjointness |
| [`JordanSchwinger.lean`](Papers/arxiv_2407_12157/JordanSchwinger.lean) | Sec. 4.1, 4.1.1, 4.1.2 | `IsSlNu2`, `IsSl2Triple` at `ν = 0`, Jordan–Schwinger construction on `Fock2` & `Fin (twoJ + 1)` spin matrices, odd/even `2j` reductions, Note 2 |
| [`SpinExamples.lean`](Papers/arxiv_2407_12157/SpinExamples.lean) | Sec. 4.1.3, Sec. 7 (a)–(c) | Explicit `j = 1/2, 1, 3/2, 2` matrix examples, Pauli & `IsSl2Triple` at `j = 1/2`, Note 3 (`j = 1`), non-polynomiality at `j = 3/2, 2` and all `twoJ ≥ 3` (`spin_not_quadratic_in_J0_of_ge`, `spin_not_poly_in_J0_of_ge`) |
| [`HolsteinPrimakoff.lean`](Papers/arxiv_2407_12157/HolsteinPrimakoff.lean) | Sec. 4.2 | Ordinary & deformed HP realizations on `Fock1`, intertwining on `hpTruncSubspace`, Note 4 odd-`2j` disproofs & `(-1)^{2j} R` repair |
| [`SoNu3.lean`](Papers/arxiv_2407_12157/SoNu3.lean) | Sec. 6 | Invertible basis change `soToSu`/`suToSo`, `IsSoNu3 ↔ IsSlNu2`, Hermitian `Fock2` & spin matrix realizations, odd/even `2j`, Note 5 |

## Formalization Context

See [Formalization Notes](#formalization-notes) for full details, exact `main.tex` line citations, counterexample theorems, and adjusted formulations for all five items:
1. **Subsection 2.2 (`Z_2`-graded quasi-polynomials)**: literal parameter-reflecting shift operators give `[a, a†] F(ν) = (1 + 2ν) F(ν)` rather than `(1 + 2ν R)` and fail `N = a†a - ν + ν R` on odd `n` (`erratum_quasiPoly_witness` in `CoordinateRealizations.lean`); repaired via `ℝ`-linear operators on `wignerQuasiPolyBasis ν`.
2. **Subsection 4.1.1 (odd `2j` commutator)**: `2ν(2ν + j + 1) R_J` is missing a factor of `2` on `j`; the sharp coefficient is `2ν(2ν + 2j + 1) R_J` (`JordanSchwinger.lean`).
3. **Subsection 4.1.3 & Conclusion (b) (`j = 1`)**: `R_J ≠ L_z^ν` (actually `R_J = 2 J_0^2 - I`) and `[L_+^ν, L_-^ν] = 2(1 + 2ν) L_z^ν` is linear rather than the claimed quadratic algebra `2 L_z^ν(1 + 2ν L_z^ν)` (`SpinExamples.lean`).
4. **Subsection 4.2 (odd-`2j` Holstein–Primakoff)**: `R_1 = R_2` holds for even `2j` but fails for odd `2j` (`R_1 = (-1)^{2j} R_2`), breaking truncation (`ν > 0`), radicand positivity (`-1/2 < ν < 0`), and the commutator relation; repaired using `(-1)^{2j} R` (`HolsteinPrimakoff.lean`).
5. **Section 6 (`so_ν(3)` commutators)**: all three `[L_x, L_y]` commutator formulas omit the `i / 2` factor from `[L_x, L_y] = (i / 2)[J_+, J_-]` (and the odd-`2j` formula also carries Note 2); repaired to `i(L_z + ...)` (`SoNu3.lean`).

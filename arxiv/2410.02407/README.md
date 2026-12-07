# Formalization of `arXiv:2410.02407v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Frederik Uy and Dorian A. Gangloff,
*Qudit-based quantum error-correcting codes from irreducible representations of $\mathrm{SU}(d)$*
(`arXiv:2410.02407v1`, compiled sources `ms.tex` and `supplement.tex`), under standard Lean axioms.

## Formalization Notes

This document records compiled statement discrepancies observed when formalizing Robert Frederik Uy
and Dorian A. Gangloff, *Qudit-based quantum error-correcting codes from irreducible representations
of $\mathrm{SU}(d)$* (`arXiv:2410.02407v1`, compiled sources `ms.tex` and `supplement.tex`). Every
entry below is backed by a compiling public disproof theorem verified in Lean 4 strictly under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Heisenberg–Weyl Representation Exponent Order (`ms.tex:172–181`, Eq. `(5)`, `arXiv:2410.02407v1`)

- **Statement in source**: Section II.B (`ms.tex:172–181`, Eq. `(5)`) defines $\boldsymbol{\rho}_z
  \colon \mathrm{HW}(d) \to \mathrm{GL}(\mathbf{C}^d)$ as a group homomorphism mapping
  $$\begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix} \mapsto
  \zeta_d^{cz} \mathsf{X}_d^a \mathsf{Z}_d^{bz}.$$
- **Note**: With upper-triangular multiplication
  $\begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}
  \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix} =
  \begin{pmatrix} 1 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}$ and the commutation relation
  $\mathsf{Z}_d \mathsf{X}_d = \zeta_d \mathsf{X}_d \mathsf{Z}_d$, the literal formula gives
  $\mathsf{X}_d \cdot \mathsf{Z}_d^z$ on the product of generators rather than
  $\zeta_d^z \mathsf{X}_d \mathsf{Z}_d^z$, so it fails multiplicativity for every $d \ge 2$ and
  $z \in \mathbf{Z}_d^\times$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2410_02407.literalHWMap_not_multiplicative`
  (`Papers/arxiv_2410_02407/BranchingRules.lean`).
- **Resolution**: Swapping the operator exponents to $\zeta_d^{cz} \mathsf{X}_d^b \mathsf{Z}_d^{az}$
  (`hwMatrix` and `hwRep` in `Defs.lean`) yields a genuine injective irreducible representation with
  the exact character formula in Eq. `(8)` (`ms.tex:188–197`) (`hwRep_injective`, `hwRep_character`,
  `hwRep_isIrreducible`).

---

### 2. Missing Condition `(C5)` in Theorem 5 (`ms.tex:331–340`, `supplement.tex:260–269, 334–345`, `arXiv:2410.02407v1`)

- **Statement in source**: Theorem 5 states that any covariant code satisfying `(C1)`–`(C4)`
  satisfies all Knill–Laflamme conditions `KL1`–`KL7`.
- **Note**: In the proof of `KL5` (`supplement.tex:336–343`), the equivalence
  $\bra{\overline{k}} \mathsf{\tilde{D}}_d^{(\ell')} \ket{\overline{j'}} = 0 \iff k = j'$ does not
  hold: `opZ_eigenspace_orthogonal` forces off-diagonal orthogonality ($k \neq j'$), while
  diagonal expectation values $\bra{\overline{j'}} \mathsf{\tilde{D}}_d^{(\ell')} \ket{\overline{j'}}$
  need not vanish (and `(C3)` only equates diagonal phase expectations). Moreover, $\tilde{\Lambda}'$
  does not preserve the $\zeta_d^{j'}$-eigenspace, so cross-terms with $k \neq j'$ can be nonzero.
  At $d = 3$, $N = 16$, a 6-weight-vector covariant code supported on `(13,0,3)`, `(0,2,14)`,
  `(7,0,9)`, `(0,8,8)`, `(3,8,5)`, and `(5,10,1)` satisfies `(C1)`–`(C4)` while yielding
  $\bra{\overline{0}} \mathsf{\tilde{S}}_3^{(0,2)} \mathsf{\tilde{D}}_3^{(0)} \ket{\overline{1}} \neq 0$,
  violating `KL5` and `IsQECC`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2410_02407.theorem5CounterexampleCode_condC5_false`,
  `theorem5CounterexampleCode_not_isQECC`, and `literal_theorem5_counterexample`
  (`Papers/arxiv_2410_02407/Theorem5Counterexample.lean`).
- **Resolution**: Adding condition `(C5)` (`CondC5` in `Defs.lean`: off-diagonal vanishing of
  $\bra{\overline{i}} \tilde{\Gamma}_d^{(p,q)} \mathsf{\tilde{D}}_d^{(\ell)} \ket{\overline{j}}$
  for $i \neq j$) makes Theorem 5 valid (`reduced_kl_conditions` in `KnillLaflamme.lean`, and
  generalized to arbitrary coprime `Nat.Coprime N d` in `reduced_kl_conditions_of_coprime` in
  `SDPICodes.lean`). Every sparse code satisfies `(C5)` automatically (`sparse_condC5` in
  `SparseAndDPI.lean`), so Corollary 9 and Theorem 10 are unaffected.

---

### 3. Coordinate Swap in Lemma S3(iii) (`supplement.tex:411–421`, Eq. `(S72)`, `arXiv:2410.02407v1`)

- **Statement in source**: Lemma S3(iii) (`supplement.tex:411–421`, Eq. `(S72)`) states that when
  $p = r$ and $q \neq s$, $\tilde{\Gamma}_d^{(p,q)} \tilde{\Upsilon}_d^{(r,s)} \ket{S_{\mathbf{u}}}$
  lies in the span of four shifted symmetric basis vectors with $a_p = u_p + 1, a_q = u_q - 2,
  a_s = u_s + 1$, $b_p = u_p + 1, b_q = u_q, b_s = u_s - 1$, $c_p = u_p - 1, c_q = u_q,
  c_s = u_s + 1$, and $d_p = u_p - 1, d_q = u_q + 2, d_s = u_s - 1$.
- **Note**: Because the shared index is $p = r$ (not $q$), applying two flips on $(p, q)$
  and $(p, s)$ shifts coordinate $p$ by $\pm 2$ or $0$ and shifts $q, s$ by $\pm 1$, rather than
  shifting $q$ by $\pm 2$. At $d = 3$, $N = 4$ (odd $d \ge 3$, $N \equiv 1 \pmod 3$),
  $\mathbf{u} = (2, 1, 1) \in \mathcal{U}_{3,4,0}$, and $(p, q) = (0, 1)$, $(r, s) = (0, 2)$, the
  vector $\mathsf{\tilde{S}}_3^{(0,1)} \mathsf{\tilde{S}}_3^{(0,2)} \ket{S_{\mathbf{u}}}$ has
  coefficient `12 ≠ 0` on $(4, 0, 0)$ (where $v_0 = u_0 + 2 = 4$), whereas every literal candidate
  in `supplement.tex:417–420` has $v_0 \in \{u_0 + 1, u_0 - 1\} = \{3, 1\}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2410_02407.literal_lemmaS3_case3_counterexample`
  (`Papers/arxiv_2410_02407/SparseAndDPI.lean`).
- **Resolution**: `flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets` and
  `mem_doubleStepTargets_eq_left_iff` (`Papers/arxiv_2410_02407/SparseAndDPI.lean`) prove the exact
  4-vector shifted-basis span for all index configurations (disjoint pairs in
  `mem_doubleStepTargets_disjoint_iff`, shared $q = s$ in `mem_doubleStepTargets_eq_right_iff`,
  repaired shared $p = r$ in `mem_doubleStepTargets_eq_left_iff`, and crossing pairs $q = r$ /
  $p = s$). Theorem 6 is unaffected.

---

### 4. Code-Image vs. `|0̄⟩` Membership in `DSym^N(ℂ^d)` (`ms.tex:402–411`, Eqs. `(38)`–`(39)`, `arXiv:2410.02407v1`)

- **Statement in source**: Section IV.B (`ms.tex:402–411`) defines a doubly permutation-invariant
  (DPI) code as one mapping into $\mathcal{H}_P = \mathrm{DSym}^N(\mathbf{C}^d)$ (Eq. `(38)`) and
  states that this is equivalent to $\ket{\overline{0}} = \sum_{\mathbf{w} \in f(\mathcal{W}_{d,N}
  /\hat{\mathcal{R}})} \alpha_{\mathbf{w}} \ket{\ket{S_{\mathbf{w}}}}$ (Eq. `(39)`).
- **Note**: The subspace $\mathrm{DSym}^N(\mathbf{C}^d)$ fixes coordinate $0$ under
  $S_{d-1}$-permutations of $\{1, \dots, d - 1\}$ and is not invariant under the cyclic logical
  shift $\overline{\mathsf{X}}_d$. Consequently, a covariant code with
  $\ket{\overline{0}} \in \mathrm{DSym}^N(\mathbf{C}^d)$ does not map all logical basis states into
  $\mathrm{DSym}^N(\mathbf{C}^d)$: at $d = 3$, $N = 4$ (odd $d \ge 3$, $N \equiv 1 \pmod 3$), the
  covariant DPI code generated by $\ket{\overline{0}} = \ket{S_{(4,0,0)}}$ satisfies
  $\ket{\overline{0}} \in \mathrm{DSym}^4(\mathbf{C}^3)$, yet
  $\ket{\overline{1}} = \ket{S_{(0,4,0)}} \notin \mathrm{DSym}^4(\mathbf{C}^3)$ since swapping
  coordinates $1$ and $2$ sends $(0, 4, 0)$ to $(0, 0, 4)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2410_02407.exists_dpi_codeWord_one_not_mem_dsymSpace`
  (`Papers/arxiv_2410_02407/SparseAndDPI.lean`).
- **Resolution**: `IsDPI` (`Defs.lean`), `isDPI_iff_codeWord_zero_mem_dsymSpace`, and
  `isDPI_iff_exists_coeff` (`SparseAndDPI.lean`) formalize the Eq. `(39)` condition
  $\ket{\overline{0}} \in \mathrm{DSym}^N(\mathbf{C}^d)$, which is the definition actually used
  throughout Theorems 7, 8, and 10, Corollary 9, and all concrete examples.

---

### 5. Missing `(QF1)` Hypothesis for Mixed Pairs in Theorem 8 (`ms.tex:430–436`, `supplement.tex:574–658`, `arXiv:2410.02407v1`)

- **Statement in source**: Theorem 8 states that every SDPI code satisfying `(QF3)` satisfies
  `(C2)` for $(p,q) = (r,s)$ and all $\Gamma, \Upsilon \in \{\mathsf{S}, \mathsf{A}\}$.
- **Note**: While `(QF3)` suffices for same-kind pairs $\Gamma = \Upsilon$
  (`sdpi_condC2Pair_same_kind`), the mixed-kind diagonal matrix element
  $\bra{\overline{k}} \mathsf{\tilde{S}}_d^{(p,q)} \mathsf{\tilde{A}}_d^{(p,q)} \ket{\overline{k}}$
  evaluates to $i \cdot \mathbb{E}[u_{p-k} - u_{q-k}]$, which depends on equality of first moments
  across coordinates—a property provided by `(QF1)` rather than `(QF3)`. At $d = 3$, $N = 10$, the
  2-orbit SDPI code supported on $(10,0,0)$ (weight `11/13`) and $(0,5,5)$ (weight `2/13`) satisfies
  `IsQuditCode`, `IsSDPI`, and `QF3`, while failing `CondC2Pair C .sym .antisym 0 1 0 1`
  (`100i/13 ≠ 0` at `k = 0` vs `0` at `k = 2`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2410_02407.literal_theorem8_counterexample`
  (`Papers/arxiv_2410_02407/SDPICodes.lean`).
- **Resolution**: Theorem 8 is proved as stated for $\Gamma = \Upsilon$
  (`sdpi_condC2Pair_same_kind`) and proved for all $\Gamma, \Upsilon$ under the additional `(QF1)`
  hypothesis (`sdpi_condC2Pair_eq_pair`, `sdpi_condC2`). Since Corollary 9 (`ms.tex:444–447`)
  already assumes `(QF1)`–`(QF3)`, Corollary 9 (`sdpi_qecc_of_qf`) holds verbatim.

---

### 6. Coefficient Formula Eq. `(53)` and Eqs. `(S137)`–`(S139)` Display Typos in Theorem 10 (`ms.tex:528`, `supplement.tex:673, 680–682`, `arXiv:2410.02407v1`)

- **Statement in source**: Theorem 10 (`ms.tex:528`, Eq. `(53)`; `supplement.tex:673`, Eq. `(S136)`)
  writes
  $$\alpha_{\mathbf{c}} = \sqrt{\binom{(d-1)^2}{\mathbf{c}}^{-1}
  \left(1 - \alpha_{\mathbf{a}}^2 + \frac{1-d}{d^2+d}\alpha_{\mathbf{b}}^2\right)},$$
  and `supplement.tex:680–682` writes the system Eqs. `(S137)`–`(S139)` without the multinomial
  norms $\langle S_{\mathbf{b}} | S_{\mathbf{b}} \rangle$ and
  $\langle S_{\mathbf{c}} | S_{\mathbf{c}} \rangle$ and with `+(d-1)` instead of `+(d-1)²` on the
  `‖α_c‖²` term of Eq. `(S138)` (`supplement.tex:681`).
- **Note**: By orbit normalization
  $\alpha_{\mathbf{a}}^2 + (d - 1)\binom{(d-1)^2}{\mathbf{b}} \alpha_{\mathbf{b}}^2 +
  \binom{(d-1)^2}{\mathbf{c}} \alpha_{\mathbf{c}}^2 = 1$, the term subtracted from
  $1 - \alpha_{\mathbf{a}}^2$ should be $(d - 1)\binom{(d-1)^2}{\mathbf{b}} \alpha_{\mathbf{b}}^2$
  rather than $\frac{d - 1}{d^2 + d} \alpha_{\mathbf{b}}^2$. For every $d \ge 5$, the literal
  expression in Eq. `(53)` (`ms.tex:528`) produces a state vector of squared norm strictly greater
  than `1`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2410_02407.one_lt_norm_literalGeneralKetZero_sq` (all $d \ge 5$),
  `literalGeneralKetZero_norm_ne_one`, and `literal_eq528_not_normalized` (at $d = 5$)
  (`Papers/arxiv_2410_02407/GeneralQECC.lean`).
- **Resolution**: Replacing Eq. `(53)` (`ms.tex:528`) with
  $$\alpha_{\mathbf{c}} = \sqrt{\binom{(d-1)^2}{\mathbf{c}}^{-1}
  \left(1 - \alpha_{\mathbf{a}}^2 - (d-1)\binom{(d-1)^2}{\mathbf{b}}\alpha_{\mathbf{b}}^2\right)}
  = \sqrt{\binom{(d-1)^2}{\mathbf{c}}^{-1}\frac{d^2 - 1}{2d^2}}$$
  (`generalCoeffC` in `GeneralQECC.lean`) restores exact unit normalization (`generalKetZero_norm`),
  matches the concrete codes $\mathcal{C}_2$ and $\mathcal{C}_3$ in Eqs. `(48)`–`(49)`
  (`ms.tex:504–514`) verbatim (`ConcreteQECCs.lean`), and satisfies `IsSDPI`, `(QF1)`–`(QF3)`, and
  `IsQECC` for all odd $d \ge 5$ (`generalQECC_isQECC`, `general_sdpi_qecc_exists`).

---

### 7. Non-Sparsity and Non-QECC Behavior of Concrete Examples $\mathcal{C}_1$ and $\mathcal{C}_4$ (`ms.tex:483–501, 545–550`, Eqs. `(41)` and `(55)`, `arXiv:2410.02407v1`)

- **Statement in source**:
  - Section V.A (`ms.tex:483–501`, Eq. `(41)`) presents
    $\mathcal{C}_1 \colon \mathbf{C}^3 \to \mathrm{DSym}^{13}(\mathbf{C}^3)$, supported on the
    orbits of `(13,0,0)`, `(4,0,9)`, and `(3,5,5)`, as an error-correcting SDPI qutrit code.
  - Section V.C (`ms.tex:545–550`, Eq. `(55)`) presents
    $\mathcal{C}_4 \colon \mathbf{C}^7 \to \mathrm{DSym}^{20}(\mathbf{C}^7)$ (with $\eta = 6$),
    supported on the orbits of `(20,0,0,0,0,0,0)`, `(6,14,0,0,0,0,0)`, and `(2,3,3,3,3,3,3)`, as an
    error-correcting SDPI code.
- **Note**:
  - For $\mathcal{C}_1$, `codeC1` satisfies `IsQuditCode`, `IsDPI`, `(QF1)`–`(QF3)`, `(C3)`, and
    `(C4)`. However, `(3,5,5)` and its cyclic shift `(5,3,5)` have $\ell^1$-distance `4 ≤ 4`, so
    $\mathcal{C}_1$ is not sparse (`IsSparse` requires `> 4`) and fails `(C2)` and `IsQECC`:
    $\bra{\overline{0}} (\mathsf{\tilde{S}}_3^{(0,1)})^2 \ket{\overline{1}} = 104/9 \neq 0$.
  - For $\mathcal{C}_4$, `codeC4` satisfies `IsQuditCode`, the $\eta = 6$ phase eigenrelation
    `Z̄_7 |k̄⟩ = ζ_7^{6k} |k̄⟩`, `IsDPI`, `(QF1)`–`(QF3)`, `(C3)`, and `(C4)`. However,
    `(2,3,3,3,3,3,3)` and its cyclic shift `(3,2,3,3,3,3,3)` have $\ell^1$-distance `2 ≤ 4`, so
    $\mathcal{C}_4$ is not sparse and fails `(C1)` and `IsQECC`:
    $\bra{\overline{0}} \mathsf{\tilde{S}}_7^{(0,1)} \ket{\overline{1}} = 120/49 \neq 0$.
- **Lean 4 counterexample and formalization**: `codeC1_not_isSparse`, `codeC1_not_isSDPI`, `codeC1_inner_opS01_sq_0_1`,
  `codeC1_not_condC2`, `codeC1_not_isQECC`, and `codeC4_not_isSparse`, `codeC4_not_isSDPI`,
  `codeC4_inner_opS01_0_1`, `codeC4_not_condC1`, `codeC4_not_isQECC`
  (`Papers/arxiv_2410_02407/NonSparseExamples.lean`).
- **Resolution**: Both concrete codes are faithfully constructed and verified for their valid
  properties (`IsQuditCode`, `IsDPI`, `(QF1)`–`(QF3)`, `(C3)`, `(C4)`), while their non-sparsity
  and failure of Knill–Laflamme error correction are documented explicitly. Neither $\mathcal{C}_1$
  nor $\mathcal{C}_4$ is used in any downstream theorem; in particular, the valid concrete codes
  $\mathcal{C}_2$ (`d = 5, N = 16`) and $\mathcal{C}_3$ (`d = 7, N = 36`) and the general infinite
  family `generalQECC` (Theorem 10) satisfy `IsSDPI` and `IsQECC`.

## Source & Attribution

- **Title**: *Qudit-based quantum error-correcting codes from irreducible representations of SU(d)*
- **Author(s)**: Robert Frederik Uy, Dorian A. Gangloff
- **Copyright**: Copyright © 2024 Robert Frederik Uy, Dorian A. Gangloff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02407 (`arXiv:2410.02407v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

Every compiled mathematical definition, construction, lemma, theorem, corollary, and concrete code
example (`C₁`, `C₂`, `C₃`, `C₄`) in `ms.tex` and `supplement.tex` is formalized in
`namespace Papers.arxiv_2410_02407` without `sorry`.

- **All general representation-theoretic and QECC theorems hold**: Lemma 1, Theorem 2, Corollary 3,
  Lemma 4, Lemma S1, Lemma S2, amended Theorem 5, amended Lemma S3, Theorem 6, Theorem 7,
  amended Theorem 8, Corollary 9, necessary condition Eq. `(40)` (`ms.tex:473–476`), repaired
  Theorem 10 (for all odd $d \ge 5$, encoding into $(d-1)^2$ physical qudits), Section V.C
  generalizations for arbitrary units $\eta \in \mathbf{Z}_d^\times$, and the concrete codes
  $\mathcal{C}_2$ ($d = 5, N = 16$) and $\mathcal{C}_3$ ($d = 7, N = 36$).
- **Statement discrepancies resolved and concrete non-QECC examples refuted** (zero results omitted;
  all disproofs and repairs proved under standard Lean axioms — see `## Formalization Notes` for details):
  1. `ms.tex:172–181` (Eq. `(5)`): `literalHWMap_not_multiplicative` provides a counterexample to the literal exponent
     order in Eq. `(5)` (`ms.tex:180`); `hwMatrix` / `hwRep` swaps $a$ and $b$.
  2. `ms.tex:331–340` (Theorem 5): `literal_theorem5_counterexample` refutes literal Theorem 5
     without `(C5)` at $d = 3, N = 16$; `reduced_kl_conditions` proves Theorem 5 with `(C1)`–`(C5)`.
  3. `supplement.tex:411–421` (Lemma S3(iii), Eq. `(S72)`): `literal_lemmaS3_case3_counterexample`
     refutes the swapped `p ↔ q` coordinate list at $d = 3, N = 4$;
     `flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets` and `mem_doubleStepTargets_eq_left_iff`
     prove the exact 4-vector shifted-basis span.
  4. `ms.tex:402–411` (Eqs. `(38)`–`(39)`): `exists_dpi_codeWord_one_not_mem_dsymSpace` shows at
     $d = 3, N = 4$ that `opX` does not preserve `DSym^N(ℂ^d)`, so Eq. `(39)` characterizes
     `|0̄⟩ ∈ DSym^N(ℂ^d)` rather than `range C ⊆ DSym^N(ℂ^d)`.
  5. `ms.tex:430–436` (Theorem 8): `literal_theorem8_counterexample` refutes literal Theorem 8
     without `(QF1)` on mixed `(S, A)` pairs at $d = 3, N = 10$; `sdpi_condC2Pair_same_kind` proves
     the $\Gamma = \Upsilon$ case as stated, and `sdpi_condC2Pair_eq_pair` proves all
     $(\Gamma, \Upsilon)$ pairs with `(QF1)`.
  6. `ms.tex:528` (Theorem 10, Eq. `(53)`): `one_lt_norm_literalGeneralKetZero_sq` and
     `literal_eq528_not_normalized` refute unit normalization of the literal `α_c` formula in
     Eq. `(53)` (`ms.tex:528`) for all $d \ge 5$; `generalCoeffC` repairs it and yields
     `generalQECC_isQECC`.
  7. `ms.tex:483–501, 545–550` (Eqs. `(41)` and `(55)`): `codeC1` ($d = 3, N = 13$) and `codeC4`
     ($d = 7, N = 20, \eta = 6$) are proved to satisfy `IsQuditCode`, `IsDPI`, `(QF1)`–`(QF3)`,
     `(C3)`, and `(C4)`, while `codeC1_not_isSparse` / `codeC1_not_isQECC` and
     `codeC4_not_isSparse` / `codeC4_not_isQECC` prove that neither example is sparse or
     error-correcting.
- **Non-formalized expository material**: Section I background prose (Eastin–Knill motivation at
  `ms.tex:154`, highest-weight theorem mention at `ms.tex:138`), schematic diagram `myfig.pdf`
  (`ms.tex:117–121`, depicting logical-to-physical qudit tensor embedding), and Section VI
  future-work prose (`ms.tex:555–562`: Clifford-group gates, minimum-$N$ search, and experimental
  spin platforms).

## Canonical Upstream Reuse

- Logical and physical Hilbert spaces: `EuclideanSpace ℂ (ZMod d)` and
  `EuclideanSpace ℂ (Fin N → ZMod d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- Heisenberg–Weyl group and qudit Pauli matrices: `TauCeti.HeisenbergGroup (ZMod d)`
  (`TauCeti.GroupTheory.SpecificGroups.Heisenberg`), `Matrix.quditShift`, `Matrix.quditPhase`,
  `Matrix.weylHeisenberg`, and `WeylHeisenberg.rootOfUnity`
  (`PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg`).
- Special unitary group, representations, characters, and multinomials:
  `Matrix.specialUnitaryGroup` (`Mathlib.LinearAlgebra.UnitaryGroup`), `Representation`,
  `Representation.character` (`Mathlib.RepresentationTheory.Character`), `Representation.pi`
  (`TauCeti.RepresentationTheory.Pi`), and `Nat.multinomial` (`Mathlib.Data.Nat.Choose.Multinomial`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_02407.lean` | Umbrella export for all paper modules |
| `Papers/arxiv_2410_02407/Defs.lean` | Hilbert spaces, `symSpace`, `WeightVec`, `symBasisVec`, `symSUdRep`, `hwRep`, `opS`/`opA`/`opD`, `IsQuditCode`, `IsQECC`, `(C1)`–`(C5)`, `IsSparse`, `IsDPI`, `IsSDPI`, `(QF1)`–`(QF3)` |
| `Papers/arxiv_2410_02407/BranchingRules.lean` | Even-$d$ `det Z_d = -1`, Eq. `(5)` (`ms.tex:180`) disproof, `hwToSU`, `hwRep` irreducibility/characters, Lemma 1, Theorem 2, Corollary 3 |
| `Papers/arxiv_2410_02407/KnillLaflamme.lean` | `mkCodeFromZero`, `codeWord_eq_of_zero_eq`, Lemmas S1, S2, and 4, amended Theorem 5 (`reduced_kl_conditions`) |
| `Papers/arxiv_2410_02407/SupportToolkit.lean` | `l1Dist` metric properties, `symUnitVec` error matrix elements, code-support expectation formulas |
| `Papers/arxiv_2410_02407/Theorem5Counterexample.lean` | Explicit $d = 3, N = 16$ counterexample refuting literal Theorem 5 without `(C5)` |
| `Papers/arxiv_2410_02407/SparseAndDPI.lean` | Explicit 4-vector Lemma S3 (and Eq. `(S72)` disproof), Theorem 6, DPI equivalence (and Eq. `(38)` `DSym^N` range disproof), Theorem 7 (`dpi_condC3_condC4`) |
| `Papers/arxiv_2410_02407/SDPICodes.lean` | Theorem 8 (same-kind and repaired with `(QF1)`), $d = 3, N = 10$ counterexample, Corollary 9, `(QF1)` necessary condition Eq. `(40)`, Section V.C unit generalizations |
| `Papers/arxiv_2410_02407/GeneralQECC.lean` | Theorem 10 (`generalQECC`, `generalQECC_isQECC` for odd $d \ge 5$, $N = (d-1)^2$) and disproof of literal Eq. `(53)` (`ms.tex:528`) |
| `Papers/arxiv_2410_02407/NonSparseExamples.lean` | Concrete codes `C₁` ($d = 3, N = 13$) and `C₄` ($d = 7, N = 20, \eta = 6$): DPI and `(QF1)`–`(QF3)` proofs, sparsity and `IsQECC` disproofs |
| `Papers/arxiv_2410_02407/ConcreteQECCs.lean` | Valid concrete SDPI QECCs `C₂` ($d = 5, N = 16$) and `C₃` ($d = 7, N = 36$) |
| `## Formalization Notes` | Detailed mathematical notes on all verified source discrepancies and counterexamples |

## Source Correspondence

| Source item | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| `ms.tex:126–152` ($\mathcal{H}_L$, $\mathrm{Sym}^N(\mathbf{C}^d)$, $\ket{S_{\mathbf{u}}}$, $\boldsymbol{\pi}_{d;N}$) | `QuditSpace`, `MultiQuditSpace`, `symSpace`, `WeightVec`, `symBasisVec`, `symBasis`, `finrank_symSpace`, `symSUdRep` | `Defs.lean` |
| `ms.tex:160–199` ($\mathrm{HW}(d)$, $\boldsymbol{\rho}_z$, Eqs. `(5)` and `(8)`, even $d$) | `hwMatrix`, `hwRep`, `hwRep_injective`, `hwRep_character`, `hwRep_isIrreducible`, `det_quditPhase_of_even`, `literalHWMap_not_multiplicative` | Eq. `(5)` (`ms.tex:180`) exponents repaired (`## Formalization Notes` §1) |
| `ms.tex:205–215` (Valid code space, `IsQuditCode`) | `hwToSU`, `symSUdRep_comp_hwToSU`, `IsQuditCode`, `opX_pow_codeWord`, `opZ_codeWord` | `Defs.lean`, `BranchingRules.lean`, `KnillLaflamme.lean` |
| `ms.tex:228–235` (Lemma 1) | `symHWRep_character_center`, `symSUdRep_character_center` | `BranchingRules.lean` |
| `ms.tex:248–255` (Theorem 2) | `branching_multiplicity`, `branching_intertwining_finrank`, `symHWRepEquivPi`, `symHWRep_equiv_directSum`, `symHWRep_equiv_directSum_of_coprime` | `BranchingRules.lean` |
| `ms.tex:273–282` (Corollary 3 & $\mathrm{Sym}^N$ equivalence) | `finrank_intertwining_hwRep_one_pos`, `exists_valid_code_of_mod_one`, `symHWRep_equiv_directSum` | `BranchingRules.lean` |
| `ms.tex:284–288` (Code determined by $\ket{\overline{0}}$) | `codeWord_eq_of_zero_eq`, `mkCodeFromZero`, `mkCodeFromZero_isQuditCode` | `KnillLaflamme.lean` |
| `ms.tex:290–311` (Knill–Laflamme, $\mathfrak{su}(d)$ basis) | `IsQECC`, `matS`, `matA`, `matD`, `opS`, `opA`, `opD`, `errorBasis` | `Defs.lean` |
| `ms.tex:314–324` (Lemma 4) | `hw_sym_opS`, `hw_sym_opA`, `hw_sym_opD`, `hw_sym_opZ_opS` | `KnillLaflamme.lean` |
| `supplement.tex:176–239` (Lemmas S1 & S2) | `opZ_eigenspace_orthogonal`, `opD_symBasisVec`, `opS_symBasisVec`, `opA_symBasisVec` | `KnillLaflamme.lean` |
| `ms.tex:331–340` (Theorem 5) | `reduced_kl_conditions`, `literal_theorem5_counterexample` | Repaired with `CondC5`; counterexample at $d = 3, N = 16$ (`## Formalization Notes` §2) |
| `ms.tex:353–364` ($\mathcal{U}_{d,N,\nu}$, sparsity) | `Uset`, `l1Dist`, `symSupport`, `IsSparse` | `Defs.lean` (uses `Uset d N 0` with diagonal guard `u ≠ v ∨ δ ≠ 0`) |
| `supplement.tex:384–423` (Lemma S3, Eqs. `(S70)`–`(S72)`) | `stepDelta`, `doubleStepTargets`, `flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets`, `mem_doubleStepTargets_disjoint_iff`, `mem_doubleStepTargets_eq_right_iff`, `mem_doubleStepTargets_eq_left_iff`, `literal_lemmaS3_case3_counterexample`, `flipOp_flipOp_symBasisVec_mem_span`, `l1Dist_eq_two_or_four_of_inner_flipOp_ne_zero` | Eq. `(S72)` repaired (`## Formalization Notes` §3) |
| `ms.tex:367–369` (Theorem 6) | `sparse_condC1`, `sparse_condC2Pair_ne`, `sparse_condC5`, `sparse_condC1_condC2_ne_condC5` | `SparseAndDPI.lean` |
| `ms.tex:384–411` ($\mathrm{DSym}^N(\mathbf{C}^d)$, DPI codes, Eqs. `(38)`–`(39)`) | `Vset`, `Wset`, `permRel`, `dpiVec`, `dsymSpace`, `IsDPI`, `mem_dsymSpace_iff`, `isDPI_iff_codeWord_zero_mem_dsymSpace`, `exists_dpi_codeWord_one_not_mem_dsymSpace`, `isDPI_iff_exists_coeff` | Eq. `(38)` vs `(39)` clarified (`## Formalization Notes` §4) |
| `ms.tex:414–422` (Theorem 7) | `dpi_condC3`, `dpi_condC4`, `dpi_condC3_condC4` | `SparseAndDPI.lean` (`ℓ = d - 3` evaluates to constant `M_{12} - M_{11}` rather than `0` as written in Eq. `(S104)`) |
| `ms.tex:430–436` (Theorem 8) | `sdpi_condC2Pair_same_kind`, `sdpi_condC2Pair_eq_pair`, `sdpi_condC2`, `literal_theorem8_counterexample` | Repaired with `QF1`; counterexample at $d = 3, N = 10$ (`## Formalization Notes` §5) |
| `ms.tex:444–447` (Corollary 9) | `sdpi_qecc_of_qf` | `SDPICodes.lean` |
| `ms.tex:473–476` (Eq. `(40)`, `(QF1)` sign-change condition) | `qf1_necessary_pos_neg` | `SDPICodes.lean` |
| `ms.tex:483–501` ($\mathcal{C}_1$, Eq. `(41)`, $d = 3, N = 13$) | `codeC1`, `codeC1_isDPI`, `codeC1_qf1`–`codeC1_qf3`, `codeC1_not_isSparse`, `codeC1_not_isQECC` | Non-sparse & non-QECC (`## Formalization Notes` §7) |
| `ms.tex:504–508` ($\mathcal{C}_2$, Eq. `(48)`, $d = 5, N = 16$) | `codeC2`, `codeC2_logicalKet_zero`, `codeC2_isSDPI`, `codeC2_isQECC` | `ConcreteQECCs.lean` |
| `ms.tex:509–514` ($\mathcal{C}_3$, Eq. `(49)`, $d = 7, N = 36$) | `codeC3`, `codeC3_logicalKet_zero`, `codeC3_isSDPI`, `codeC3_isQECC` | `ConcreteQECCs.lean` |
| `ms.tex:517–530` (Theorem 10, Eqs. `(50)`–`(53)`) | `generalQECC`, `generalQECC_isSDPI`, `generalQECC_isQECC`, `general_sdpi_qecc_exists`, `literal_eq528_not_normalized` | Eq. `(53)` (`ms.tex:528`) repaired (`## Formalization Notes` §6) |
| `ms.tex:536–544` (General $\eta \in \mathbf{Z}_d^\times$, Eq. `(54)`) | `opZ_codeWord_of_unit`, `reduced_kl_conditions_of_coprime`, `reduced_kl_conditions_of_unit`, `sdpi_qecc_of_qf_of_coprime`, `sdpi_qecc_of_qf_of_unit` | `SDPICodes.lean` |
| `ms.tex:545–550` ($\mathcal{C}_4$, Eq. `(55)`, $d = 7, N = 20, \eta = 6$) | `codeC4`, `codeC4_opZ_eta`, `codeC4_isDPI`, `codeC4_qf1`–`codeC4_qf3`, `codeC4_not_isSparse`, `codeC4_not_isQECC` | Non-sparse & non-QECC (`## Formalization Notes` §7) |

# Formalization of `arXiv:2407.01946v1`

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of:

- **Paper**: Peng Han, Keli Pu, *"The characterization of hyper-bent function with multiple trace
  terms in the extension field"*, `arXiv:2407.01946v1` (`cs.IT`, `math.IT`, 2024).

**Scope notice**: All sound definitions, finite-field prerequisites, Möbius parameterizations,
multiple-trace exponential-sum reductions (`Theorem 3.2`, `Corollary 3.1`, `Remark 3.1`,
`Proposition 3.1`, `Theorem 3.3`, `Remark 3.2` first sentence), and the hyperelliptic-curve
point-counting formula (`hyperellipticCurveCard_eq`, `hyperellipticCurveCard_eq_sum_signChar`) are
proved under standard Lean axioms, with minor Case-1 boundary omissions ($m \ge 3$ and
$f_{a_r}(1) = 0$) repaired alongside sharp general identities and explicit counterexamples.
However, the seven main characterizations of hyper-bentness for $f^{(r)}_{a_r, b}$ and $f_{a,b,c}$
(`Theorem 3.1`, `Remark 3.2` second sentence, `Theorem 3.4`, `Theorem 3.5`, `Theorem 3.6`,
`Example 3.1`, `Example 3.2`) do not hold as stated because the paper proof omits the
varying cubic-character term $\mathrm{Tr}^2_1(b u^{(2^{2m}-1)/3})$ across the three cosets of
$V \le U_{2^m + 1}$; each of these seven statements is formally disproved under standard Lean
axioms in `Papers.arxiv_2407_01946.Errata` rather than formalized in positive form.

## Formalization Notes

This document records statement discrepancies identified during formalization of Peng Han and Keli
Pu, *"The characterization of hyper-bent function with multiple trace terms in the extension
field"*, `arXiv:2407.01946v1` (`cas-sc-template.tex`). All
disproofs and counterexamples below are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `GaloisField 2 2` and `GaloisField 2 6` carriers
satisfying every standing hypothesis of the paper (`Papers.arxiv_2407_01946.standing_hypotheses_nonempty`).

---

### 1. Minor Notation and Typographical Discrepancies

1. **Domain typo in definition of $\Lambda(f)$ (`cas-sc-template.tex:288`)**:
   Line 288 writes $f : \mathbb{F}_{2^m} \to \mathbb{F}_2$, whereas Eq. (1) on line 290 evaluates
   $f(u)$ for $u \in U_{2^m + 1} \subset \mathbb{F}_{2^{2m}}^\times$. Formalized with the
   intended domain $f : \mathbb{F}_{2^{2m}} \to \mathbb{F}_2$ (`hyperBentSum`).

2. **Dickson polynomial initial value $D_0(X) = 0$ (`cas-sc-template.tex:314`)**:
   Line 314 states $D_0(X) = 0$ over $\mathbb{F}_2[X]$, matching the characteristic-$2$ reduction of
   the integer recurrence ($D_0(X) = 2 \equiv 0 \pmod 2$), proved in `dicksonEval_zero`.

3. **Typo $u^{-r}$ vs $u_0^{-r}$ in $a'_r$ (`cas-sc-template.tex:340`, `488`)**:
   Theorem 3.1 (line 340) and Example 3.2 (line 488) write $a'_r = \frac{a_r u^{-r} + a_r^{2^m}
   u_0^r}{u_0^r + u_0^{-r}}$ instead of $u_0^{-r}$ (correctly written in Theorem 3.4 at line 423
   and required for $a_r = a'_r + a''_r u_0^r$ at line 345). Formalized with $u_0^{-r}$
   (`coeffPrime`).

4. **Notation swaps in Definition 3.1 and Proposition 3.1 (`cas-sc-template.tex:393`--`401`)**:
   Definition 3.1 (line 394) writes $\zeta^i$ in place of the generator $\xi^i \in U_{2^m+1}$
   (line 391) and writes $\overline{S}_i$ ($\overline{f}_{a_r}$) in place of $S_i$ ($f_{a_r}$).
   Proposition 3.1 (line 399) introduces an unused integer $s$ and writes $\xi^i$ inside
   $\mathrm{Tr}^2_1(b \xi^i)$ in place of $\zeta^i = \xi^{i(2^{2m}-1)/3} \in \mathbb{F}_4$.
   Formalized with the intended `cubicRootFromUnitGen` ($\zeta = \xi^{(2^{2m}-1)/3}$) and
   `partialCosetSum` (`proposition_3_1`).

5. **Trace superscript and $r = 1$ typos (`cas-sc-template.tex:406`--`410`, `480`, `483`)**:
   In the proof of Theorem 3.3 (lines 406--410), $\mathrm{Tr}^n_1$ is written for $\mathrm{Tr}^m_1$;
   in Example 3.1 (lines 480, 483), $u_0^r$ and $f^{(r)}_{a_1, b}(1)$ appear with $r = 1$.

---

### 2. Case-1 Discrepancies (Repaired and Counterexampled)

1. **Omitted lower bound $m \ge 3$ in Section 2.1 criteria (`cas-sc-template.tex:286`, `292`)**:
   Section 2.1 states that for odd $m$, a subfield-invariant Boolean function $f$ with $f(0) = 0$
   is hyper-bent iff $\Lambda(f) = 1$ (line 292) and iff the coset vector
   $(f(1), f(\alpha), \dots, f(\alpha^{2^m}))$ has weight $2^{m-1}$ (line 286).
   - *Counterexample ($m = 1$, $n = 2$)*: On `GaloisField 2 2`, the indicator of
     $\mathbb{F}_4^\times$ is subfield-invariant and hyper-bent ($\widehat{\chi}_f(0, k) = -2$,
     $\widehat{\chi}_f(\omega, k) = 2$ for $\omega \ne 0$), yet $\Lambda(f) = -3 \ne 1$ and the
     coset vector $(1, 1, 1)$ has weight $3 \ne 2^{1 - 1}$. Formalized in
     `Papers.arxiv_2407_01946.not_isHyperBent_iff_hyperBentSum_eq_one_m_one` and
     `Papers.arxiv_2407_01946.not_isHyperBent_iff_primitive_vector_weight_m_one`.
   - *Repair*: Sufficiency holds for all odd $m \ge 1$ (`isHyperBent_of_hyperBentSum_eq_one`), and
     both equivalences hold for all odd $m \ge 3$ (`isHyperBent_iff_hyperBentSum_eq_one`,
     `isHyperBent_iff_primitive_vector_weight`).

2. **Omitted boundary condition $f_{a_r}(1) = 0$ (and $m \ge 3$, $(2^m+1) \nmid r$) in Theorem 3.2,
   Corollary 3.1, Remark 3.1, and Theorem 3.3 (`cas-sc-template.tex:365`, `384`, `396`--`398`, `403`)**:
   These four results drop the $u = 1$ summand $(-1)^{f_{a_r}(1)}$ from $\Lambda(f_{a_r})$ and
   replace it with $1$ (in addition, Theorem 3.3 requires $m \ge 3$ and $u_0^r + u_0^{-r} \ne 0$
   for $r \in R$). While $f_{a_r}(1) = 0$ automatically when $a_r \in \mathbb{F}_{2^m}$, it need
   not hold when $a_r \in \mathbb{F}_{2^{2m}} \setminus \mathbb{F}_{2^m}$.
   - *Counterexample ($m = 3$, $n = 6$)*: On `GaloisField 2 6`, with $R = \{1, 3\}$,
     $a_1 = t^2 u_0 \notin \mathbb{F}_8$, and $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$ (where
     $u_0 \in U_9$ has order $9$ and $t = u_0 + u_0^{-1} \in \mathbb{F}_8$), one has $f_{a_r}(1) = 1$
     and $\Lambda(f_{a_r}) = 1$ (so $f_{a_r}$ is hyper-bent), yet $1 + T_1 = 3 \ne 1$, $T_1 = 2 \ne 0$,
     and $\mathrm{wt}(g_{a_r, 1}) = 3 \ne 4 = 2^{3-1}$. Formalized in
     `Papers.arxiv_2407_01946.not_theorem_3_2`, `Papers.arxiv_2407_01946.not_corollary_3_1`,
     `Papers.arxiv_2407_01946.not_remark_3_1_partialExpSumT1`, and
     `Papers.arxiv_2407_01946.not_theorem_3_3`.
   - *Repair*: Both the constrained versions (assuming `hf1 : multiTraceFun m R a 1 = 0`:
     `theorem_3_2`, `theorem_3_2_of_orderOf`, `corollary_3_1`, `theorem_3_3`) and the sharp
     unconditional forms (`sum_signChar_multiTraceFun_pow`, `corollary_3_1_sharp`,
     `remark_3_1_partialExpSumT1`, `theorem_3_3_sharp`) are proved.

---

### 3. Case-2 Disproofs (Not valid as stated Characterizations)

In the proof of Theorem 3.1 (`cas-sc-template.tex:347`, `356`), the term
$\mathrm{Tr}^2_1(b u^{(2^{2m}-1)/3})$ in $\Lambda(f^{(r)}_{a_r, b})$ is replaced by the constant
$\mathrm{Tr}^2_1(b)$. For odd $m$ and $u \in U_{2^m + 1}$, the quotient map
$u \mapsto u^{(2^{2m}-1)/3} \in \mathbb{F}_4^\times = \{1, \omega_4, \omega_4^2\}$ is surjective,
taking the three values with equal multiplicity across the three cosets of $V = \{v^3: v \in
U_{2^m+1}\}$ (as accurately captured by Proposition 3.1 at line 399). Consequently, for any
$b \in \mathbb{F}_4^\times$, $\mathrm{Tr}^2_1(b u^{(2^{2m}-1)/3})$ takes value $0$ on one
coset of $V$ and value $1$ on the other two cosets, so the claimed biconditionals in Theorems 3.1,
3.4, 3.5, 3.6, Remark 3.2 (second sentence), and Examples 3.1--3.2 cannot hold.

1. **Theorem 3.1 (`cas-sc-template.tex:337`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_theorem_3_1` on `GaloisField 2 6` ($m = 3$,
   $R = \{1, 3\}$, $a_1 = u_0 \notin \mathbb{F}_8$, $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$,
   $b = 1$). Here $f^{(r)}_{a_r, 1}$ is hyper-bent ($\Lambda = 1$), whereas
   $\sum_{x \in \mathbb{F}_8} (-1)^{g_{a_r, 1}(x)} = 4 \ne 0 = 1 - (-1)^{f^{(r)}_{a_r, 1}(1)}$.

2. **Remark 3.2, second sentence (`cas-sc-template.tex:419`--`420`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_remark_3_2` on `GaloisField 2 6` ($m = 3$,
   $R = \{1, 3\}$, $a_1 = 1 + t \in \mathbb{F}_8^\times$, $a_3 = t \in \mathbb{F}_8^\times$,
   $b = 1$). Here $f^{(r)}_{a_r, 1}$ is hyper-bent ($\Lambda = 1$) while
   $\sum_{x \in \mathbb{F}_8} (-1)^{g_{a_r, 1}(x)} = -4 \ne 0 = 1 - (-1)^{\mathrm{Tr}^2_1(1)}$.
   (Note that the first sentence of Remark 3.2 is sound and proved as
   `remark_3_2_of_mem_subFieldM`.)

3. **Theorem 3.4 (`cas-sc-template.tex:421`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_theorem_3_4` on the same witness as Theorem 3.1
   with $b = 1$.

4. **Example 3.1 (`cas-sc-template.tex:480`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_example_3_1` on `GaloisField 2 6` ($m = 3$,
   $R = \{1\}$, $a_1 = u_0 \notin \mathbb{F}_8$, $b = 1$), where $\Lambda = 1$ while the auxiliary
   sum equals $4 \ne 0$.

5. **Example 3.2 (`cas-sc-template.tex:484`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_example_3_2` on the same $R = \{1\}$, $a_1 = u_0$,
   $b = 1$ witness.

6. **Theorem 3.5 (`cas-sc-template.tex:445`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_theorem_3_5` on `GaloisField 2 6` ($m = 3$,
   $u_0 = \omega_4 = u_0'^3 \in \mathbb{F}_4 \setminus \mathbb{F}_2$, $a = 1$, $b = 1$, $c = t$
   with $\mathrm{Tr}^3_1(b) = 1$, $\mathrm{Tr}^3_1(c) = 0$). Here $f_{1, 1, t}$ is hyper-bent
   ($\Lambda = 1$), whereas
   $\sum_{x \in \mathbb{F}_8} (-1)^{\mathrm{Tr}^3_1((tx^2 + 1)/(x^2 + x + 1))} = -4 \ne 0 =
   1 - (-1)^{\mathrm{Tr}^3_1(t)}$.

7. **Theorem 3.6 (`cas-sc-template.tex:460`, `arXiv:2407.01946v1`)**:
   Disproved by `Papers.arxiv_2407_01946.not_theorem_3_6` on the same $(a, b, c) = (1, 1, t)$
   witness, where $f_{1, 1, t}$ is hyper-bent while $\#\mathcal{C}(\mathbb{F}_8) = 5 \ne 9 =
   2^3 + 2 - (-1)^{\mathrm{Tr}^3_1(t)}$. Note that the curve point-counting identity
   $\#\mathcal{C}(\mathbb{F}_{2^m}) = 2^m + 1 + \sum_{x \in \mathbb{F}_{2^m}}
   \chi(\mathrm{Tr}^m_1((cx^2 + a)/(x^2 + x + 1)))$ inside the proof (`cas-sc-template.tex:477`)
   is sound and formalized unconditionally as
   `Papers.arxiv_2407_01946.hyperellipticCurveCard_eq_sum_signChar`.

## Source & Attribution

- **Title**: *The characterization of hyper-bent function with multiple trace terms in the extension field*
- **Author(s)**: Peng Han, Keli Pu
- **Copyright**: Copyright © 2024 Peng Han, Keli Pu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01946 (`arXiv:2407.01946v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All standing and local hypotheses of the paper are jointly satisfiable on `GaloisField 2 6`
($m = 3$, $n = 6$), certified by `Papers.arxiv_2407_01946.standing_hypotheses_nonempty`. Under
those hypotheses, the following compiled claims (`cas-sc-template.tex`,
`arXiv:2407.01946v1`) are refuted under standard Lean axioms (see `## Formalization Notes` for full details):

- **Theorem 3.1** (`cas-sc-template.tex:337`, `arXiv:2407.01946v1`): disproved by
  `Papers.arxiv_2407_01946.not_theorem_3_1` on `GaloisField 2 6` ($m = 3$, $R = \{1, 3\}$,
  $a_1 = u_0 \notin \mathbb{F}_8$, $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$, $b = 1$), where
  $f^{(r)}_{a_r, 1}$ is hyper-bent ($\Lambda = 1$) while $\sum_{x \in \mathbb{F}_8} (-1)^{g(x)} =
  4 \ne 0$. Downstream results not formalized (depend on refuted Theorem 3.1): none outside the
  explicit specializations below, each of which is itself directly refuted.
- **Remark 3.2 (second sentence)** (`cas-sc-template.tex:419`--`420`, `arXiv:2407.01946v1`):
  disproved by `Papers.arxiv_2407_01946.not_remark_3_2` on `GaloisField 2 6` ($m = 3$,
  $R = \{1, 3\}$, $a_1 = 1 + t \in \mathbb{F}_8^\times$, $a_3 = t \in \mathbb{F}_8^\times$,
  $b = 1$), where $f^{(r)}_{a_r, 1}$ is hyper-bent while $\sum_{x \in \mathbb{F}_8} (-1)^{g(x)} =
  -4 \ne 0$. (The first sentence for $a_r \in \mathbb{F}_{2^m}$ is sound and proved in
  `Papers.arxiv_2407_01946.remark_3_2_of_mem_subFieldM`.) Downstream results not formalized
  (depend on refuted Remark 3.2): none.
- **Theorem 3.4** (`cas-sc-template.tex:421`, `arXiv:2407.01946v1`): disproved by
  `Papers.arxiv_2407_01946.not_theorem_3_4` on the same witness as Theorem 3.1 ($b = 1$).
  Downstream results not formalized (depend on refuted Theorem 3.4): none outside Example 3.2,
  which is refuted directly below.
- **Theorem 3.5** (`cas-sc-template.tex:445`, `arXiv:2407.01946v1`): disproved by
  `Papers.arxiv_2407_01946.not_theorem_3_5` on `GaloisField 2 6` ($m = 3$, $u_0 = \omega_4 \in
  \mathbb{F}_4 \setminus \mathbb{F}_2$, $(a, b, c) = (1, 1, t)$), where $f_{1, 1, t}$ is
  hyper-bent while $\sum_{x \in \mathbb{F}_8} \chi(\mathrm{Tr}^3_1((tx^2 + 1)/(x^2 + x + 1))) =
  -4 \ne 0 = 1 - (-1)^{\mathrm{Tr}^3_1(t)}$. Downstream results not formalized (depend on refuted
  Theorem 3.5): Theorem 3.6 (which is also directly refuted below; the intermediate curve
  point-counting identity inside its proof is sound and proved as
  `Papers.arxiv_2407_01946.hyperellipticCurveCard_eq_sum_signChar`).
- **Theorem 3.6** (`cas-sc-template.tex:460`, `arXiv:2407.01946v1`): disproved by
  `Papers.arxiv_2407_01946.not_theorem_3_6` on the same $(a, b, c) = (1, 1, t)$ witness, where
  $f_{1, 1, t}$ is hyper-bent while $\#\mathcal{C}(\mathbb{F}_8) = 5 \ne 9 =
  2^3 + 2 - (-1)^{\mathrm{Tr}^3_1(t)}$. Downstream results not formalized (depend on refuted
  Theorem 3.6): none.
- **Example 3.1** (`cas-sc-template.tex:480`, `arXiv:2407.01946v1`): disproved by
  `Papers.arxiv_2407_01946.not_example_3_1` on `GaloisField 2 6` ($m = 3$, $R = \{1\}$,
  $a_1 = u_0 \notin \mathbb{F}_8$, $b = 1$). Downstream results not formalized (depend on refuted
  Example 3.1): none.
- **Example 3.2** (`cas-sc-template.tex:484`, `arXiv:2407.01946v1`): disproved by
  `Papers.arxiv_2407_01946.not_example_3_2` on `GaloisField 2 6` ($m = 3$, $R = \{1\}$,
  $a_1 = u_0 \notin \mathbb{F}_8$, $b = 1$). Downstream results not formalized (depend on refuted
  Example 3.2): none.

## Module Architecture

- `Papers/arxiv_2407_01946.lean`: umbrella entry point re-exporting all five submodules.
- `Papers/arxiv_2407_01946/Defs.lean`: finite-field tower $\mathbb{F}_2 \subset \mathbb{F}_{2^m},
  \mathbb{F}_4 \subset \mathbb{F}_{2^{2m}}$, trace transitivity, Walsh--Hadamard and extended
  Walsh--Hadamard transforms, Parseval's relation, Dillon--Charpin--Gong $\Lambda(f)$ criterion
  (repaired $m \ge 3$ equivalence + unconditional odd $m \ge 1$ sufficiency), and binary Dickson
  polynomials `dicksonEval`.
- `Papers/arxiv_2407_01946/Mobius.lean`: Möbius transformation bijectivity, Eq. (2) bijection
  `mobiusRootEquiv`, reciprocal-sum identities Eqs. (3)--(4), coefficient decomposition
  $a_r = a'_r + a''_r u_0^r$, functions $f_{a_r}$ and $f^{(r)}_{a_r, b}$, Remark 3.2 subfield
  formulas, and the repaired $m \ge 3$ primitive-element vector-weight criterion.
- `Papers/arxiv_2407_01946/MultiTrace.lean`: $p$-th roots in $U_{2^m + 1}$, `Theorem 3.2` (Eq. (7))
  and `Corollary 3.1` (repaired $f_{a_r}(1) = 0$ and sharp general forms), index-$3$ coset
  decomposition $U_{2^m + 1} = \bigcup_{i=0}^2 \xi^i V$, `Remark 3.1`, `Proposition 3.1`, and
  `Theorem 3.3` (repaired and sharp forms).
- `Papers/arxiv_2407_01946/Witnesses.lean`: Eq. (8) trinomial `specialTrinomialFun`, curve point
  count `hyperellipticCurveCard` (`hyperellipticCurveCard_eq`,
  `hyperellipticCurveCard_eq_sum_signChar`), and explicit witness computations on `GaloisField 2 6`.
- `Papers/arxiv_2407_01946/Errata.lean`: joint standing-hypothesis non-vacuity witness
  (`standing_hypotheses_nonempty`), Case-1 counterexamples (`m = 1` and $f_{a_r}(1) = 1$), and
  explicit Case-2 disproofs (`not_theorem_3_1`, `not_remark_3_2`, `not_theorem_3_4`,
  `not_example_3_1`, `not_example_3_2`, `not_theorem_3_5`, `not_theorem_3_6`).

Section 4 (`Conclusion`, `cas-sc-template.tex:498`) is prose-only commentary, and the commented-out
`Open Problem 3.1` (`cas-sc-template.tex:490`--`497`) is excluded as inactive TeX comments.

## Canonical Upstream Carriers Used

- `GaloisField` (`Mathlib.FieldTheory.Finite.GaloisField`) and `[Field F] [Algebra (ZMod 2) F]`
- `IntermediateField.frobeniusPow` and `FiniteField.natCard_pow_natCard_sub_fiber`
  (`PaperLib.FieldTheory.Finite.SubfieldLattice`)
- `Algebra.trace` (`Mathlib.FieldTheory.Finite.Trace`)
- `rootsOfUnity` (`Mathlib.RingTheory.RootsOfUnity.Basic`) and
  `TauCeti.hasEnoughRootsOfUnity_of_dvd_natCard_sub_one` (`TauCeti.FieldTheory.Finite.RootsOfUnity`)
- `Polynomial.dickson`, `Polynomial.dickson_one_one_mul`, `Polynomial.dickson_one_one_eval_add_inv`
  (`Mathlib.RingTheory.Polynomial.Dickson`)

# Combinatorics of $q$-Mahonian Numbers of Type $B$ and Log-Concavity (`arXiv:2408.02424v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Source & Attribution

- **Title**: *Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity*
- **Author(s)**: Ali Kessouri, Moussa Ahmia, Hasan Arslan, Salim Mesbahi
- **Copyright**: Copyright © 2024 Ali Kessouri, Moussa Ahmia, Hasan Arslan, Salim Mesbahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02424 (`arXiv:2408.02424v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

### Overview

During the Lean 4 formalization of `arXiv:2408.02424v1` (verified under standard Lean axioms), four minor typographical or boundary-phrasing discrepancies were identified in printed recurrences, an illustrative numerical example, and the level-bound phrasing of the path-switching involution. In each case, the underlying mathematical proof in the preprint is sound; the main formalization modules prove the intended statement, and `Papers/arxiv_2408_02424/Errata.lean` provides machine-checked counterexamples and sharpness witnesses for the literal printed expressions.

---

#### 1. Section 2, Theorem (`\label{qrl2}`, `paper.tex:216`) — First Argument of the Middle Term

- **Source version & location**: `arXiv:2408.02424v1`, Section 2, equation `\label{qrl2}` (`paper.tex:216`).
- **Printed statement**: For $n > 1$ and $0 \le k \le \binom{n}{2}$,
  $$i_q(n, k) = i_q(n - 1, k) + q^{n - 1} i_q(n - 1, k - 1) - q^{n(n - 1)} i_q(n - 1, k - n).$$
- **Note**: Telescoping the sum recurrence `\label{qrl1}` ($i_q(n, k) = \sum_{j = 0}^{n - 1} q^{j(n - 1)} i_q(n - 1, k - j)$) shifts $k \mapsto k - 1$ at the same row index $n$, so the middle term has first argument $n$ rather than $n - 1$. At $(n, k) = (3, 2)$, $i_q(3, 2) = q^4 + q^3$ (and $i(3, 2) = 2$ at $q = 1$), whereas the literal printed right-hand side evaluates to $q^3$ (and $1$ at $q = 1$).
- **Formalization & Lean verification**:
  - Repaired recurrence: `Papers.arxiv_2408_02424.qSymmMahonian_sub_rec` in `SymmetricMahonian.lean`, proving $i_q(n + 1, k) = i_q(n, k) + q^n i_q(n + 1, k - 1) - q^{(n + 1)n} i_q(n, k - (n + 1))$.
  - Machine-checked counterexample: `Papers.arxiv_2408_02424.erratum_qrl2_poly` and `Papers.arxiv_2408_02424.erratum_qrl2_counterexample` in `Errata.lean`.

---

#### 2. Section 3.1, Theorem `\label{knuth-netto}` & Example (`paper.tex:437, 465`) — Degree Range and Leading Binomial at $(n, k) = (4, 7)$

- **Source version & location**: `arXiv:2408.02424v1`, Section 3.1, Theorem `\label{knuth-netto}` (`paper.tex:437`) and the worked example immediately following its proof (`paper.tex:465`).
- **Printed statement**: Theorem `\label{knuth-netto}` (`paper.tex:437`) states the alternating pentagonal-binomial formula for $i_B(n, k)$ under the hypothesis $k \le n$, and the worked example at `paper.tex:465` writes
  $$i_B(4, 7) = \binom{9}{5} - \binom{8 - 2u_1}{5 - 2u_1} - \binom{10 - 2u_1}{7 - 2u_1} = 44$$
  where $u_1 = 1$.
- **Note**: Because the first uncancelled term of $\prod_{j = 1}^n (1 - q^{2j})$ in $(1 - q)^{-n} \prod_{j = 1}^n (1 - q^{2j})^{-1} \equiv (1 - q)^{-n} \prod_{j \ge 1} (1 - q^{2j}) \pmod{q^{2n + 2}}$ has degree $2(n + 1) = 2n + 2$, Theorem `\label{knuth-netto}` holds across the wider sharp range $0 \le k \le 2n + 1$ (including $(4, 7)$, since $7 \le 9$). In the numerical evaluation at $(n, k) = (4, 7)$, the leading binomial $\binom{n + k - 1}{k} = \binom{4 + 7 - 1}{7} = \binom{10}{7} = 120$ was mistyped as $\binom{9}{5} = 126$, so the printed middle expression evaluates to $126 - \binom{6}{3} - \binom{8}{5} = 126 - 20 - 56 = 50 \ne 44$, whereas replacing $\binom{9}{5}$ with $\binom{10}{7}$ yields the claimed $120 - 20 - 56 = 44 = i_B(4, 7)$.
- **Formalization & Lean verification**:
  - Sharp-range and printed-range theorems: `Papers.arxiv_2408_02424.typeBMahonian_knuthNetto_of_le_two_mul_add_one` ($k \le 2n + 1$), `Papers.arxiv_2408_02424.typeBMahonian_knuthNetto` ($k \le n$), and repaired example `Papers.arxiv_2408_02424.typeBMahonian_four_seven_knuthNetto` in `KnuthNetto.lean`.
  - Machine-checked discrepancy & sharpness witnesses: `Papers.arxiv_2408_02424.erratum_example_knuthNetto_4_7` (at $(n, k) = (4, 7)$) and `Papers.arxiv_2408_02424.erratum_knuthNetto_sharp_range` (at $(n, k) = (1, 4)$ where $k = 2n + 2$) in `Errata.lean`.

---

#### 3. Section 4.1, Corollary `\label{qrecb}` (`paper.tex:1009`) — First Argument of the Middle Term

- **Source version & location**: `arXiv:2408.02424v1`, Section 4.1, Corollary `\label{qrecb}` (`paper.tex:1009`).
- **Printed statement**: For $n > 1$ and $0 \le k \le n^2$,
  $$i_{B_q}(n, k) = i_{B_q}(n - 1, k) + q^n i_{B_q}(n - 1, k - 1) - q^{2n^2} i_{B_q}(n - 1, k - 2n).$$
- **Note**: As in Proposition `\label{recb}` (`paper.tex:400`, which correctly writes $i_B(n, k - 1)$ at $q = 1$), telescoping equation `\label{rqr}` ($i_{B_q}(n, k) = \sum_{j = 0}^{2n - 1} q^{nj} i_{B_q}(n - 1, k - j)$) gives $q^n i_{B_q}(n, k - 1)$ in the middle term rather than $q^n i_{B_q}(n - 1, k - 1)$. At $(n, k) = (2, 2)$, Table 2 (`paper.tex:999`) records $i_{B_q}(2, 2) = q^4 + q^3$, whereas the literal printed expression in `\label{qrecb}` evaluates to $q^3$.
- **Formalization & Lean verification**:
  - Repaired recurrence: `Papers.arxiv_2408_02424.qTypeBMahonian_sub_rec` and `Papers.arxiv_2408_02424.qTypeBMahonian_sub_rec_of_one_le` in `QMahonianTypeB.lean`.
  - Machine-checked counterexample: `Papers.arxiv_2408_02424.erratum_qrecb_poly` and `Papers.arxiv_2408_02424.erratum_qrecb_counterexample` in `Errata.lean`.

---

#### 4. Section 5, Definition `\label{dfinv}` (`paper.tex:1294–1295`) — Vertical-Step Union Bound at the Switching Column

- **Source version & location**: `arXiv:2408.02424v1`, Section 5, Definition `\label{dfinv}` (`paper.tex:1294–1295`).
- **Printed statement**: Definition `\label{dfinv}` switches the suffixes of $P_1$ and $P_2$ after $v_0$, *"where $v_0$ is the last vertex of $P_1 \cap P_2$ such that the number of vertical steps, in the vertical level of $v_0$, of $P_1$ and $P_2$ all together does not exceed $2m - 1$ if the vertical level of $v_0$ is $m$."*
- **Note**: Reading *"the number of vertical steps, in the vertical level of $v_0$, of $P_1$ and $P_2$ all together"* as the cardinality of the **union** of the vertical unit segments of $P_1$ and $P_2$ at level $m$ (equivalently, $\max(y_{1,\text{top}}, y_{2,\text{top}}) - \min(y_{1,\text{bot}}, y_{2,\text{bot}}) \le 2m - 1$, matching the Sagan criterion that both switched paths $P'_1$ and $P'_2$ have at most $2m - 1$ vertical steps at level $m$, and fixing unmatched plus pairs so $\varphi_I$ is a total involution) makes the proof of strong $q$-log-concavity go through cleanly. By contrast, reading *"all together"* as the literal arithmetic sum $a_m + b_m \le 2m - 1$ leaves valid minus pairs without any admissible switching vertex: at $(n, l, k) = (2, 3, 3)$, the minus paths $P_1 = \text{ENENNN} \in \mathcal{P}^B_{2, 4}(0)$ (vertical counts $(1, 3)$, weight $7$) and $P_2 = \text{ENEN} \in \mathcal{P}^B_{2, 2}(1)$ (vertical counts $(1, 1)$, weight $3$) satisfy $a_1 + b_1 = 2 > 1$ and $a_2 + b_2 = 4 > 3$, yet intersect at $v_0 = (2, 3)$ where their vertical union in column $2$ spans $[1, 4]$ of cardinality $3 \le 2 \cdot 2 - 1$ and switches cleanly to the unique weight-$10$ plus pair $(P'_1, P'_2) = (\text{ENENN}, \text{ENENN})$.
- **Formalization & Lean verification**:
  - Disambiguated switching predicate & strong $q$-log-concavity proof: `Papers.arxiv_2408_02424.IsValidSwitchCol`, `Papers.arxiv_2408_02424.isValidSwitchCol_iff_vertices_and_union_card`, `Papers.arxiv_2408_02424.isValidSwitchCol_iff_switched_bounds`, `Papers.arxiv_2408_02424.saganSignedInvolution`, and `Papers.arxiv_2408_02424.qTypeBMahonian_strongly_qLogConcave` in `QLogConcavity.lean`.
  - Machine-checked witness: `Papers.arxiv_2408_02424.erratum_dfinv_sum_bound_counterexample` and `Papers.arxiv_2408_02424.erratum_dfinv_saganSwitch_witness` in `Errata.lean`.

## Source & Attribution

- **Title**: *Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity*
- **Author(s)**: Ali Kessouri, Moussa Ahmia, Hasan Arslan, Salim Mesbahi
- **Copyright**: Copyright © 2024 Ali Kessouri, Moussa Ahmia, Hasan Arslan, Salim Mesbahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02424 (`arXiv:2408.02424v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2408.02424v1` inside `namespace Papers.arxiv_2408_02424`, verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

- **Repaired source discrepancies (`## Formalization Notes` & `Errata.lean`)**: Four minor typographical/index discrepancies in `arXiv:2408.02424v1` are repaired so that the intended theorems hold in full generality, while `Errata.lean` supplies machine-checked counterexamples to the literal printed expressions:
  1. **Equation `\label{qrl2}` (`paper.tex:216`)**: middle term printed as $q^{n-1} i_q(n-1, k-1)$ instead of $q^{n-1} i_q(n, k-1)$ (`qSymmMahonian_sub_rec`; counterexample at $(n, k) = (3, 2)$ in `erratum_qrl2_counterexample`).
  2. **Theorem `\label{knuth-netto}` & Example L465 (`paper.tex:437, 465`)**: Theorem `\label{knuth-netto}` holds across the wider range $0 \le k \le 2n + 1$ (`typeBMahonian_knuthNetto_of_le_two_mul_add_one`, sharp at $(n, k) = (1, 4)$ in `erratum_knuthNetto_sharp_range`) as well as the printed range $k \le n$ (`typeBMahonian_knuthNetto`); in Example L465 at $(n, k) = (4, 7)$, the leading binomial $\binom{4+7-1}{7} = \binom{10}{7} = 120$ was printed as $\binom{9}{5} = 126$, yielding $50$ instead of $i_B(4, 7) = 44$ (`typeBMahonian_four_seven_knuthNetto`, `erratum_example_knuthNetto_4_7`).
  3. **Corollary `\label{qrecb}` (`paper.tex:1009`)**: middle term printed as $q^n i_{B_q}(n-1, k-1)$ instead of $q^n i_{B_q}(n, k-1)$ (`qTypeBMahonian_sub_rec_of_one_le`; counterexample at $(n, k) = (2, 2)$ in `erratum_qrecb_counterexample`).
  4. **Definition `\label{dfinv}` (`paper.tex:1294–1295`)**: the switching condition at vertical level $m$ requires the union of vertical steps of $P_1$ and $P_2$ at level $m$ to have cardinality at most $2m - 1$ (equivalently, both switched paths remain type-$B$ bounded at level $m$, formalized via `IsValidSwitchCol` and `isValidSwitchCol_iff_vertices_and_union_card`), rather than the literal sum $a_m + b_m \le 2m - 1$ (`erratum_dfinv_sum_bound_counterexample`, `erratum_dfinv_saganSwitch_witness`).
- **Section 6 open problems (`paper.tex:1540–1549`)**: Question 1 (`paper.tex:1540–1541`) asks whether for fixed $k$, the sequence $(i_B(n, k))_n$ is log-concave in $n$ and whether $(i_{B_q}(n, k))_n$ is strongly $q$-log-concave in $n$; Question 2 (`paper.tex:1549`) asks to find the number and location of the modes of the unimodal sequence $(i_B(n, k))_k$. As open research questions rather than theorem claims, they are documented here and not asserted as theorems.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `TypeBGenerators.lean` | Coxeter generators $s_i, t_j$, semidirect product $B_n = S_n \ltimes T_n$, order-preserving deletion/insertion, Adin–Roichman factorization `adinEquiv`, and `flagMajorIndex` |
| `SymmetricInversions.lean` | Classical inversions `symmInv` on `Equiv.Perm (Fin n)`, Lehmer code bijection, and Mahonian row product $\prod_{j=1}^n [j]_q$ |
| `SymmetricMajorIndex.lean` | MacMahon's generating function and equidistribution of `symmInv` and `Equiv.Perm.majorIndex` |
| `SymmetricMahonian.lean` | Classical Mahonian numbers $i(n, k)$, bounded weak compositions, and Ghemit–Ahmia $q$-Mahonian recurrences and symmetry |
| `TypeBInversions.lean` | Type-$B$ inversion statistic $\mathrm{inv}_B(\pi)$, inversion-table bijection, longest element $\pi_0$, and $B_6$ example |
| `TypeBMahonian.lean` | Type-$B$ Mahonian numbers $i_B(n, k)$, flag-major equidistribution, total inversions $\mathcal{B}_n$, balls-in-boxes, Table 1, and recurrences |
| `KnuthNetto.lean` | Euler's pentagonal theorem and its $q^2$ analogue, classical and type-$B$ Knuth–Netto formulas, and Example L465 |
| `Subdiagonals.lean` | Catalan enumeration of prefix-inversion sets $\mathcal{C}_B(n) \subseteq I_B(n, n - 1)$, subdiagonal generating functions $T_j(x)$, and Lagrange inversion $T_0(x) = L(x C(x))$ |
| `LatticePaths.lean` | Type-$B$ bounded northeast lattice paths $\mathcal{P}^B(n, k)$, inversion-path bijection, box-count weight, and Figures `\label{fg3}`, `\label{fg1}` |
| `PartitionsAndTilings.lean` | Type-$B$ partitions into $k$ positive parts $\le n$ with multiplicity of part $j$ at most $2j - 1$, linear board tilings, run characterization, and Figures `\label{fgr}`, `\label{tqpq}` |
| `QMahonianTypeB.lean` | Weighted statistic $\omega(\pi)$, $i_{B_q}(n, k)$, recurrences, symmetry, row GF, Table 2, and $q$-interpretations |
| `QLogConcavity.lean` | Sagan's weight-preserving path-switching involution, strong $q$-log-concavity of $i_{B_q}(n, k)$, Figure `\label{Fig3}`, and log-concavity and unimodality of $i_B(n, k)$ |
| `Errata.lean` | Machine-checked counterexamples and sharpness proofs for the four literal statement discrepancies in `arXiv:2408.02424v1` |

## Theorem & Definition Fidelity Map

All Lean declarations reside in `namespace Papers.arxiv_2408_02424` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SignedPerm`, `Equiv.Perm`, `Finset.inversions`, `Equiv.Perm.majorIndex`, `QAnalogue.qInt`, `Combinatorics.boundedWeakCompositions`, `Combinatorics.elemChoose`, `Nat.Partition`, `PowerSeries`, `IsLogConcaveSeq`, `IsLogConcaveFin`, `IsUnimodalFin`).

| Paper Item (`paper.tex`) | Lean Declaration | Module | Status |
|:--- |:--- |:--- |:--- |
| Sec 2 (`\label{Im}`, L161–176): MacMahon GF & equidistribution on $S_n$ | `sum_perm_pow_symmInv`, `sum_perm_pow_majorIndex`, `sum_perm_pow_symmInv_eq_majorIndex` | `SymmetricInversions`, `SymmetricMajorIndex` | Exact, proved |
| Sec 2 (`\label{qrl1,qrl2,qrl3}`, L206–222): Ghemit–Ahmia $q$-Mahonian recurrences & symmetry | `qSymmMahonian_sum_rec`, `qSymmMahonian_sub_rec`, `qSymmMahonian_symm` | `SymmetricMahonian` | Proved (`\label{qrl2}` index typo repaired; see `## Formalization Notes` #1) |
| Sec 2 (`\label{eqs}`, L226–255): $B_n = S_n \ltimes T_n$, Coxeter generators, Adin–Roichman $\mathrm{fmaj}$ | `mul_perm_sign_decomp`, `semidirect_unique`, `closure_coxeterGen_eq_top`, `adinEquiv`, `flagMajorIndex_adinEquiv` | `TypeBGenerators` | Exact, proved |
| Sec 2 (`\label{dib,eivi,rib}`, L256–308): Type-$B$ inversions, deletion recurrence, inversion-table bijection | `typeBInv`, `sum_Icc_typeBInvAt`, `coe_typeBInv_eq_deleteLast`, `typeBInvTableEquiv`, `typeBInv_longestTypeBElem` | `TypeBInversions` | Exact, proved |
| Sec 2 (`\label{fIm,eqtb0,eqtb}`, L311–389): Type-$B$ GF, $\mathrm{fmaj}$ equidistribution, $\mathcal{B}_n$, balls-in-boxes, symmetry & sum recurrence | `sum_signedPerm_pow_typeBInv`, `sum_signedPerm_pow_typeBInv_eq_flagMajorIndex`, `totalTypeBInv_eq`, `totalTypeBInv_rec`, `typeBMahonian_eq_card_boundedWeakCompositions`, `typeBMahonian_symm`, `typeBMahonian_sum_rec` | `TypeBMahonian` | Exact, proved |
| Sec 3 Prop `\label{recb}` (L397–402): Three-term recurrence for $i_B(n, k)$ | `typeBMahonian_sub_rec` | `TypeBMahonian` | Exact, proved |
| Sec 3.1 (`\label{Euler,cre,qeuler,KN}`, L405–434): Pentagonal theorems & classical Knuth–Netto | `hasProd_eulerPentagonal`, `hasSum_eulerPentagonal_nat`, `hasProd_one_sub_X_pow_two_mul`, `hasSum_evenPentagonalSeries_nat`, `symmMahonian_knuthNetto` | `KnuthNetto` | Exact, proved |
| Sec 3.1 Thm `\label{knuth-netto}` & Ex L465 (L437–468): Type-$B$ Knuth–Netto formula & $i_B(4, 7) = 44$ | `typeBMahonian_knuthNetto_of_le_two_mul_add_one`, `typeBMahonian_knuthNetto`, `typeBMahonian_four_seven_knuthNetto` | `KnuthNetto` | Proved up to sharp bound $k \le 2n+1$ (Ex L465 binomial typo repaired; see `## Formalization Notes` #2) |
| Sec 3.2 Lem `\label{ctln}` & Ex `\label{exd}` (L496–523): $|\mathcal{C}_B(n)| = |\mathcal{C}_n| = C_{n-1}$ ($n \ge 1$) | `symmCatalanEquivTypeBCatalan`, `card_typeBCatalanPermSet`, `card_typeBCatalanPermSet_three` | `Subdiagonals` | Exact, proved |
| Sec 3.2 Eq `\label{gfp}` & Thm `\label{thmc}` (`\label{gfb}`, L483, 531–541): Subdiagonal decomposition, $T_j(x) = (x C(x))^j T_0(x)$, and $S_j(x) = (x C(x))^j S_0(x)$ | `typeBSubdiagDecompEquiv`, `typeBSubdiagGF_succ`, `typeBSubdiagGF_eq_pow_mul`, `symmSubdiagGF_eq_pow_mul` | `Subdiagonals` | Exact, proved |
| Sec 3.2 Eq `\label{gfs}` & Thm `\label{gfbb}` (L575–590): Lagrange-inversion formulas $S_0(x) = R(x C(x))$ and $T_0(x) = L(x C(x))$ | `shiftedCatalanSeries_eq_lagrangeSeries`, `symmSubdiagGF_zero_eq_subst`, `typeBSubdiagGF_zero_eq_subst` | `Subdiagonals` | Exact, proved |
| Sec 3.3 Thm `\label{thib}` (L700–784): Bijection $I_B(n, k) \simeq \mathcal{P}^B(n, k)$ | `signedPermTypeBInvEquivLatticePath`, `card_typeBLatticePath_eq_typeBMahonian`, `pathBuildFromVec_eq_typeBInvTableEquiv_symm` | `LatticePaths` | Exact, proved |
| Sec 3.4 Thms `\label{thib2}` & `\label{thib3}` and Fig `\label{tqpq}` (L786–916): Partition & tiling bijections for $i_B(n, k)$ | `typeBLatticePathEquivPartition`, `card_typeBPartition_eq_typeBMahonian`, `isTypeBTiling_iff_runs`, `typeBLatticePathEquivTiling`, `card_typeBTiling_eq_typeBMahonian` | `PartitionsAndTilings` | Exact, proved |
| Sec 4.1 (`\label{statt,wrib}`, Thm `\label{qrl}`, Cor `\label{qrecb}`, Thm `\label{qrsym}`, Thm `\label{gfqm}`, L917–1053): $\omega(\pi)$, $i_{B_q}(n, k)$ recurrences, symmetry, row GF | `typeBWeight_eq_sum_Icc`, `coe_typeBWeight_eq_deleteLast`, `qTypeBMahonian_sum_rec`, `qTypeBMahonian_sub_rec_of_one_le`, `qTypeBMahonian_symm`, `sum_range_qTypeBMahonian_eq_prod_qInt` | `QMahonianTypeB` | Proved (`\label{qrecb}` index typo repaired; see `## Formalization Notes` #3) |
| Sec 4.2 Thm `\label{pit}` & Props (L1054–1231): $q$-interpretations via paths, partitions, and tilings | `qTypeBMahonian_eq_sum_latticePath`, `qTypeBMahonian_eq_sum_partition`, `coeff_natPolyQTypeBMahonian_eq_card_natPartition`, `qTypeBMahonian_eq_sum_tiling` | `QMahonianTypeB` | Exact, proved |
| Sec 5 Def `\label{dfinv}` & Thm `\label{tmr}` (L1232–1528): Sagan path switching & strong $q$-log-concavity of $i_{B_q}(n, k)$ | `IsValidSwitchCol`, `saganSwitch`, `saganSignedInvolution`, `qTypeBMahonian_mul_sub_eq_signed_sum`, `qTypeBMahonian_strongly_qLogConcave`, `qTypeBMahonian_qLogConcave` | `QLogConcavity` | Proved (`\label{dfinv}` vertical-union phrasing clarified; see `## Formalization Notes` #4) |
| Sec 5 Cor L1529 (L1529–1532): Log-concavity & unimodality of $(i_B(n, k))_{0 \le k \le n^2}$ | `typeBMahonian_mul_le`, `typeBMahonian_isLogConcaveSeq`, `typeBMahonian_isLogConcaveFin`, `typeBMahonian_isUnimodalFin`, `typeBMahonian_isUnimodalFin_real` | `QLogConcavity` | Exact, proved |

# Construction of CCC and ZCCS Through Additive Characters Over Galois Field

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gobinda Ghosh and Sachin Pathak, *Construction of CCC and ZCCS Through
Additive Characters Over Galois Field* (`arXiv:2402.09757v3`).

## Formalization Notes

The notes below record two statement discrepancies identified during the formalization of Gobinda Ghosh
and Sachin Pathak, *Construction of CCC and ZCCS Through Additive Characters Over Galois Field*
(`arXiv:2402.09757v3`), together with compiling Lean counterexamples and amended theorems.

---

### 1. Aperiodic ZCCS Set-Size Bound (Section 2, Lemma 1)

#### Source Statement
In Section 2 (Lemma 1) of `arXiv:2402.09757v3`, an aperiodic $(s, m, l, z)$-ZCCS is stated to
satisfy
$$s \le m \left\lfloor \frac{l}{z} \right\rfloor,$$
with optimality defined by $s = m \lfloor l / z \rfloor$.

#### Discrepancy and Mathematical Resolution
The inequality $s \le m \lfloor l / z \rfloor$ is the set-size upper bound for **periodic** ZCCS.
For **aperiodic** ZCCS (Definition 3 of `arXiv:2402.09757v3`), the tight upper bound of Liu, Guan,
Ng, and Chen (2011) is
$$s \le m \left\lfloor \frac{l + z - 1}{z} \right\rfloor.$$
When $z \mid l$ (which holds for the paper's main construction in Section 4, where $l = n q$ and
$z = q$), $\lfloor (l + z - 1) / z \rfloor = l / z$, so the two bounds agree in Section 4; however,
when $z \nmid l$, an aperiodic $(s, m, l, z)$-ZCCS can strictly exceed $m \lfloor l / z \rfloor$.

#### Compiling Counterexample and Amended Theorems
- **Counterexample (`Papers.arxiv_2402_09757.erratum_lemma1_counterexample` in
  `Papers/arxiv_2402_09757/Preliminaries.lean`)**:
  Let $\omega = e^{2 \pi i / 3}$ and define $s = 3$ sequence sets $\mathbf{D}_0, \mathbf{D}_1,
  \mathbf{D}_2 \in \mathbb{C}^{2 \times 3}$ ($m = 2$ rows, length $l = 3$) by
  $$\mathbf{D}_u = \begin{pmatrix}
    1 & \omega^u & \omega^{2u} \\
    1 & -\omega^u & \omega^{2u}
  \end{pmatrix}, \qquad u \in \{0, 1, 2\}.$$
  Every entry has unit modulus $\lvert D_{u, \nu, i} \rvert = 1$, at $\tau = 0$ we have
  $\Phi(\mathbf{D}_u, \mathbf{D}_v)(0) = 2 \sum_{i = 0}^{2} \omega^{(u - v) i} = 6\,\delta_{u, v}$,
  and at $\tau = 1$ (and hence $\tau = -1$ by conjugate symmetry) we have
  $$\Phi(\mathbf{D}_u, \mathbf{D}_v)(1) =
    (1 \cdot \overline{\omega^v} + \omega^u \cdot \overline{\omega^{2v}}) +
    (1 \cdot \overline{(-\omega^v)} + (-\omega^u) \cdot \overline{\omega^{2v}}) = 0.$$
  Thus $\{\mathbf{D}_0, \mathbf{D}_1, \mathbf{D}_2\}$ is an aperiodic $(3, 2, 3, 2)$-ZCCS with
  $s = 3 > 2 = 2 \lfloor 3 / 2 \rfloor = m \lfloor l / z \rfloor$, while satisfying
  $3 \le 4 = 2 \lfloor (3 + 2 - 1) / 2 \rfloor$.
- **Amended Bounds (`Papers.arxiv_2402_09757.lemma1_repaired`, `lemma1_repaired_of_dvd`,
  and `IsOptimalZCCS` in `Papers/arxiv_2402_09757/Preliminaries.lean`)**:
  Proves $s \le m \lfloor (l + z - 1) / z \rfloor$ for all aperiodic $(s, m, l, z)$-ZCCSs with
  $m, l, z \ge 1$, and recovers $s \le m (l / z)$ whenever $z \mid l$.

---

### 2. Parameter Order in Theorem 2 and Example 2 (Section 4)

#### Source Statement
In Definition 3 (Section 2) of `arXiv:2402.09757v3`, a ZCCS parameter 4-tuple $(s, m, l, z)$ denotes
$s$ code sets, $m$ sequences per set, sequence length $l$, and zero correlation zone (ZCZ) width
$z$. In Section 4:
- Theorem 2 defines $T = \{\psi(G^{\mathbf{c}}_k) : 0 \le k \le q - 1,\, 0 \le c_i \le p_i - 1\}$,
  where $n = \prod_{i = 1}^l p_i$ and each sequence $\psi(G^{\mathbf{c}}_{k, l})$ has length
  $q' = n q$, and states that $T$ forms an optimal $(nq, q, q, nq)$-ZCCS.
- Example 2 sets $p_1 = 2$ and $q = 9$ (sequence length $18$, $9$ sequences per set, $18$ code sets)
  and states that $T$ forms an optimal $(18, 9, 9, 18)$-ZCCS.

#### Discrepancy and Mathematical Resolution
In both Theorem 2 and Example 2, the third coordinate (sequence length $l = nq$) and fourth
coordinate (ZCZ width $z = q$) are transposed in the printed 4-tuple $(s, m, l, z)$:
1. Under Definition 3, an $(nq, q, q, nq)$-ZCCS would have sequence length $l = q$ and ZCZ width
   $z = nq$. For any $n \ge 2$ and $q \ge 1$, the repaired set-size bound gives
   $$s \le q \left\lfloor \frac{q + nq - 1}{nq} \right\rfloor = q \cdot 1 = q < nq,$$
   so no $(nq, q, q, nq)$-ZCCS (and in particular no $(18, 9, 9, 18)$-ZCCS) can exist.
2. In the actual Section 4 construction, each sequence has length $l = nq$ ($l = 18$ in Example 2)
   and zero correlation zone width $z = q$ ($z = 9$ in Example 2), consistent with Table 1
   (`Length: np^r`, `Users: np^r`, `ZCZ: p^r`) and with Figure 3 of `arXiv:2402.09757v3` (which
   shows $\mathrm{AACF}(0) = 162 = 9 \times 18$, vanishing auto-correlation for $1 \le \lvert \tau
   \rvert \le 8$, and nonzero boundary peaks $\mathrm{AACF}(\pm 9) = 81$ at $\lvert \tau \rvert = 9$).

#### Compiling Disproofs and Amended Theorems
- **Impossibility Disproofs (`Papers/arxiv_2402_09757/ZCCSConstruction.lean`)**:
  - `Papers.arxiv_2402_09757.erratum_theorem2_impossible`: proves that for all $n \ge 2$ and
    $q \ge 1$, no $(nq, q, q, nq)$-ZCCS exists.
  - `Papers.arxiv_2402_09757.erratum_example2_impossible`: proves $\neg \exists \mathbf{D},\;
    \mathrm{IsZCCS}\,18\,9\,9\,18\,\mathbf{D}$.
  - `Papers.arxiv_2402_09757.example2_boundary_autocorr` and `erratum_example2_seq_not_zcz18`:
    prove that on the constructed length-$18$ sequence set `example2CodeSet`, the auto-correlation
    at shift $\tau = 9$ equals $\pm 81$ (norm $81 \neq 0$), so its ZCZ width is $9$ rather than $18$.
- **Amended Theorems (`Papers/arxiv_2402_09757/ZCCSConstruction.lean`)**:
  - `Papers.arxiv_2402_09757.theorem2_zccs` and `theorem2_optimal_zccs`: prove that the Section 4
    code set $T$ forms an optimal aperiodic $(nq, q, nq, q)$-ZCCS.
  - `Papers.arxiv_2402_09757.example2_optimal_zccs`: proves that Example 2 forms an optimal
    aperiodic $(18, 9, 18, 9)$-ZCCS.

## Source & Attribution

- **Title**: *Construction of CCC and ZCCS Through Additive Characters Over Galois Field*
- **Author(s)**: Gobinda Ghosh, Sachin Pathak
- **Copyright**: Copyright © 2024 Gobinda Ghosh, Sachin Pathak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09757 (`arXiv:2402.09757v3`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Formalization Summary

This development formalizes the definitions, constructions, main theorems, concrete finite-field
examples, and parameter-family remarks of `arXiv:2402.09757v3` in Lean 4 using standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Aperiodic Correlations, ZCCS Set-Size Bounds, and Finite-Field Characters (Section 2)**:
   - Aperiodic cross-correlation (`accf`), aperiodic auto-correlation (`aacf`), and code-set
     aperiodic cross-correlation sum (`codeSetACCS`), together with predicates for aperiodic
     $(s, m, l, z)$-ZCCS (`IsZCCS`), $(n, n, l)$-CCC (`IsCCC`), and tight aperiodic ZCCS
     optimality (`IsOptimalZCCS`).
   - Absolute trace expansion $\mathrm{Tr}_{GF(p^r)/GF(p)}(c) = \sum_{i = 0}^{r - 1} c^{p^i}$
     (`algebraMap_trace_eq_sum_pow_of_finrank`), additive characters $\chi_b(c) =
     \exp(2\pi i \, \mathrm{Tr}(bc) / p)$ (`gfAddChar`), the canonical character identity
     $\chi_b(c) = \chi_1(bc)$ (`gfAddChar_eq_canonical`), and additive character orthogonality
     (`gfAddChar_sum_mul_star_eq_ite`).
2. **Complete Complementary Codes Over $GF(p^r)$ (Section 3, Theorem 1 & Example 1)**:
   - Primitive-element ordering $a(0) = 0$, $a(i) = \alpha^{i - 1}$ (`gfEnum`, `gfEnumEquiv`) and
     phase sequences $S_{k,l}(i) = \omega_p^{(\mathbf{k} \cdot \mathbf{i}) + \mathrm{Tr}(a(i)a(l))}$
     (`cccEntry`, `cccSeq`, `cccCode`, `cccCodeSet`).
   - Proof that $S = \{\psi(S_k) : 0 \le k < p^r\}$ is a unimodular $(p^r, p^r, p^r)$-CCC for any
     finite field of cardinality $p^r$ and any primitive element $\alpha \in GF^*(p^r)$
     (`theorem1_ccc`), plus unconditional existence over `GaloisField p r` (`theorem1_exists_ccc`)
     and explicit instantiation for $p = 3, r = 2$ on
     $\mathbb{F}_3[x]/\langle x^2 + x + 2 \rangle$ (`Example1Field`, `example1_ccc`).
3. **Optimal Z-Complementary Code Sets via Mixed-Radix Phase Modulation (Section 4, Theorem 2,
   Example 2 & Remark 1)**:
   - Mixed-radix extension $G^{\mathbf{c}}_{k,l}(i') = S_{k,l}(i) \prod_{m = 0}^{L - 1}
     \omega_{p_m}^{c_m i_m}$ of length $n p^r$ where $n = \prod_{m = 0}^{L - 1} p_m$
     (`zccsBlockWeight`, `zccsSeq`, `zccsCode`, `zccsCodeSet`).
   - Sub-block correlation decomposition (`codeSetACCS_zccsCode_of_pos_lt`), zero-shift
     orthogonality (`codeSetACCS_zccsCode_zero`), repaired optimality as an $(nq, q, nq, q)$-ZCCS
     (`theorem2_zccs`, `theorem2_optimal_zccs`), existence for arbitrary positive integers $n \ge 1$
     (`theorem2_exists_optimal_zccs_of_pos`), explicit instantiation for $p = 3, r = 2, p_1 = 2$
     yielding an optimal $(18, 9, 18, 9)$-ZCCS (`example2_optimal_zccs`) with boundary
     auto-correlation $\pm 81$ at $\tau = 9$ (`example2_boundary_autocorr`), and Remark 1 special
     cases (`remark1_three_mul_two_pow`, `remark1_prod_primes_mul_two_pow`,
     `remark1_pos_mul_two_pow`).

### Source Statement Discrepancies & Repairs

Two statement discrepancies in `arXiv:2402.09757v3` are documented in detail in
`## Formalization Notes` together with compiling counterexamples and amended theorems:

1. **Lemma 1 (Section 2)**: states the periodic ZCCS upper bound $s \le m \lfloor l / z \rfloor$
   for aperiodic ZCCSs. Formalized in amended form via the tight Liu–Guan–Ng–Chen aperiodic bound
   $s \le m \lfloor (l + z - 1) / z \rfloor$ (`lemma1_repaired`), matching $s \le m (l / z)$
   whenever $z \mid l$ (`lemma1_repaired_of_dvd`), alongside a compiling unimodular $(3, 2, 3, 2)$-ZCCS
   counterexample (`erratum_lemma1_counterexample`).
2. **Theorem 2 and Example 2 (Section 4)**: transpose the sequence length $l = nq$ and ZCZ width
   $z = q$ in their 4-tuple parameter notation $(s, m, l, z)$ from Definition 3, printing
   $(nq, q, q, nq)$ and $(18, 9, 9, 18)$ (whereas Table 1 and Figures 3–4 report length $nq = 18$
   and ZCZ width $q = 9$). Impossibility of the transposed parameter tuples is proved in
   `erratum_theorem2_impossible`, `erratum_example2_impossible`, and
   `erratum_example2_seq_not_zcz18`, and the repaired constructions are proved in
   `theorem2_optimal_zccs` (`(nq, q, nq, q)`-ZCCS) and `example2_optimal_zccs` (`(18, 9, 18, 9)`-ZCCS).

## Module Map

| Source Section (`arXiv:2402.09757v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers.arxiv_2402_09757` | Re-exports all paper modules |
| Section 2, Definitions 1–3 | `Papers.arxiv_2402_09757.Preliminaries` | `accf`, `aacf`, `codeSetACCS`, `IsZCCS`, `IsCCC`, `IsOptimalZCCS` |
| Section 2, Lemma 1 (repaired + counterexample) | `Papers.arxiv_2402_09757.Preliminaries` | `lemma1_repaired`, `lemma1_repaired_of_dvd`, `erratum_lemma1_counterexample` |
| Section 2.1, Trace & Additive Characters | `Papers.arxiv_2402_09757.Preliminaries` | `gfAddChar`, `gfAddChar_eq_exp`, `gfAddChar_eq_canonical`, `gfAddChar_sum_mul_star_eq_ite`, `algebraMap_trace_eq_sum_pow_of_finrank` |
| Section 3, Eq. (4) & Theorem 1 | `Papers.arxiv_2402_09757.CCCConstruction` | `gfEnum`, `gfEnumEquiv`, `cccEntry`, `cccSeq`, `cccCode`, `cccCodeSet`, `theorem1_ccc`, `theorem1_exists_ccc` |
| Section 3, Example 1 & Figs. 1–2 | `Papers.arxiv_2402_09757.CCCConstruction` | `example1Poly`, `Example1Field`, `example1Alpha`, `example1_ccc`, `example1_ccc_of_root` |
| Section 4, Theorem 2 (repaired + disproof) | `Papers.arxiv_2402_09757.ZCCSConstruction` | `zccsBlockWeight`, `zccsSeq`, `zccsCode`, `zccsCodeSet`, `codeSetACCS_zccsCode_of_pos_lt`, `codeSetACCS_zccsCode_zero`, `theorem2_zccs`, `theorem2_optimal_zccs`, `theorem2_exists_optimal_zccs_of_pos`, `erratum_theorem2_impossible` |
| Section 4, Example 2 & Figs. 3–4 | `Papers.arxiv_2402_09757.ZCCSConstruction` | `example2Primes`, `example2CodeSet`, `example2_optimal_zccs`, `example2_boundary_autocorr`, `erratum_example2_impossible`, `erratum_example2_seq_not_zcz18` |
| Section 4, Remark 1 & Table 1 | `Papers.arxiv_2402_09757.ZCCSConstruction` | `remark1_three_mul_two_pow`, `remark1_prod_primes_mul_two_pow`, `remark1_pos_mul_two_pow` |

## Building and Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2402_09757
```

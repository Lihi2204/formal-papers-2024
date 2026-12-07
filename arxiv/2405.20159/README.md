# Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus (`arXiv:2405.20159v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Siki Wang and Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of
One-hole Torus*, `arXiv:2405.20159v2` (`Draft10_punctured_torus.tex`;
published in *Experimental Mathematics*, DOI: `10.1080/10586458.2025.2483946`).

Below we document eight minor typographical and boundary-condition discrepancies noticed in the
compiled `arXiv:2405.20159v2` manuscript during formalization, together with their repaired
statements and formal counterexamples in `Papers.arxiv_2405_20159` over
`LaurentPolynomial ℤ` ($\mathbb{Z}[A, A^{-1}]$) with `A = LaurentPolynomial.genericUnit ℤ`.

---

### 1. Example 2.6 (`Draft10_punctured_torus.tex`, line 287): Sign of Exponent on $\binom{6}{3}_T$

- **Source statement (`arXiv:2405.20159v2`, line 287)**:
  $$D\begin{pmatrix} 10 & 0 \\ 4 & 1 \end{pmatrix} = A^{-2} \begin{pmatrix} 8 \\ 3 \end{pmatrix}_T + A^{-6} [2]_{A^4} \begin{pmatrix} 6 \\ 3 \end{pmatrix}_T + A^{-4} [2]_{A^4} \begin{pmatrix} 4 \\ 1 \end{pmatrix}_T + A^2 (\eta + [4]_{A^4}) \begin{pmatrix} 2 \\ 1 \end{pmatrix}_T.$$
- **Note**: The exponent of $A$ on the second term $[2]_{A^4} \binom{6}{3}_T$ is $+6$, not
  $-6$. In the recursion step expressing $D\binom{10\ 0}{4\ 1}$ from
  $A^2 \binom{2}{1}_T \cdot D\binom{8\ 0}{3\ 1}$, the $\binom{4}{2}_T$ summand of
  $D\binom{8\ 0}{3\ 1}$ carries coefficient $A^4 [2]_{A^4}$, and multiplying by $A^2 \binom{2}{1}_T$
  produces $A^6 [2]_{A^4} \binom{6}{3}_T$ (yielding Laurent polynomial $A^8 + A^4$, which satisfies
  Bousseau–Queffelec positivity, whereas $A^{-6}[2]_{A^4} = A^{-4} + A^{-8}$ does not).
- **Lean formalization**:
  - Repaired evaluation: `Papers.arxiv_2405_20159.ex_10401_corrected`
    (`Papers/arxiv_2405_20159/ClosedFormulasExtra.lean`).
  - Counterexample to printed RHS over $\mathbb{Z}[A, A^{-1}]$:
    `Papers.arxiv_2405_20159.ex_10401_source_typo_counterexample`
    (`Papers/arxiv_2405_20159/ClosedFormulasExtra.lean`).

---

### 2. Lemma 3.2 (`Draft10_punctured_torus.tex`, line 355): Displayed Matrix Entries

- **Source statement (`arXiv:2405.20159v2`, line 355)**:
  For $\phi = \begin{pmatrix} a & c \\ b & d \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$,
  $$\phi_*\left(D\begin{pmatrix} p & r \\ q & s \end{pmatrix}\right) = D\left(\phi_* \begin{pmatrix} p & r \\ q & s \end{pmatrix}\right) = D\begin{pmatrix} a p + c q & c r + d s \\ a r + c s & b r + d s \end{pmatrix}.$$
- **Note**: Under the action $\phi_* \binom{u}{v} = \binom{a u + c v}{b u + d v}$ defined
  three lines earlier (line 351), the matrix product
  $\begin{pmatrix} a & c \\ b & d \end{pmatrix} \begin{pmatrix} p & r \\ q & s \end{pmatrix}$ has
  top-right entry $a r + c s$ and bottom-left entry $b p + d q$; in the final displayed matrix on
  line 355, the top-right entry is printed as $c r + d s$ and the bottom-left entry as $a r + c s$.
- **Lean formalization**:
  - Exact equivariance identity: `Papers.arxiv_2405_20159.sl2Act_discrepancy`
    (`Papers/arxiv_2405_20159/Defs.lean`).
  - Counterexample to the literal displayed entries at
    $\phi = I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ and $(p, q, r, s) = (2, 1, 0, 1)$
    over $\mathbb{Z}[A, A^{-1}]$: `Papers.arxiv_2405_20159.dehn_source_typo_counterexample`
    (`Papers/arxiv_2405_20159/Defs.lean`).

---

### 3. Remark 4.4 (`Draft10_punctured_torus.tex`, lines 709–710): $S$-Chebyshev Expression for $D\binom{p\ 0}{1\ 1}$

- **Source statement (`arXiv:2405.20159v2`, lines 709–710)**:
  $$D\begin{pmatrix} p & 0 \\ 1 & 1 \end{pmatrix} = \sum_{k=0}^{\lfloor p/2 \rfloor} A^{-(p - 2k)} \begin{pmatrix} p - 2k \\ 0 \end{pmatrix}_S.$$
- **Note**: Because $\binom{m}{0}_T = \binom{m}{0}_S - \binom{m-2}{0}_S$ for $m \ge 2$ while
  Proposition 4.1 has quantum-integer weights $[k]_{A^4}$ (with $[0]_{A^4} = 0$
  killing the $k = 0$ term), the unweighted sum on line 710 includes a nonzero $k = 0$ summand
  $A^{-p} \binom{p}{0}_S$. At $p = 2$, $D\binom{2\ 0}{1\ 1} = 1$, whereas the displayed RHS equals
  $A^{-2} \binom{2}{0}_S + 1 = A^{-2}\left(\binom{2}{0}_T + 1\right) + 1 \neq 1$.
- **Lean formalization**:
  - Counterexample at $p = 2$ over $\mathbb{Z}[A, A^{-1}]$:
    `Papers.arxiv_2405_20159.remark_S_chebyshev_counterexample`
    (`Papers/arxiv_2405_20159/ClosedFormulasExtra.lean`).

---

### 4. Algorithm 1 (`Draft10_punctured_torus.tex`, lines 855–862): $q_1 = 0, s_1 \ge 2$ Branch and Inverse Mapping Class

- **Source statement (`arXiv:2405.20159v2`, lines 855–862)**:
  Step 2 applies $\phi \in \mathrm{SL}(2, \mathbb{Z})$ so that
  $\phi_* D\binom{p\ r}{q\ s} = D\binom{p_1\ 0}{q_1\ s_1}$ with $0 \le q_1 < p_1$, and line 857
  states: *"If $q_1 = 0$, Return $0$."* Lines 860–862 then return $D\binom{p_1\ 0}{q_2\ s_1}$ or
  $\mathrm{opp}\left(D\binom{p_1\ 0}{q_2\ s_1}\right)$ without applying $\phi_*^{-1}$.
- **Note**:
  1. When $q_1 = 0$ and $s_1 = 1$, $D\binom{p_1\ 0}{0\ 1} = 0$ by Proposition 2.9.
     However, when $\gcd(r, s) = s_1 \ge 2$ and $q_1 = 0$, $D\binom{p_1\ 0}{0\ s_1}$ is in general
     nonzero: by the formula on line 559, $D\binom{2\ 0}{0\ 2} = [2]_{A^4} \cdot 1 = (A^2 + A^{-2}) \cdot 1 \neq 0$.
  2. Because $\phi_* D\binom{p\ r}{q\ s} = D\binom{p_1\ 0}{q_1\ s_1}$, recovering
     $D\binom{p\ r}{q\ s}$ itself requires applying $\phi_*^{-1}$ at the end of Step 2.
- **Lean formalization**:
  - Repaired Algorithm 1 (`q₁ = 0 ∧ s₁ ≤ 1` returns `0`, `q₁ = 0 ∧ s₁ ≥ 2` runs Algorithm 3, and
    `coordSL2 γ⁻¹` pulls the result back): `Papers.arxiv_2405_20159.alg1Discrepancy` and
    `Papers.arxiv_2405_20159.alg1Discrepancy_correct` (`Papers/arxiv_2405_20159/AlgorithmSpec.lean`).
  - Counterexample at $(p, q, r, s) = (2, 0, 0, 2)$ over $\mathbb{Z}[A, A^{-1}]$:
    `Papers.arxiv_2405_20159.alg1_q1_zero_s1_ge_two_erratum`
    (`Papers/arxiv_2405_20159/AlgorithmSpec.lean`).

---

### 5. Algorithm 2 (`Draft10_punctured_torus.tex`, line 909): Index Shift $m - 1$ vs. $m$

- **Source statement (`arXiv:2405.20159v2`, lines 907–912)**:
  *"For $m = n + 2, \ldots, p$: compute $D\binom{1\ m}{0\ n-1}$, $D\binom{1\ m}{0\ n}$, and
  $D\binom{1\ m}{0\ n+1}$ using Lemma 3.8; compute $D\binom{m\ 0}{n\ 1}$ using Corollary 3.3."*
- **Note**: Corollary 3.3 has left-hand side
  $D\binom{p+1\ 0}{q\ 1}$, so when computing $D\binom{m\ 0}{n\ 1}$ one substitutes $p = m - 1$ and
  $q = n$, which uses the three auxiliary terms $D\binom{1\ m-1}{0\ n-1}$, $D\binom{1\ m-1}{0\ n}$,
  and $D\binom{1\ m-1}{0\ n+1}$ (as written in the commented-out draft equations on lines 914–916).
- **Lean formalization**:
  - Repaired dynamic-programming recurrence and exactness proof:
    `Papers.arxiv_2405_20159.alg2Table` and `Papers.arxiv_2405_20159.alg2Discrepancy_correct`
    (`Papers/arxiv_2405_20159/AlgorithmSpec.lean`).

---

### 6. Remark 5.2 (`Draft10_punctured_torus.tex`, line 1025): Second-Coordinate Bound $q - 2$ vs. $|b| \le q - 1$

- **Source statement (`arXiv:2405.20159v2`, line 1025)**:
  *"when $p \ge 2, q \ge 1$, we have the discrepancy
  $D\binom{p\ 0}{q\ 1} = \sum_{a, b} c_{ab} \binom{a}{b}_T$ where the sum is taken over
  $0 \le a \le p - 2$ and $0 \le b \le q - 2$."*
- **Note**: In the proof of Proposition 5.1 (line 974), the induction
  bound is $\binom{p - 2}{q - 1}$ (and negative second slope coordinates can also appear when
  $a > 0$, so $|b| \le q - 1$). At $(p, q) = (3, 2)$, Proposition 4.2 gives
  $D\binom{3\ 0}{2\ 1} = A \binom{1}{1}_T$, whose unique basis term has $b = 1 > 2 - 2 = 0$.
- **Lean formalization**:
  - Tight support theorem ($a \le p - 2$ and $|b| \le q - 1$):
    `Papers.arxiv_2405_20159.discrepancy_mem_coordSpan_0_1` and
    `Papers.arxiv_2405_20159.boundedMTCoords_alg2Discrepancy`
    (`Papers/arxiv_2405_20159/CoordOps.lean`, `Papers/arxiv_2405_20159/AlgorithmSpec.lean`).
  - Counterexample at $(p, q) = (3, 2)$ over $\mathbb{Z}[A, A^{-1}]$:
    `Papers.arxiv_2405_20159.remark_L1025_bound_counterexample`
    (`Papers/arxiv_2405_20159/AlgorithmSpec.lean`).

---

### 7. Proof of Proposition 5.4 (`Draft10_punctured_torus.tex`, line 1066): Negative Second Slope Coordinates

- **Source statement (`arXiv:2405.20159v2`, line 1066)**:
  Writes $D\binom{p\ 0}{q\ s} = \sum_{0 \le m \le p - 2,\; 0 \le n \le q + s - 1} c_{mn} \binom{m}{n}_T$
  with $0 \le n$.
- **Note**: In the half-plane basis $\mathcal{M}_T$ ($m > 0$, or $m = 0$ and
  $n \ge 0$), multiplying by $\binom{0}{1}_T$ in Corollary 3.4 shifts the second slope coordinate
  to $n - 1$, which can be negative when $m > 0$ (e.g., for $(p, q, s) = (3, 1, 2)$,
  $D\binom{3\ 0}{1\ 2} = \binom{1}{1}_T + A^{-2} \binom{1}{-1}_T + A^4 \binom{1}{1}_T =
  (1 + A^4)\binom{1}{1}_T + A^{-2}\binom{1}{-1}_T$ has coefficient $A^{-2} \neq 0$ at slope
  $(1, -1)$). Replacing $0 \le n \le q + s - 1$ by $|n| \le q + s - 1$ preserves both the induction
  step and the $O(p q)$ term-count bound in Proposition 5.5.
- **Lean formalization**:
  - Repaired support theorem ($0 \le m \le p - 2$ and $|n| \le q + s - 1$):
    `Papers.arxiv_2405_20159.discrepancy_mem_coordSpan_0_s` and
    `Papers.arxiv_2405_20159.boundedMTCoords_alg3Discrepancy`
    (`Papers/arxiv_2405_20159/CoordOps.lean`, `Papers/arxiv_2405_20159/AlgorithmSpec.lean`).
  - Counterexample at $(p, q, s) = (3, 1, 2)$ over $\mathbb{Z}[A, A^{-1}]$:
    `Papers.arxiv_2405_20159.proof_L1066_negative_slope_counterexample`
    (`Papers/arxiv_2405_20159/AlgorithmSpec.lean`).

---

### 8. Proof of Proposition 5.5 (`Draft10_punctured_torus.tex`, line 1114): Typo $A^{n-1}$ vs. $A^{-n}$

- **Source statement (`arXiv:2405.20159v2`, lines 1111–1116)**:
  $$\begin{pmatrix} 1 \\ 0 \end{pmatrix}_T \cdot D\begin{pmatrix} p & 0 \\ q - 1 & 1 \end{pmatrix} = \sum c_{mn}\left(A^n \begin{pmatrix} m + 1 \\ n \end{pmatrix}_T + A^{n - 1} \begin{pmatrix} m - 1 \\ n \end{pmatrix}_T + \eta D\begin{pmatrix} 1 & m \\ 0 & n \end{pmatrix}\right).$$
- **Note**: By equation (1) with determinant
  $\left|\begin{smallmatrix} 1 & m \\ 0 & n \end{smallmatrix}\right| = n$, the coefficient of
  $\binom{m - 1}{n}_T = \binom{1 - m}{0 - n}_T$ (up to sign of the pair) is $A^{-n}$ (as correctly
  written on line 1007), rather than $A^{n - 1}$. This typo does not affect the support or
  complexity bound of Proposition 5.5.
- **Lean formalization**:
  - Exact coordinate multiplication subroutines using $A^{-n}$:
    `Papers.arxiv_2405_20159.coordMulLeft10` / `Papers.arxiv_2405_20159.evalMT_coordMulLeft10`
    (`Papers/arxiv_2405_20159/AlgorithmSpec.lean`) and
    `Papers.arxiv_2405_20159.slopeMulLeft10` / `Papers.arxiv_2405_20159.evalSlope_slopeMulLeft10`
    (`Papers/arxiv_2405_20159/SlopeCoords.lean`).

## Source & Attribution

- **Title**: *Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus*
- **Author(s)**: Siki Wang, Helen Wong
- **Copyright**: Copyright © 2024 Siki Wang, Helen Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20159 (`arXiv:2405.20159v2`); DOI: https://doi.org/10.1080/10586458.2025.2483946; *Experimental Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, closed-form discrepancy formulas, recursive
algorithms, coordinate support bounds, and polynomial-time complexity theorems of
`arXiv:2405.20159v2` (`Draft10_punctured_torus.tex`) in Lean 4 inside
`namespace Papers.arxiv_2405_20159`.

All declarations are verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms.

### Underlying Algebraic Structures

The formalization states its definitions and theorems on the shared Kauffman bracket skein algebra
structures in `PaperLib/KnotTheory/PuncturedTorusSkein/` and
`PaperLib/Topology/KnotTheory/TorusSkein/Algebra.lean`, together with `TauCeti` Laurent
polynomials and `Mathlib` Chebyshev polynomials and $\mathrm{SL}(2, \mathbb{Z})$ matrices:

- `KnotTheory.PuncturedTorusSkein R A`: the Kauffman bracket skein algebra $K_A(\Sigma_{1,1})$ of
  the punctured / one-hole torus (Bullock–Przytycki cyclic presentation over any commutative ring
  $R$ with invertible parameter $A \in R^\times$), equipped with central shifted boundary element
  `eta A` ($\eta = \partial + A^2 + A^{-2}$), Chebyshev-threaded torus curves `torusCurve A p q`
  ($\binom{p}{q}_T$) and `torusCurvePrime A p q` ($\binom{p}{q}_{T'}$), the free $R$-module basis
  `mtBasis A` ($\mathcal{M}_T = \{1\} \cup \{\eta^k \binom{p}{q}_T\}$), exact $\eta$-division
  `divEta`, the $\mathrm{SL}(2, \mathbb{Z})$ mapping class group action `sl2Act A`, and the
  symmetries `oppHom`, `reflHom`, and `revEquiv`.
- `KnotTheory.TorusSkein R A`: the Frohman–Gelca skein algebra $K_A(\Sigma_{1,0})$ of the closed
  torus, connected via the surjective puncture-filling algebra homomorphism `fillPunctureAlgHom A`
  whose kernel is generated by $\eta$.
- `LaurentPolynomial ℤ` and `LaurentPolynomial.genericUnit ℤ`: the universal coefficient ring
  $\mathbb{Z}[A, A^{-1}]$ and its canonical conjugation `laurentConj` ($A \mapsto A^{-1}$).

---

## Module Overview & Source Correspondence

| Lean Module | Source Section (`Draft10_punctured_torus.tex`) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_20159/Defs.lean` | Sections 2–3 (lines 175–452) | Closed- and holed-torus examples (`ex_closed_21_01`, `ex_curve_22`, `ex_holed_21_01`), $\eta$-divisibility of the Frohman–Gelca defect (`frohmanGelca_divisible_by_eta`, Proposition 2.4), the Frohman–Gelca discrepancy `discrepancy` (Definition 2.5, equation (1)), base cases (`discrepancy_eq_zero_of_det_le_one`, `discrepancy_2_0_0_1`, `discrepancy_2_1_0_1`, `discrepancy_p_0_0_1`), the five-term Recursion Rule (`recursion_rule`, Theorem 3.1), $\mathrm{SL}(2, \mathbb{Z})$ equivariance (`sl2Act_discrepancy`, Lemma 3.2), specialized recursions (`discrepancy_one_recursion`, `discrepancy_s_recursion`), and `tw` / `opp` / `rev` identities (`tw_discrepancy`, `opp_discrepancy`, `rev_discrepancy`, `discrepancy_1_0_p_q_eq_rev_tw`, `discrepancy_1_0_p_q_eq_rev_tw_zpow`). |
| `Papers/arxiv_2405_20159/ClosedFormulas.lean` | Section 4 (lines 461–678) | Quantum integers `qInt A k` ($[k]_{A^4}$), closed-form discrepancy formulas `discrepancy_p_1_0_1` (Proposition 4.1), `discrepancy_p_p_add_1_0_1` (equation (2)), `discrepancy_p_p_sub_1_0_1` (equation (3)), `discrepancy_p_neg_1_0_1` (equation (4)), `discrepancy_p_0_0_2` (line 559), and the mod-$6$ formula `discrepancy_p_2_0_1` (Proposition 4.2). |
| `Papers/arxiv_2405_20159/ClosedFormulasExtra.lean` | Section 2 (lines 286–289) & Section 4 (lines 681–712) | Closed-form formula `discrepancy_2q_q_0_1` (Proposition 4.3), evaluation of $D\binom{10\ 0}{4\ 1}$ (`ex_10401_corrected`, Example 2.6), and the $S$-Chebyshev family `torusCurveS` with `remark_S_chebyshev_counterexample`. |
| `Papers/arxiv_2405_20159/CoordOps.lean` | Section 5 (lines 838–1070) | Coordinate representation `MTCoords R`, linear/equivariant coordinate operators (`coordMulEta`, `coordSL2`, `coordTwPow`, `coordRev`, `coordOpp`, `coordRefl`), `BoundedMTCoords`, and mathematical support bounds `discrepancy_mem_coordSpan_0_1` and `discrepancy_mem_coordSpan_0_s`. |
| `Papers/arxiv_2405_20159/AlgorithmSpec.lean` | Section 5 (lines 845–1070) | Dynamic-programming subroutines `alg2Table`, `alg2Discrepancy` (Algorithm 2), `alg3Discrepancy` (Algorithm 3), and `alg1Discrepancy` (Algorithm 1), together with exact correctness (`alg2Discrepancy_correct`, `alg3Discrepancy_correct`, `alg1Discrepancy_correct`) and tight coordinate support bounds. |
| `Papers/arxiv_2405_20159/SlopeCoords.lean` | Section 5 (lines 1005, 1108–1118) | Slope-grouped $R[\eta]$-coordinate representation `SlopeCoords R` (`HalfPlane →₀ R[X]`), `slopeToMTCoords` / `mtToSlopeCoords` conversions, `BoundedSlopeCoords`, non-expansive mapping-class operations, and slope-grouped DP subroutines `slopeAlg2Table`, `slopeAlg2Discrepancy`, `slopeAlg3Run`, `slopeAlg3Discrepancy` proved equivalent to `evalMT` / `alg2Table` / `alg3Discrepancy`. |
| `Papers/arxiv_2405_20159/DiscrepancyComplexity.lean` | Section 5 (lines 1084–1130) | Positive-quadrant logarithmic Euclidean reduction `fastEuclidSL2` ($\le 2\lfloor\log_2(\min(|r|,|s|)+1)\rfloor + 4$ steps) and `posEuclidGCDWithSteps`, slope-grouped Algorithm 1 execution `slopeFastAlg1Discrepancy` / `fastAlg1Discrepancy`, explicit operation/space counters (`alg2TableOps`, `alg2TableSpace`, `alg3LoopOps`, `alg3LoopSpace`, `alg1Ops`, `alg1Space`), and `proposition_complexity` / `proposition_complexity_pos` (Proposition 5.5, $O(|ps - rq|^6)$). |
| `Papers/arxiv_2405_20159/MulticurveBasis.lean` | Section 1–2 & Section 5 | Unthreaded torus links `torusLink`, multicurves `Multicurve` with topological intersection number `Multicurve.intersectionNumber`, the free $R$-module multicurve basis `mBasis`, and division-free Chebyshev-to-multicurve coordinate conversion `mtToMCoords` in $O(I^5)$ operations. |
| `Papers/arxiv_2405_20159/Complexity.lean` | Section 1 (lines 133–135) & Section 5 | Slope-grouped shared-table reduced torus-link product `slopeReducedTorusLinkMulMT` / `reducedTorusLinkMulMT`, fast multicurve multiplication algorithm `multicurveMulM`, exact correctness `multicurveMulM_correct`, and `theorem_algthm` / `theorem_algthm_pos` (Theorem 1.1, $O(i(m, m')^6)$). |
| `Papers/arxiv_2405_20159/ComputableCoords.lean` | Section 5 (lines 1005, 1084–1130) | Intrinsic writer-pair cost monad `ExecM` (`ExecCost.ops`, `ExecCost.space`), computable `List R` polynomials `CompPoly` and `CompSlope R`, $O(1)$-bucket array deduplication `dedupSlopeBox`, and computable mapping-class/symmetry operators. |
| `Papers/arxiv_2405_20159/ComputableMCoords.lean` | Section 1–2 & Section 5 | Computable `CompMT R` and `CompM R` list representations, $O(1)$-bucket deduplication `dedupMBox`, precomputed Chebyshev, Pascal, and $\alpha$-power tables, and `compSlopeToMT`. |
| `Papers/arxiv_2405_20159/ComputableMTToM.lean` | Section 1–2 & Section 5 | Computable $\mathcal{M}_T \to \mathcal{M}$ basis conversion `compMTToM` in $O(I^5)$ intrinsic operations and space, together with computable `compSL2M` and `compShiftPeripheral`. |
| `Papers/arxiv_2405_20159/ComputableAlg2.lean` | Section 5 (lines 895–1130) | Computable `ExecM`-instrumented Algorithm 2 table lookups and single-curve multiplication subroutines (`compMulLeft10`, `compMulRight01Row`, `Alg2TableInv`). |
| `Papers/arxiv_2405_20159/ComputableAlg2DP.lean` | Section 5 (lines 895–1130) | Computable `ExecM`-instrumented Algorithm 2 DP table builder (`execAlg2Table`) and `execAlg2Discrepancy` with intrinsic $O((P+1)^3(Q+1)^3)$ operation and $O((P+1)^2(Q+1)^2)$ space bounds. |
| `Papers/arxiv_2405_20159/ComputableAlg1.lean` | Section 5 (lines 845–1130) | Computable `ExecM`-instrumented Algorithm 3 (`execAlg3Discrepancy`) and Algorithm 1 (`execFastAlg1Discrepancy`), proving `execProposition_complexity` and `execProposition_complexity_pos` (Proposition 5.5, intrinsic `ExecM` $O(|ps - rq|^6)$ time and space). |
| `Papers/arxiv_2405_20159/ComputableComplexity.lean` | Section 1 (lines 133–135) & Section 5 | Computable `ExecM`-instrumented fast multicurve multiplication (`execReducedTorusLinkMulMT`, `execMulticurveMulM`), proving `execTheorem_algthm` and `execTheorem_algthm_pos` (Theorem 1.1, intrinsic `ExecM` $O(i(m, m')^6)$ time and space with `posEuclidGCDWithSteps` charged in `ExecM` and `fastEuclidSL2Steps` preprocessing steps bounded logarithmically). |

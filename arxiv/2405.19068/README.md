# Primitive Normal Pairs with Prescribed Traces over Finite Fields (`arXiv:2405.19068v1`)

Lean 4 formalization of the definitions, verified algebraic and analytic lemmas, sieve and divisor
bounds, and statement-discrepancy counterexamples from *Primitive normal pairs with prescribed
traces over finite fields* (`arXiv:2405.19068v1`). **Important:** Theorem 1.2 and the
associated universal $(a, b) \in \mathbb{F}_q^2$ existence criteria (Inequality (3.3),
Lemma 4.2, Theorem 4.3, Lemma 5.2) are refuted at $a = 0$ or $b = 0$ because
every normal element has nonzero trace (`IsNormalElement.trace_ne_zero`), alongside independent
refutations of Equation (2.2), Lemma 2.2, Section 3 Case II, strict $W(t) < D t^{1/\nu}$,
and Lemma 5.3 (see `## Refuted Key Results` and `## Formalization Notes`).

## Formalization Notes

This file documents statement discrepancies encountered while formalizing Shikhamoni Nath, Arpan
Chandra Mazumder, and Dhiren Kumar Basnet, *Primitive normal pairs with prescribed traces over
finite fields* (`arXiv:2405.19068v1`, `main.tex`). Every item below
refers to compiled LaTeX in `main.tex` and is accompanied by a machine-checked counterexample
theorem in `namespace Papers.arxiv_2405_19068` proved strictly under standard Lean axioms.

### 1. Typographical Summand Argument in the $g$-Free Indicator Formula (Equation (2.2), `main.tex:159`)

- **Source statement (`main.tex:159`, `arXiv:2405.19068v1`)**: For a monic divisor $g \mid x^m - 1$
  over $\mathbb{F}_q$, Equation (2.2) prints
  $$\eta_g(\epsilon) = \frac{\Phi(g)}{q^{\deg(g)}} \sum_{h \mid g} \frac{\mu'(g)}{\Phi(g)} \sum_{\mathrm{Ord}(\psi) = h} \psi(\epsilon),$$
  using $g$ rather than the summation variable $h$ inside $\mu'(\cdot) / \Phi(\cdot)$.
- **Formalization & counterexample**: `Papers.arxiv_2405_19068.not_literal_cfg` (`Indicators.lean`)
  verifies over $F = \mathbb{F}_2$ and $E = \mathbb{F}_4$ ($m = 2$, $g = X^2 - 1$, where
  $X^2 - 1 = (X + 1)^2$ is non-squarefree so $\mu'(g) = 0$) at an $(X^2 - 1)$-free element
  $\alpha \in \mathbb{F}_4$ that the literal printed formula (`gFreeCharLiteral`) evaluates to
  $0 \ne 1$. Replacing $\mu'(g)/\Phi(g)$ by $\mu'(h)/\Phi(h)$ yields the intended Vinogradov
  indicator formula, proved in full generality as `Papers.arxiv_2405_19068.gFreeChar_eq_indicator`.

### 2. Pole-Count Definition of $l_2$ in the Mixed Rational Character Sum Bound (Lemma 2.2, `main.tex:183-188`)

- **Source statement (`main.tex:183-188`, `arXiv:2405.19068v1`)**: Lemma 2.2 (citing
  Castro and Moreno, *Proc. Amer. Math. Soc.* **128** (2000), 2529–2537, Theorem 2) defines $l_2$
  as the number of finite poles of $f$ that are *poles or zeroes* of $g$, and bounds the mixed sum
  by $(\deg(g)_\infty + l_0 + l_1 - l_2 - 2)\sqrt{q^m}$.
- **Discrepancy**: In Castro and Moreno (2000), $l_2$ counts only finite poles of $f$ that are
  *poles* of $g$ (accounting for shared poles counted in both $l_0$ and $l_1$). Including zeroes of
  $g$ in $l_2$ over-subtracts $1$ at every finite pole of $f$ where $g$ vanishes.
- **Formalization & counterexample**: Over $\mathbb{F}_7$ with the quadratic character $\chi$,
  canonical additive character $\psi$, $f(X) = 1 / (X (X - 1))$, and $g(X) = 3 X / (X - 1)$, the pole
  $X = 0$ of $f$ is a zero of $g$, giving $\deg(g)_\infty = 1$, $l_1 = 1$, $l_2 = 2$, and $l_0 = 2$
  (affine) or $l_0 = 3$ (projective on $\mathbb{P}^1(\overline{\mathbb{F}_7})$). The RHS of Lemma
  2.2 is $0$ (affine) or $\sqrt{7} \approx 2.6458$ (projective), whereas the character
  sum has norm $> 2.7 > \sqrt{7}$. Both readings are refuted by
  `Papers.arxiv_2405_19068.not_lemma2_castroMoreno` and
  `Papers.arxiv_2405_19068.not_lemma2_castroMoreno_projective` (`ExponentialSums.lean`), with
  joint hypothesis non-vacuity proved in `Papers.arxiv_2405_19068.lemma2_hypotheses_nonvacuous`.

### 3. Canonical Extension Additive Character Shift, $\mathbb{F}_q$-Order, and Section 3 Case II (`main.tex:218, 241, 268, 270, 279`)

- **Trace-shift identity (`main.tex:218`)**: Expanding $\tau_a(\epsilon)\tau_b(f(\epsilon))$ inside
  $N_{f,a,b}$ introduces $\psi_0(u\,\mathrm{Tr}(\epsilon)) = \widehat{\psi}(u\epsilon)$, shifting the
  outer additive character to $\psi_1' = \psi_1 \cdot \widehat{\psi}_u$ with $u \in \mathbb{F}_q$
  (rather than multiplying the existing character value by $u$); the exact shift formula is proved
  in `Papers.arxiv_2405_19068.charSum_eq_traceShift` (`CharacterExpansion.lean`).
- **$\mathbb{F}_q$-order of $\widehat{\psi}$ and Case II (`main.tex:241, 268, 270, 279`)**: Line 241
  states $\mathrm{Ord}(\widehat{\psi}) = x^m - 1$. Because $\widehat{\psi}(x^q) =
  \psi_0(\mathrm{Tr}(x^q)) = \psi_0(\mathrm{Tr}(x)) = \widehat{\psi}(x)$, the Frobenius polynomial
  $x - 1$ annihilates $\widehat{\psi} \cdot u$ for every $u \in \mathbb{F}_q^\times$, so
  $\mathrm{Ord}_{\mathbb{F}_q}(\widehat{\psi} \cdot u) = x - 1$
  (`Papers.arxiv_2405_19068.charFqOrder_canonExtAddChar_mulShift`; literal $x^m - 1$ refuted for
  $m \ge 2$ by `Papers.arxiv_2405_19068.not_fqOrder_canonExtAddChar_eq_X_pow_sub_one`). In Case II
  (`main.tex:264-270`), when $\psi_1 = \widehat{\psi}_{-u}$ and $\psi_2 = \mathbf{1}$ (so $g_1$ is
  divisible by $x - 1$, e.g. $g_1 = x^m - 1$), $F_2(X) = (u X + v) - u X = v$ is constant and is
  therefore of Artin–Schreier form $h^p - h + \beta$ even with $\psi_1 \ne \mathbf{1}$; the claim on
  lines 268–270 that this forces $\psi_1 = \psi_2 = \mathbf{1}$ is refuted by
  `Papers.arxiv_2405_19068.not_caseII_artinSchreier_implies_trivial_orders`, and the resulting
  summary bound $|\chi_{f,a,b}(\chi_1,\chi_2,\psi_1,\psi_2)| \le (2n+1)q^{m/2}$ on line 279 fails
  at $a = 0$ (where $|\chi_{f,0,b}(\mathbf{1},\mathbf{1},\widehat{\psi}_{-u},\mathbf{1})| =
  q^m - |S|$), as proved by `Papers.arxiv_2405_19068.not_charSum_bound_main` (joint non-vacuity:
  `Papers.arxiv_2405_19068.charSum_bound_hypotheses_nonvacuous`).

### 4. Relative-Trace Zero Obstruction in the Sufficient Condition (Inequality (3.3), `main.tex:288`)

- **Source statement (`main.tex:287-289`, `arXiv:2405.19068v1`)**: For $m \ge 5$, $f \in
  \mathcal{R}_{q^m}^n$, and *any* $a, b \in \mathbb{F}_q$, Inequality (3.3) claims that
  $q^{m/2 - 2} > (2n + 1) W(q^m - 1)^2 W(x^m - 1)^2$ implies the existence of a primitive normal
  pair $(\epsilon, f(\epsilon))$ with $\mathrm{Tr}_{E/F}(\epsilon) = a$ and
  $\mathrm{Tr}_{E/F}(f(\epsilon)) = b$.
- **Discrepancy**: For any normal element $\epsilon \in \mathbb{F}_{q^m}$ over $\mathbb{F}_q$, the
  Galois conjugates $\{\epsilon^{q^i}\}_{i=0}^{m-1}$ form an $\mathbb{F}_q$-basis of
  $\mathbb{F}_{q^m}$, so their sum $\mathrm{Tr}_{\mathbb{F}_{q^m}/\mathbb{F}_q}(\epsilon)$ is a
  sum of basis vectors with coefficients $1$ and is strictly nonzero (`IsNormalElement.trace_ne_zero`).
  Hence $N_{f,a,b}(q^m - 1, q^m - 1, x^m - 1, x^m - 1) = 0$ whenever $a = 0$ or $b = 0$; in the
  character expansion this cancellation comes precisely from the $(\chi_1,\chi_2,\psi_1,\psi_2) =
  (\mathbf{1},\mathbf{1},\widehat{\psi}_{-u},\mathbf{1})$ and
  $(\mathbf{1},\mathbf{1},\mathbf{1},\widehat{\psi}_{-v})$ terms omitted in Case II above.
- **Formalization & counterexample**: Refuted over $\mathbb{F}_2$ ($m = 32$, $n = 1$,
  $f(X) = 1 / (X - 1)$, where $(2n+1) W(2^{32}-1)^2 W(X^{32}-1)^2 = 3 \cdot 32^2 \cdot 2^2 =
  12288 < 2^{14} = 16384$) by `Papers.arxiv_2405_19068.not_suff_condition`
  (`CharacterExpansion.lean`), paired with `Papers.arxiv_2405_19068.suff_condition_hypotheses_nonvacuous`.

### 5. Sieve Error-Term Bound (Lemma 4.2, `main.tex:302-311`)

- **Source statement (`main.tex:302-311`, `arXiv:2405.19068v1`)**: Lemma 4.2 asserts
  $|N_{f,a,b}(p d, d, g, g) - \theta(p) N_{f,a,b}(d, d, g, g)| \le (2n+1)\theta(d)^2\Theta(g)^2
  \theta(p) q^{m/2 + 2}$ and the analogous bound for irreducible $h \mid x^m - 1$ with $h \nmid g$.
- **Discrepancy**: In addition to inheriting the Case II character-sum omission when $x - 1 \mid g$
  (or $h = x - 1$) and $a = 0$, the multiplicative factor on the difference $N(p d) - \theta(p) N(d)$
  is $1 - \theta(p) = 1/p$ rather than $\theta(p) = 1 - 1/p$.
- **Formalization & counterexample**: Refuted over $\mathbb{F}_2$ ($m = 10$, $d = 1$, $p = 3$,
  $g = X - 1$, $n = 1$, $f(X) = 1 / (X - 1)$, $a = b = 0$) by
  `Papers.arxiv_2405_19068.not_sieve2_bound` (`PrimeSieve.lean`), paired with
  `Papers.arxiv_2405_19068.sieve2_hypotheses_nonvacuous`.

### 6. Prime-Sieve Sufficient Condition (Theorem 4.3, Inequality (4.1), `main.tex:314-324`)

- **Source statement (`main.tex:314-324`, `arXiv:2405.19068v1`)**: Theorem 4.3 claims
  that if $l > 0$ and $q^{m/2 - 2} > (2n+1) W(d)^2 W(g)^2 \Lambda$, then
  $N_{f,a,b}(q^m - 1, q^m - 1, x^m - 1, x^m - 1) > 0$ for all $a, b \in \mathbb{F}_q$ (with line 317
  additionally omitting the factor $2$ before $\sum_{i=1}^s q^{-\deg h_i}$ in the printed formula for
  $l$, although line 334 uses $2$ in the proof).
- **Formalization & counterexample**: Because $N_{f,0,0}(q^m - 1, q^m - 1, x^m - 1, x^m - 1) = 0$
  identically, both the literal ($c = 1$) and intended ($c = 2$) definitions of $l$ are refuted over
  $\mathbb{F}_2$ ($m = 32$, $n = 1$, $f(X) = 1 / (X - 1)$, $d = (2^{32} - 1)/65537$, $g = X^{32} - 1$)
  by `Papers.arxiv_2405_19068.not_psieve_theorem` and
  `Papers.arxiv_2405_19068.not_psieve_theorem_intended_l` (`PrimeSieve.lean`), paired with
  `Papers.arxiv_2405_19068.psieve_hypotheses_nonvacuous`.

### 7. Boundary Case $t = 1$ in the Square-Free Divisor Bound (`main.tex:356-358`)

- **Source statement (`main.tex:356-358`, `arXiv:2405.19068v1`)**: Theorem 5.1 states the strict
  inequality $W(t) < D \cdot t^{1/\nu}$ for every positive integer $t$ and $\nu > 0$, where $D$ is
  the product of $2 / p^{1/\nu}$ over primes $p < 2^\nu$.
- **Discrepancy**: When $\nu \le 1$ (so no prime satisfies $p < 2^\nu$, giving the empty product
  $D = 1$) and $t = 1$, $W(1) = 1 = D \cdot 1^{1/\nu}$, so strict inequality fails at the boundary.
- **Formalization & repair**: The strict statement is refuted at $\nu = 1, t = 1$ by
  `Papers.arxiv_2405_19068.not_sqfreeDivCount_strict_lt` (`DivisorBounds.lean`), while the sharp
  non-strict inequality $W(t) \le D \cdot t^{1/\nu}$ holds for all $t \ge 1$ and $\nu > 0$
  (`Papers.arxiv_2405_19068.sqfreeDivCount_le_D_mul_rpow`), and the strict inequality
  $W(N - 1) < D \cdot N^{1/\nu}$ holds for all $N \ge 2$ (`main.tex:360-368`, proved as
  `Papers.arxiv_2405_19068.sqfreeDivCount_sub_one_lt_D_mul_rpow` and specialized to prime-free
  coprime factors $N = q^m$ in `Papers.arxiv_2405_19068.divisorBound_pow_sub_one_le`).

### 8. Polynomial Irreducible-Factor Ratio Bound (Lemma 5.3, `main.tex:475-484`)

- **Source statement (`main.tex:475-484`, `arXiv:2405.19068v1`)**: For $q = 5^k$, $m' > 4$
  (implicitly $\gcd(m', 5) = 1$), $\bar{m} = \gcd(q - 1, m')$, $M'$ the number of distinct monic
  irreducible factors of $x^{m'} - 1$ over $\mathbb{F}_q$, and $e = \mathrm{ord}_{m'}(q)$, Lemma
  5.3 (citing Cohen, Oliveira e Silva, and Trudgian, *J. Number Theory* **157**
  (2015), 334–349) asserts $\delta = M' / e \le 1/2$ ($m' = 2\bar{m}$), $\le 3/8$ ($m' = 4\bar{m}$),
  $\le 13/36$ ($m' = 6\bar{m}$), and $\le 1/3$ otherwise (printing $m$ for $m'$ in the bullets).
- **Discrepancy**: In Cohen, Oliveira e Silva, and Trudgian (2015, Lemma 4.1), $\delta(q, m')$ is
  the *degree-weighted* ratio $(\deg(\mathrm{rad}(x^{m'}-1)) - \dots) / m'$ or bounds only the count
  of factors of degree *equal* to $e$ after sieving out smaller-degree cyclotomic factors, rather
  than the total number $M'$ of all irreducible factors of $x^{m'} - 1$ divided by $e$.
  - At $k = 1, m' = 6$ ($q = 5$, $\bar{m} = \gcd(4, 6) = 2$, so $6 \notin \{2\bar{m}, 4\bar{m},
    6\bar{m}\}$): $e = \mathrm{ord}_6(5) = 2$, while $x^6 - 1 = (x - 1)(x + 1)(x^2 + x + 1)
    (x^2 - x + 1)$ over $\mathbb{F}_5$ has $M' = 4$ irreducible factors, giving
    $M' / e = 4 / 2 = 2 > 1/3$.
  - Even under the stronger Section 5 Case II hypotheses $m' \nmid q^2 - 1$ and $e > 2$: at
    $k = 1, m' = 9$ ($q = 5$, $9 \nmid 24$, $\bar{m} = 1$, $e = \mathrm{ord}_9(5) = 6 > 2$),
    $x^9 - 1 = (x - 1)(x^2 + x + 1)(x^6 + x^3 + 1)$ over $\mathbb{F}_5$ has $M' = 3$, giving
    $M' / e = 3 / 6 = 1/2 > 1/3$.
- **Formalization & counterexamples**: Refuted in both forms by
  `Papers.arxiv_2405_19068.not_lemma_delbound` and
  `Papers.arxiv_2405_19068.not_lemma_delbound_ord_gt_two` (`NumericalSieve.lean`), paired with
  `Papers.arxiv_2405_19068.lemma_delbound_hypotheses_nonvacuous`. Note that the companion Lemma
  5.3 of Sharma, Rani, and Tiwari (`main.tex:487-490`) *is* mathematically sound and is proved in
  full generality as `Papers.arxiv_2405_19068.sharmaRaniTiwari_lemma53` and
  `Papers.arxiv_2405_19068.sharmaRaniTiwari_lemma53_literal_l`.

### 9. Main Theorem (Theorem 1.2, `main.tex:108-110`) and $k \ge 3$ Lemma (Lemma 5.2, `main.tex:408-410`)

- **Source statements (`main.tex:108-110, 408-410`, `arXiv:2405.19068v1`)**: Lemma 5.2
  asserts $(5^k, m) \in \mathcal{A}_5^4$ for all $k \ge 3$ and $m \ge 9$, and Theorem 1.2
  asserts that for $q = 5^k$, $m \ge 9$, any $f \in \mathcal{R}_{q^m}^n$, and *any* $a, b \in
  \mathbb{F}_q$ (outside 12 listed pairs with $k \in \{1, 2\}$), there exists a primitive normal
  pair $(\epsilon, f(\epsilon))$ with $\mathrm{Tr}_{\mathbb{F}_{q^m}/\mathbb{F}_q}(\epsilon) = a$
  and $\mathrm{Tr}_{\mathbb{F}_{q^m}/\mathbb{F}_q}(f(\epsilon)) = b$. (In addition, Theorem
  1.2 states an arbitrary degree sum $n$ in its hypothesis while the Section 5 numerical
  computations specialize to $n = 4$, and line 514 identifies $(5, 16)$ as a possible exception not
  included in the 12 pairs on lines 109–110.)
- **Discrepancy**: Taking $k = 3, m = 9$ ($q = 125$, $(125, 9)$ outside the 12 listed pairs),
  $n = 4$, $f(X) = 1 / (X^3 (X - 1)) \in \mathcal{R}_{5^{27}}^4$, and $a = 0, b = 1$, no normal
  element $\epsilon \in \mathbb{F}_{5^{27}}$ over $\mathbb{F}_{5^3}$ can satisfy
  $\mathrm{Tr}_{\mathbb{F}_{5^{27}}/\mathbb{F}_{5^3}}(\epsilon) = 0$.
- **Formalization & counterexamples**: Refuted at $k = 3, m = 9, n = 4$ by
  `Papers.arxiv_2405_19068.not_lemma_kg3`, `Papers.arxiv_2405_19068.not_mainTheorem_degSum_four`,
  and `Papers.arxiv_2405_19068.not_mainTheorem` (`NumericalSieve.lean`), paired with the joint
  non-vacuity witnesses `Papers.arxiv_2405_19068.lemma_kg3_hypotheses_nonvacuous` and
  `Papers.arxiv_2405_19068.standingHypotheses_nonvacuous`. The intermediate Section 5 numerical
  elimination paragraphs (`main.tex:406, 411-417, 419-471, 491-524`) strictly depend on the refuted
  sufficient criteria Inequality (3.3), Theorem 4.3, and Lemma 5.3 to assert universal
  $(a, b) \in \mathbb{F}_q^2$ pair existence and are omitted accordingly.

## Source & Attribution

- **Title**: *Primitive normal pairs with prescribed traces over finite fields*
- **Authors**: Shikhamoni Nath, Arpan Chandra Mazumder, and Dhiren Kumar Basnet
- **Copyright**: Copyright © 2024 Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet
  (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2405.19068 (`arXiv:2405.19068v1`, `math.NT`, submitted 29 May
  2024; source files in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2405_19068.lean` and
  `Papers/arxiv_2405_19068/*.lean`) and accompanying documentation (`README.md` and `## Formalization Notes`)
  are an AI-generated formalization adapted from the preprint `arXiv:2405.19068v1`, translating
  its mathematical definitions, statements, proofs, and statement-discrepancy analyses into Lean 4.
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1–5 of `arXiv:2405.19068v1` strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), including the Section 1 background theorem
`Papers.arxiv_2405_19068.primitiveNormalBasis` (`main.tex:85-86`, calling the unconditional
theorem `FiniteField.exists_isPrimitiveRoot_and_isNormalElement` proved in
`PaperLib.FieldTheory.Finite.PrimitiveNormalBasis`), all indicator-character formulas, the
Cochrane–Pinner rational multiplicative character sum bound, the Section 3 character expansion and
$F$-order identities, the Section 4 sieve inequality, the Section 5 square-free divisor bounds and
Sharma–Rani–Tiwari prime-sieve bound, and every counterexample and joint hypothesis non-vacuity
witness.

Because any normal element $\alpha \in E$ over $F$ satisfies $\mathrm{Tr}_{E/F}(\alpha) \ne 0$, no
primitive normal pair $(\epsilon, f(\epsilon))$ can realize trace $a = 0$ or $b = 0$. Consequently,
Theorem 1.2 (`main.tex:108-110`) and the intermediate universal $(a, b) \in \mathbb{F}_q^2$
criteria (Inequality (3.3), Lemma 4.2, Theorem 4.3, Lemma 5.2) do not hold as stated
at $a = 0$ or $b = 0$. In addition, independent statement discrepancies in Equation (2.2),
Lemma 2.2, Section 3 Case II and its summary character-sum bound, the strict
divisor-count inequality $W(t) < D t^{1/\nu}$, and Lemma 5.3 are formalized with
explicit counterexamples (and sharp repairs where valid); see `## Formalization Notes`.

## Verified Definitions and Sound Results

- **Rational function class $\mathcal{R}_{q^m}^n$ and pair predicates** (`Defs.lean`, `PrimeSieve.lean`):
  `Papers.arxiv_2405_19068.InRqm`, `Papers.arxiv_2405_19068.HasPrescribedTracePair`,
  `Papers.arxiv_2405_19068.InAPn`, non-constancy lemmas (`InRqm.denom_natDegree_pos`,
  `InRqm.ne_zero`, `InRqm.num_ne_zero`), and the infinite family
  $1 / (X^k (X - 1)) \in \mathcal{R}_{|E|}^{k+1}$ (`Papers.arxiv_2405_19068.inRqm_inv_X_pow_mul_X_sub_one`,
  `Papers.arxiv_2405_19068.inRqm_four_inv_X_cubed_mul_X_sub_one`).
- **Primitive Normal Basis Theorem, $e$-free / $g$-free characterizations, and Vinogradov indicators**
  (`Indicators.lean`):
  `Papers.arxiv_2405_19068.primitiveNormalBasis` (`main.tex:85-86`),
  `Papers.arxiv_2405_19068.isPrimitiveRoot_iff_isMFree` (`main.tex:139`),
  `Papers.arxiv_2405_19068.isNormalElement_iff_isGFree` (`main.tex:156`),
  `Papers.arxiv_2405_19068.canonAddChar_eq_exp` and
  `Papers.arxiv_2405_19068.existsUnique_mulShift_canonAddChar` (`main.tex:128-132`),
  `Papers.arxiv_2405_19068.eFreeChar_eq_indicator` (Equation (2.1), `main.tex:141-143`),
  `Papers.arxiv_2405_19068.gFreeChar_eq_indicator` (repaired Equation (2.2), `main.tex:159`), and
  `Papers.arxiv_2405_19068.traceChar_eq_indicator` (Equation (2.3), `main.tex:166-173`).
- **Cochrane–Pinner rational multiplicative character sum bound** (`ExponentialSums.lean`):
  `Papers.arxiv_2405_19068.cochranePinner_ratFunc_bound` (Lemma 2.1,
  `main.tex:177-181`).
- **Character expansion of $N_{f,a,b}(e_1,e_2,g_1,g_2)$ and $F$-order identities**
  (`CharacterExpansion.lean`):
  `Papers.arxiv_2405_19068.countPairs_pos_iff_hasPrescribedTracePair`,
  `Papers.arxiv_2405_19068.countPairs_eq_sum_indicators`,
  `Papers.arxiv_2405_19068.countPairs_eq_charExpansion` (Section 3 character expansion of $N_{f,a,b}$, `main.tex:205-214`),
  `Papers.arxiv_2405_19068.canonAddChar_trace_eq_canonExtAddChar`,
  `Papers.arxiv_2405_19068.charSum_eq_traceShift` (repairing `main.tex:218`),
  `Papers.arxiv_2405_19068.charFqOrder_canonExtAddChar_mulShift` (proving
  $\mathrm{Ord}_F(\widehat{\psi} \cdot u) = X - 1$ for $u \in F^\times$), and
  `Papers.arxiv_2405_19068.caseIII_F1_pow_implies_d_eq_one` (`main.tex:276`).
- **Prime-sieve inequality, square-free divisor bounds, and Sharma–Rani–Tiwari bound**
  (`PrimeSieve.lean`, `DivisorBounds.lean`, `NumericalSieve.lean`):
  `Papers.arxiv_2405_19068.sieve1_ineq` (Lemma 4.1, `main.tex:294-300`),
  `Papers.arxiv_2405_19068.sqfreeDivCount_le_D_mul_rpow` ($W(t) \le D t^{1/\nu}$, repairing `<`
  at `main.tex:356-358`),
  `Papers.arxiv_2405_19068.sqfreeDivCount_sub_one_lt_D_mul_rpow` ($W(N - 1) < D N^{1/\nu}$,
  justifying `main.tex:360-368` and Table 1),
  `Papers.arxiv_2405_19068.divisorBound_pow_sub_one_le`,
  `Papers.arxiv_2405_19068.polySqfreeDivCount_le_two_pow` ($W(g) \le 2^{\deg g}$), and
  `Papers.arxiv_2405_19068.sharmaRaniTiwari_lemma53` /
  `Papers.arxiv_2405_19068.sharmaRaniTiwari_lemma53_literal_l` ($\Lambda \le 2m'$,
  `main.tex:487-490`).

## Refuted Key Results

All disproof theorems below are proved strictly under standard Lean axioms under all standing and
local hypotheses of the source statements, paired with public joint non-vacuity witnesses; full
mathematical explanations appear in `## Formalization Notes`.

1. **Theorem 1.2 (`main.tex:108-110`, `arXiv:2405.19068v1`)**:
   Refuted by `Papers.arxiv_2405_19068.not_mainTheorem` and
   `Papers.arxiv_2405_19068.not_mainTheorem_degSum_four` (joint hypothesis non-vacuity:
   `Papers.arxiv_2405_19068.standingHypotheses_nonvacuous`); see `## Formalization Notes` §9.
2. **Lemma 5.2 (`main.tex:408-410`, `arXiv:2405.19068v1`)**:
   Refuted by `Papers.arxiv_2405_19068.not_lemma_kg3` (joint hypothesis non-vacuity:
   `Papers.arxiv_2405_19068.lemma_kg3_hypotheses_nonvacuous`); see `## Formalization Notes` §9.
3. **Lemma 5.3 (`main.tex:475-484`, `arXiv:2405.19068v1`)**:
   Refuted by `Papers.arxiv_2405_19068.not_lemma_delbound` and
   `Papers.arxiv_2405_19068.not_lemma_delbound_ord_gt_two` (joint hypothesis non-vacuity:
   `Papers.arxiv_2405_19068.lemma_delbound_hypotheses_nonvacuous`); see `## Formalization Notes` §8.
4. **Theorem 4.3 (Inequality (4.1), `main.tex:314-324`, `arXiv:2405.19068v1`)**:
   Refuted for both the literal and intended definitions of $l$ by
   `Papers.arxiv_2405_19068.not_psieve_theorem` and
   `Papers.arxiv_2405_19068.not_psieve_theorem_intended_l` (joint hypothesis non-vacuity:
   `Papers.arxiv_2405_19068.psieve_hypotheses_nonvacuous`); see `## Formalization Notes` §6.
5. **Lemma 4.2 (`main.tex:302-311`, `arXiv:2405.19068v1`)**:
   Refuted by `Papers.arxiv_2405_19068.not_sieve2_bound` (joint hypothesis non-vacuity:
   `Papers.arxiv_2405_19068.sieve2_hypotheses_nonvacuous`); see `## Formalization Notes` §5.
6. **Section 3 Case II, summary character-sum bound, and sufficient condition (Inequality (3.3),
   `main.tex:241, 268, 270, 279, 288`, `arXiv:2405.19068v1`)**:
   Refuted by `Papers.arxiv_2405_19068.not_fqOrder_canonExtAddChar_eq_X_pow_sub_one`,
   `Papers.arxiv_2405_19068.not_caseII_artinSchreier_implies_trivial_orders`,
   `Papers.arxiv_2405_19068.not_charSum_bound_main` (non-vacuity:
   `Papers.arxiv_2405_19068.charSum_bound_hypotheses_nonvacuous`), and
   `Papers.arxiv_2405_19068.not_suff_condition` (non-vacuity:
   `Papers.arxiv_2405_19068.suff_condition_hypotheses_nonvacuous`); see `## Formalization Notes` §3–§4.
7. **Lemma 2.2 (`main.tex:183-188`, `arXiv:2405.19068v1`)**:
   Refuted for both affine and projective $l_0$ conventions by
   `Papers.arxiv_2405_19068.not_lemma2_castroMoreno` and
   `Papers.arxiv_2405_19068.not_lemma2_castroMoreno_projective` (joint hypothesis non-vacuity:
   `Papers.arxiv_2405_19068.lemma2_hypotheses_nonvacuous`); see `## Formalization Notes` §2.
8. **Equation (2.2) (`main.tex:159`, `arXiv:2405.19068v1`)**:
   Literal printed formula refuted by `Papers.arxiv_2405_19068.not_literal_cfg` and repaired by
   `Papers.arxiv_2405_19068.gFreeChar_eq_indicator`; see `## Formalization Notes` §1.
9. **Theorem 5.1 (`main.tex:356-358`, `arXiv:2405.19068v1`)**:
   Strict inequality $W(t) < D t^{1/\nu}$ refuted at $t = 1$ by
   `Papers.arxiv_2405_19068.not_sqfreeDivCount_strict_lt` and repaired by
   `Papers.arxiv_2405_19068.sqfreeDivCount_le_D_mul_rpow` and
   `Papers.arxiv_2405_19068.sqfreeDivCount_sub_one_lt_D_mul_rpow`; see `## Formalization Notes` §7.

**Downstream results not formalized (depend on refuted Inequality (3.3), Theorem 4.3,
Lemma 5.3, and Lemma 5.2)**: the Section 5 numerical elimination steps and Table 2
pair-membership conclusions for $k \ge 48$, $3 \le k \le 47$, and $k \in \{1, 2\}$ Cases I–II
(`main.tex:406, 411-417, 419-471, 491-524`), which invoke Inequality (3.3), Theorem 4.3, and
Lemma 5.3 to assert $(5^k, m) \in \mathcal{A}_5^4$ and deduce Theorem 1.2.

## Module Structure

| Module | Description |
| :--- | :--- |
| `Papers/arxiv_2405_19068.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2405_19068/Defs.lean` | Foundational predicates (`InRqm`, `HasPrescribedTracePair`, `InAPn`), arithmetic/polynomial totient and Möbius functions, indicator sums, `exclSet`, `countPairs`, and `charSum` |
| `Papers/arxiv_2405_19068/Indicators.lean` | Section 1–2 indicator identities (`primitiveNormalBasis`, `isPrimitiveRoot_iff_isMFree`, `isNormalElement_iff_isGFree`, `eFreeChar_eq_indicator`, `gFreeChar_eq_indicator`, `traceChar_eq_indicator`) and `not_literal_cfg` |
| `Papers/arxiv_2405_19068/ExponentialSums.lean` | Cochrane–Pinner multiplicative character sum bound (`cochranePinner_ratFunc_bound`) and Castro–Moreno misquotation counterexamples (`not_lemma2_castroMoreno`, `not_lemma2_castroMoreno_projective`) |
| `Papers/arxiv_2405_19068/CharacterExpansion.lean` | Section 3 character expansion (`countPairs_eq_charExpansion`, `charSum_eq_traceShift`), $F$-order of $\widehat{\psi}$, Case III implication, and refutations of Case II, summary character bound, and Inequality (3.3) |
| `Papers/arxiv_2405_19068/PrimeSieve.lean` | Section 4 prime-sieve inequality (`sieve1_ineq`), rational-function family $1 / (X^k (X - 1)) \in \mathcal{R}_{|E|}^{k+1}$, and refutations of Lemma 4.2 and Theorem 4.3 |
| `Papers/arxiv_2405_19068/DivisorBounds.lean` | Section 5 square-free divisor bounds (`sqfreeDivCount_le_D_mul_rpow`, `sqfreeDivCount_sub_one_lt_D_mul_rpow`, `divisorBound_pow_sub_one_le`, `polySqfreeDivCount_le_two_pow`) and `not_sqfreeDivCount_strict_lt` |
| `Papers/arxiv_2405_19068/NumericalSieve.lean` | Sharma–Rani–Tiwari bound (`sharmaRaniTiwari_lemma53`) and refutations of Lemma 5.3, Lemma 5.2, and Theorem 1.2 |

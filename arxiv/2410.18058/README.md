# On the Heine Binomial Operators (`arXiv:2410.18058v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Orozco López, *On the Heine Binomial Operators*,
`arXiv:2410.18058v1` (2024).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Ronald Orozco López, *On the Heine Binomial Operators*, `arXiv:2410.18058v1`
(`main.tex`) under standard Lean axioms. Standard analytic domain
hypotheses implicit in basic hypergeometric series manipulations (such as $\lVert a b \rVert < 1$
and nonvanishing $q$-Pochhammer denominators) are made explicit quietly in the theorem signatures
and are not listed below. Each item below concerns a compiled equation whose printed form fails on
interior real parameters satisfying all standing and local hypotheses of the paper, accompanied by
a compiling counterexample in `Papers/arxiv_2410_18058/Errata.lean` and the amended statement
proved in the main modules.

---

### 1. Basic Hypergeometric Argument Sign in $\mathrm{e}_q(z)$ (`main.tex`, `L109`)

- **Compiled source (`arXiv:2410.18058v1`, Section 1, `L106–110`)**:
  $$\mathrm{e}_q(z) = \sum_{n=0}^\infty \frac{z^n}{(q; q)_n} = {}_1\phi_0(0; -; q, -z) = \frac{1}{(z; q)_\infty}.$$
- **Note**: In Gasper–Rahman notation (`L92–99`), ${}_1\phi_0(0; -; q, w) = \sum_{n=0}^\infty \frac{w^n}{(q; q)_n} = \frac{1}{(w; q)_\infty}$ (since $1 + s - r = 0$). Writing $-z$ in the basic hypergeometric argument evaluates to $(-z; q)_\infty^{-1}$ rather than $(z; q)_\infty^{-1}$ whenever $z \ne 0$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum1_qExpLittle_neg_z` (`Errata.lean`, at $q = 1/2, z = 1/2 \in \mathbb{R}$).
- **Formalized statement**: `Papers.arxiv_2410_18058.qExpLittle_eq_basicHypergeom` (`Defs.lean`), proving $\mathrm{e}_q(z) = {}_1\phi_0(0; -; q, z)$.

---

### 2. Typographical Exponent $a^q$ in the Subtractive $q$-Pochhammer Shift (`main.tex`, `L122`)

- **Compiled source (`arXiv:2410.18058v1`, Section 1, `L122`)**:
  $$(a; q)_{n - k} = \frac{(a; q)_n}{(a^q q^{1 - n}; q)_k} (-q a^{-1})^k q^{\binom{k}{2} - n k}.$$
- **Note**: Reversing the upper $k$ factors of $(a; q)_n = (a; q)_{n-k} (a q^{n-k}; q)_k$ yields $(a^{-1} q^{1 - n}; q)_k$ in the denominator rather than $(a^q q^{1 - n}; q)_k$ (compare Gasper–Rahman (I.11)). At $q = 1/2, a = 1/2, n = 2, k = 1$, the LHS equals $1/2$ whereas the printed RHS evaluates to $(-3/2)/(1 - \sqrt{2})$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum2_eqn_iden3_aq` (`Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2410_18058.qPochhammer_sub_eq_repaired` (`Defs.lean`), replacing $a^q$ by $a^{-1}$ for $k \le n$, $a \ne 0$, $q \ne 0$, and $(a^{-1} q^{1-n}; q)_k \ne 0$.

---

### 3. Extra Factor $q^{k(n-k)}$ in the Iterated $q$-Leibniz Formula (`main.tex`, `L130`)

- **Compiled source (`arXiv:2410.18058v1`, Section 1, `L130`)**:
  $$D_q^n\{f(x) g(x)\} = \sum_{k=0}^n q^{k(n-k)} \begin{bmatrix} n \\ k \end{bmatrix}_q D_q^k\{f(x)\} D_q^{n-k}\{g(q^k x)\}.$$
- **Note**: When $D_q^{n-k} g$ is evaluated at the shifted point $q^k x$, the iterated $q$-Leibniz identity carries no $q^{k(n-k)}$ prefactor; if instead $D_q^{n-k}$ differentiates the rescaled function $t \mapsto g(q^k t)$ at $x$, the chain rule introduces $q^{k(n-k)}$ inside the derivative, requiring the compensating factor $q^{-k(n-k)}$ (note that later proofs in `L269–270`, `L323–325`, `L454–455`, and `L496–497` write $q^{m(m-k)} = q^{-m(k-m)}$ and apply the rescaled-function convention). Under the literal evaluated-at-$q^k x$ reading with $q^{k(n-k)}$, at $q = 1/2, n = 2, f = g = \mathrm{id}, x = 1$ the LHS is $3/8$ while the RHS is $3/16$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum3_eqn_leibniz` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2410_18058.chenLiuDeriv_leibniz_repaired` (evaluated at $q^k x$, no prefactor) and `Papers.arxiv_2410_18058.chenLiuDeriv_leibniz_comp_repaired` (differentiating $t \mapsto g(q^k t)$ at $x$, prefactor $q^{-k(n-k)}$) in `Defs.lean`.

---

### 4. Omitted $(-1)^k q^{\binom{k}{2}}$ Factor in Theorem 3 and Its $\mathrm{T}(b D_q)$ Limit (`main.tex`, `L216–251`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 3, `L219–226`, `L231–239`, `L244–251`)**:
  States $\mathrm{H}_n(b D_q)\{(a x; q)_\infty\} = (a x; q)_\infty {}_2\phi_1(q^n, 0; -a x; q, a b)$ (with lower parameter $+a x$ on `L236` and ${}_2\phi_1(0, 0; a x; q, a b)$ for $\mathrm{T}(b D_q)$ on `L244`).
- **Note**: Line `L231` substitutes $D_q^k\{(a x; q)_\infty\} = a^k (a x q^k; q)_\infty$, omitting the sign and quadratic $q$-power $(-1)^k q^{\binom{k}{2}}$ from $D_q^k\{(a t; q)_\infty\}(x) = (-a)^k q^{\binom{k}{2}} (a q^k x; q)_\infty$. In Gasper–Rahman convention (`L92–99` and `L113–116`), ${}_2\phi_1$ has $(1 + s - r) = 0$ whereas ${}_1\phi_1$ carries the factor $(-1)^k q^{\binom{k}{2}}$ (`1 + s - r = 1`), and the lower parameter from $(a x q^k; q)_\infty = (a x; q)_\infty / (a x; q)_k$ is $+a x$ rather than $-a x$.
- **Lean counterexamples**: `Papers.arxiv_2410_18058.erratum4_thm3_zero` (disproving both $-a x$ and $+a x$ ${}_2\phi_1$ forms at $q = 1/2, n = 1, a = b = 1/2, x = 0$) and `Papers.arxiv_2410_18058.erratum4_thm3_nonzero` (at $x = 1/2$) in `Errata.lean`.
- **Amended statements**: `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_eq_tsum` (general series), `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_repaired` ($(a x; q)_\infty {}_1\phi_1(q^n; a x; q, a b)$), `Papers.arxiv_2410_18058.chenExpOp_qPochhammerInf_repaired`, and `Papers.arxiv_2410_18058.tendsto_heineBinomialOp_qPochhammerInf_repaired` in `KernelActions.lean`.

---

### 5. Parameter Typo $b^l \to d^l$ and Omitted $(-1)^{l-m} q^{\binom{l-m}{2}}$ in Theorem 5 (`main.tex`, `L310–337`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 5, `L312` and `L332–333`)**:
  $$\mathrm{H}_n(d D_q)\left\{\frac{(c x; q)_\infty}{(a x, b x; q)_\infty}\right\} = \frac{(c x; q)_\infty}{(a x, b x; q)_\infty} \sum_{l=0}^\infty \frac{(q^n; q)_l}{(q; q)_l (c x; q)_l} b^l \sum_{m=0}^l \begin{bmatrix} l \\ m \end{bmatrix}_q \Phi_m^{(b x)}(a, b \mid q) c^{l - m}.$$
- **Note**: First, `L312` prints $b^l$ in place of the operator parameter $d^l$ (corrected to $d^l$ in the proof on `L333`). Second, `L332` evaluates $D_q^{l-m}\{(q^m c t; q)_\infty\}(x)$ without the factor $(-1)^{l-m} q^{\binom{l-m}{2}}$ from differentiating $(c t; q)_\infty$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum5_thm5` (`Errata.lean`, disproving both the $b^l$ formula and the $d^l$ formula without $(-1)^{l-m} q^{\binom{l-m}{2}}$ at $q = 1/2, n = 1, a = b = x = 0, c = 1, d = 1/2$).
- **Amended statements**: `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_div_eq_tsum` and `Papers.arxiv_2410_18058.heineBinomialOp_qPochhammerInf_div_repaired` (`KernelActions.lean`).

---

### 6. Analytic Divergence Under $\lvert q \rvert < 1$ and Incomplete Limit Line in Theorem 6 (`main.tex`, `L339–362`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 6, `L340–343` and `L358–361`)**:
  Claims $\sum_{k=0}^\infty q^{-\binom{k}{2}} \Phi_k^{(q^n)}(b, x \mid q) y^k = \sum_{k=0}^\infty (q^n; q)_k (b y)^k q^{-\binom{k}{2}} (1 \ominus_{1,1} q x y)_q^{(-k-1)}$ under the paper's standing assumption $\lvert q \rvert < 1$, followed by an unfinished `=` on `L361`.
- **Note**: For $0 < \lvert q \rvert < 1$, $q^{-\binom{k}{2}}$ grows superexponentially, so the generating series diverges analytically whenever $x y \ne 0$ (e.g. $n = 0, b = 0, x = y = 1$) or $n \ge 1, x = 0, b y \ne 0$. The identity is valid (a) unconditionally as a formal power series identity in $K\llbracket Y \rrbracket$ for every $q \ne 0$ (with $(1 \ominus_{1,1} q x Y)_q^{(-k-1)} = \sum_{j=0}^\infty \binom{k+j}{j}_q q^{-j k - \binom{j}{2}} (x Y)^j = \sum_{j=0}^\infty \binom{k+j}{j}_{q^{-1}} (q^{-1})^{\binom{j}{2}} (x Y)^j$, whose $n \to \infty$ coefficientwise limit completes `L361` as $\sum_{m=0}^\infty q^{-\binom{m}{2}} \mathrm{r}_m(b, x \mid q) Y^m$), and (b) analytically over any complete nontrivially normed field in the inverted-base regime $1 < \lVert q \rVert$ ($\lVert q^{-1} \rVert < 1$) whenever $n = 0$ or $\lVert q^n b y \rVert < 1$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum6_thm6_diverges` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2410_18058.coeff_partialThetaSeries_hahnPoly`, `Papers.arxiv_2410_18058.tsum_partialThetaSeries_hahnPoly`, `Papers.arxiv_2410_18058.tendsto_partialThetaSeries_hahnPoly`, and `Papers.arxiv_2410_18058.tsum_inv_qPow_choose_two_hahnPoly_mul_pow` (`GeneratingFunctions.lean`).

---

### 7. Sign of $-x y$ and ${}_1\phi_1$ vs. ${}_2\phi_1$ in Theorem 9 (`main.tex`, `L406–429`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 9, `L408–415` and `L421–427`)**:
  States $\sum_{m=0}^\infty q^{\binom{m}{2}} \Phi_m^{(q^n)}(b, x \mid q) \frac{y^m}{(q; q)_m} = (x y; q)_\infty {}_2\phi_1(q^n, 0; -x y; q, b y)$ (and $+x y$ in `L424`).
- **Note**: By `L113–116`, $\sum_{m=0}^\infty q^{\binom{m}{2}} \frac{(x y)^m}{(q; q)_m} = \mathrm{E}_q(x y) = (-x y; q)_\infty$ (with argument $-y$ rather than $+y$ in $(a t; q)_\infty$), and applying amended Theorem 3 with $a = -y$ yields $(-x y; q)_\infty {}_1\phi_1(q^n; -x y; q, -b y)$. At $q = 1/2, n = 0, b = 0, x = y = 1$, the LHS equals $(-1; 1/2)_\infty > 2$ while $(x y; q)_\infty = (1; 1/2)_\infty = 0$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum7_thm9` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2410_18058.tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_eq_tsum` and `Papers.arxiv_2410_18058.tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_repaired` (`GeneratingFunctions.lean`).

---

### 8. Omitted $a$-Powers and $q$-Pochhammer Shifts in Theorem 10 (`main.tex`, `L431–459`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 10, `L433–435` and `L455–457`)**:
  $$\sum_{m=0}^\infty \Phi_m^{(q^n)}(a, x \mid q) \Phi_m^{(q^k)}(b, y \mid q) z^m = \sum_{m=0}^\infty (q^k; q)_m (q; q)_m (b z)^m \sum_{i=0}^\infty \frac{(q^n; q)_i (y z)^i}{(q; q)_i^2 (x y z; q)_{m+i+1}} \sum_{l=0}^\infty \frac{(q^{n+i}; q)_l x^{m-l}}{(q^i; q)_l (q; q)_l (q; q)_{m-l}}.$$
- **Note**: In passing from `L454` to `L457`: (1) $a^l$ is dropped on `L456`, making the printed RHS independent of $a$; (2) $D_q^i\{(y z t; q)_{m+1}^{-1}\}(x) = \frac{(q^{m+1}; q)_i (y z)^i}{(x y z; q)_{m+i+1}}$ contributes $(q^{m+1}; q)_i = (q; q)_{m+i} / (q; q)_m$, which was omitted on `L455`; (3) $(q^i x)^{m - l}$ loses the factor $(q^i)^{m - l}$ on `L455`; and (4) reindexing $l \mapsto l + i$ replaces $(q; q)_{l+i}$ with $(q; q)_i (q^{i+1}; q)_l$ (which cancels the $(q; q)_l / (q; q)_l$ factor rather than producing $(q; q)_i (q^i; q)_l$, the latter vanishing at $i = 0, l \ge 1$ since $(1; q)_l = 0$), while $D_q^l(t^m)$ vanishes for $l > m$ so the inner sum runs over $0 \le l \le m$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum8_thm10` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_repaired` and `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_eq_hahnPoly` (`MehlerRogers.lean`).

---

### 9. Inherited Theorem 5 Omissions in Theorem 11 (`main.tex`, `L462–475`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 11, `L463–465` and `L473`)**:
  $$\sum_{m=0}^\infty \Phi_m^{(q^n)}(a, x \mid q) \Phi_m^{(q^k)}(b, y \mid q) \frac{z^m}{(q; q)_m} = \frac{(q^k b x z; q)_\infty}{(x y z, b x z; q)_\infty} \sum_{m=0}^\infty \frac{(q^n; q)_m}{(q; q)_m (q^k b x z; q)_m} (b z)^m \sum_{l=0}^m \begin{bmatrix} m \\ l \end{bmatrix}_q \Phi_l^{(b x z)}(y z, b z \mid q) (q^k b z)^{m - l}.$$
- **Note**: Applying Theorem 5 directly to $\mathrm{H}_n(a D_q)\{(q^k b x z; q)_\infty / (y x z, b x z; q)_\infty\}$ inherits both discrepancies from Theorem 5: $(b z)^m$ is printed instead of $a^m$ (leaving the RHS independent of $a$), and $(-1)^{m-l} q^{\binom{m-l}{2}}$ is omitted from $(-q^k b z)^{m-l} q^{\binom{m-l}{2}}$.
- **Lean counterexample**: `Papers.arxiv_2410_18058.erratum9_thm11` (`Errata.lean`, disproving both the $(b z)^m$ form and the $a^m$ form without $(-1)^{m-l} q^{\binom{m-l}{2}}$).
- **Amended statements**: `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_repaired` and `Papers.arxiv_2410_18058.tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_of_max` (`MehlerRogers.lean`).

---

### 10. Prefactor Extraction in Theorem 12 (`main.tex`, `L477–509`)

- **Compiled source (`arXiv:2410.18058v1`, Section 2, Theorem 12, `L479–485` and `L499–506`)**:
  $$\sum_{n=0}^\infty \sum_{m=0}^\infty \Phi_{n+m}^{(q^k)}(b, x \mid q) z^n y^m = \frac{1}{(1 - x z)(1 - x y)} \sum_{i=0}^\infty \frac{(q^k; q)_i (b z)^i}{(x z; q)_{i+1}} {}_2\phi_1(q^{k+i}, q; q^{i+1} x y; q, b y).$$
- **Note**: In passing from `L499` to `L500`, the identity $(q^i x y; q)_{l+1} = (1 - q^i x y)(q^{i+1} x y; q)_l$ yields an $i$-dependent factor $(1 - q^i x y)^{-1}$ inside the sum over $i$, while $(1 - x z)$ is already absorbed inside $(x z; q)_{i+1} = (1 - x z)(q x z; q)_i$. Pulling $((1 - x z)(1 - x y))^{-1}$ outside both duplicates $(1 - x z)^{-1}$ and replaces $(1 - q^i x y)^{-1}$ with $(1 - x y)^{-1}$. At $q = 1/2, k = 0, b = 0, x = y = z = 1/2$, the LHS equals $16/9$ while the printed RHS equals $64/27$.
- **Lean counterexamples**: `Papers.arxiv_2410_18058.erratum10_thm12_k0` ($16/9 \ne 64/27$ at $k = 0$) and `Papers.arxiv_2410_18058.erratum10_thm12_xy_prefactor` (disproving $(1 - x y)^{-1}$ vs. $(1 - q^i x y)^{-1}$ at $k = 1$ even after removing the duplicate $(1 - x z)^{-1}$) in `Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2410_18058.tsum_hahnPoly_add_mul_pow_repaired` (`MehlerRogers.lean`).

## Source & Attribution

- **Title**: *On the Heine Binomial Operators*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2024 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18058 (`arXiv:2410.18058v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary identities, operator limit relations, and Theorems 1–13 of
`arXiv:2410.18058v1` (`main.tex`) are formalized inside
`namespace Papers.arxiv_2410_18058` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems.

Ten printed formulas in `arXiv:2410.18058v1` contain typographical or convergence discrepancies
(three preliminary identities in Section 1 and Theorems 3, 5, 6, 9, 10, 11, and 12 in Section 2).
For each item, this formalization proves both the sharp repaired mathematical identity and a
concrete counterexample over $\mathbb{R}$ satisfying all standing and local domain hypotheses; see
`## Formalization Notes` and `Papers/arxiv_2410_18058/Errata.lean`.

## Mathematical Overview & Shared Foundations

The paper introduces the $n$-th Heine binomial operator
$$\mathrm{H}_n(b D_q) = \sum_{k=0}^\infty \begin{bmatrix} n + k - 1 \\ k \end{bmatrix}_q (b D_q)^k = \sum_{k=0}^\infty \frac{(q^n; q)_k}{(q; q)_k} (b D_q)^k$$
built from the factor-free Chen–Liu $q$-difference operator $(D_q f)(x) = (f(x) - f(q x)) / x$,
whose $n \to \infty$ limit ($\lVert q \rVert < 1$) is the Chen–Liu $q$-exponential operator
$\mathrm{T}(b D_q) = \sum_{k=0}^\infty \frac{(b D_q)^k}{(q; q)_k}$. Applying $\mathrm{H}_n(b D_q)$
to monomials yields Liu's homogeneous Hahn polynomials $\Phi_m^{(q^n)}(b, x \mid q)$, reducing to
$x^m$ at $n = 0$ and converging to the Rogers–Szegő polynomials $\mathrm{r}_m(b, x \mid q)$ as
$n \to \infty$. Combining this monomial representation with actions of $\mathrm{H}_n(b D_q)$ on
Cauchy–Heine and Euler $q$-Pochhammer kernels yields ordinary, $q$-exponential, partial theta,
Mehler-type, Rogers-type, and double generating functions for $\Phi_m^{(q^n)}(b, x \mid q)$.

Reusable $q$-calculus prerequisites live in `PaperLib/Analysis/QCalculus/`:

- `PaperLib.Analysis.QCalculus.ChenLiu`: the factor-free Chen–Liu $q$-differential operator on
  polynomials (`QCalculus.chenLiuPolyDeriv`), formal power series (`QCalculus.chenLiuSeriesDeriv`),
  and scalar functions over a nontrivially normed field (`QCalculus.chenLiuDeriv`), iterated
  $q$-Leibniz rules, termwise power-series differentiation on open disks, and iterated kernel
  derivatives of $(a t; q)_\infty$, $(a t; q)_\infty^{-1}$, $(c t; q)_{m+1}^{-1}$, and
  $(1 - c t)^{-1}$.
- `PaperLib.Analysis.QCalculus.Hahn`: Liu's homogeneous Hahn polynomials (`QCalculus.hahnPoly`,
  `QCalculus.hahnPolyX`) and homogeneous Rogers–Szegő polynomials (`QCalculus.rogersSzego`),
  boundary and symmetry identities, $D_q$-lowering laws, uniform Gaussian $q$-binomial norm bounds,
  and the $\alpha = q^m \to 0$ limit (`QCalculus.tendsto_hahnPoly_pow_rogersSzego`).

## Section-to-Module Mapping

| Source location (`main.tex`) | Mathematical content | Lean module & main declarations |
|:--- |:--- |:--- |
| Sec. 1, `L77–139` | $\mathrm{e}_q$, $\mathrm{E}_q$, shift laws (`eqn_iden1`–`eqn_iden3`), $q$-Leibniz rule (`eqn_leibniz`) | `Papers/arxiv_2410_18058/Defs.lean`: `qExpLittle`, `qExpLittle_eq_basicHypergeom`, `qExpLittle_eq_inv_qPochhammerInf`, `qExpBig`, `qExpBig_eq_phi11`, `qExpBig_eq_qPochhammerInf`, `qPochhammer_eq_qPochhammerInf_div`, `qPochhammer_add_eq`, `qPochhammer_sub_eq_repaired`, `chenLiuDeriv_leibniz_repaired`, `chenLiuDeriv_leibniz_comp_repaired` |
| Sec. 2, `L144–167` (Def. 1) | Heine binomial formula, $\mathrm{e}_q$ limit, $\mathrm{H}_n(b D_q)$, $\mathrm{T}(b D_q)$ | `Papers/arxiv_2410_18058/Defs.lean`: `heineWeight`, `heineWeight_eq_qPochhammer_div`, `heineBinomial_formula`, `tendsto_heineBinomial_qExpLittle`, `heineBinomialPolyOp`, `chenExpPolyOp`, `heineBinomialCoeffSeriesOp`, `chenExpCoeffSeriesOp`, `heineBinomialOp`, `chenExpOp` |
| Sec. 2, `L164–191` (Thm. 1) | Action of $\mathrm{H}_n(b D_q)$ and $\mathrm{T}(b D_q)$ on $x^m$, $n \to \infty$ limit, analytic Fubini interchange | `Papers/arxiv_2410_18058/Operators.lean`: `heineBinomialPolyOp_X_pow`, `chenExpPolyOp_X_pow`, `heineBinomialOp_eval_poly`, `chenExpOp_eval_poly`, `tendsto_heineBinomialOp_eval_poly`, `heineBinomialOp_pow_zero`, `heineBinomialOp_pow`, `heineBinomialOp_pow_of_pos`, `chenExpOp_pow`, `tendsto_heineBinomialOp_pow`, `sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow` |
| Sec. 2, `L195–214` (Thm. 2) | $\mathrm{H}_n(b D_q)$ and $\mathrm{T}(b D_q)$ on $(a x; q)_\infty^{-1}$ | `Papers/arxiv_2410_18058/KernelActions.lean`: `heineBinomialOp_inv_qPochhammerInf`, `chenExpOp_inv_qPochhammerInf`, `tendsto_heineBinomialOp_inv_qPochhammerInf` |
| Sec. 2, `L216–251` (Thm. 3) | $\mathrm{H}_n(b D_q)$ and $\mathrm{T}(b D_q)$ on $(a x; q)_\infty$ (repaired to ${}_1\phi_1$) | `Papers/arxiv_2410_18058/KernelActions.lean`: `heineBinomialOp_qPochhammerInf_eq_tsum`, `heineBinomialOp_qPochhammerInf_repaired`, `chenExpOp_qPochhammerInf_repaired`, `tendsto_heineBinomialOp_qPochhammerInf_repaired` |
| Sec. 2, `L253–308` (Thm. 4) | $\mathrm{H}_n(a D_q)$ and $\mathrm{T}(a D_q)$ on $(b x, c x; q)_\infty^{-1}$ | `Papers/arxiv_2410_18058/KernelActions.lean`: `iterate_chenLiuDeriv_inv_qPochhammerInf_mul`, `heineBinomialOp_inv_qPochhammerInf_mul`, `chenExpOp_inv_qPochhammerInf_mul`, `tendsto_heineBinomialOp_inv_qPochhammerInf_mul` |
| Sec. 2, `L310–337` (Thm. 5) | $\mathrm{H}_n(d D_q)$ on $(c x; q)_\infty / (a x, b x; q)_\infty$ (repaired) | `Papers/arxiv_2410_18058/KernelActions.lean`: `iterate_chenLiuDeriv_qPochhammerInf_div`, `heineBinomialOp_qPochhammerInf_div_eq_tsum`, `heineBinomialOp_qPochhammerInf_div_repaired` |
| Sec. 2, `L339–362` (Thm. 6) | Partial theta generating function (formal $K\llbracket Y \rrbracket$ & $1 < \lVert q \rVert$ analytic, plus $n \to \infty$ limit) | `Papers/arxiv_2410_18058/GeneratingFunctions.lean`: `negDeformedBinomCoeff`, `negDeformedBinomSeries`, `partialThetaSeries`, `coeff_partialThetaSeries_hahnPoly`, `tsum_partialThetaSeries_hahnPoly`, `tendsto_partialThetaSeries_hahnPoly`, `tsum_inv_qPow_choose_two_hahnPoly_mul_pow` |
| Sec. 2, `L364–391` (Thm. 7) | Ordinary generating function of $\Phi_m^{(q^n)}(b, x \mid q)$ | `Papers/arxiv_2410_18058/GeneratingFunctions.lean`: `tsum_hahnPoly_mul_pow` |
| Sec. 2, `L393–404` (Thm. 8) | First $q$-exponential generating function of $\Phi_m^{(q^n)}(b, x \mid q)$ | `Papers/arxiv_2410_18058/GeneratingFunctions.lean`: `tsum_hahnPoly_mul_pow_div_qPochhammer` |
| Sec. 2, `L406–429` (Thm. 9) | Second $q$-exponential generating function (repaired to $(-x y; q)_\infty {}_1\phi_1$) | `Papers/arxiv_2410_18058/GeneratingFunctions.lean`: `tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_eq_tsum`, `tsum_qPow_choose_two_hahnPoly_mul_pow_div_qPochhammer_repaired` |
| Sec. 2, `L431–459` (Thm. 10) | Mehler-type bilinear generating function (repaired) | `Papers/arxiv_2410_18058/MehlerRogers.lean`: `tsum_hahnPoly_mul_hahnPoly_mul_pow_repaired`, `tsum_hahnPoly_mul_hahnPoly_mul_pow_eq_hahnPoly` |
| Sec. 2, `L462–475` (Thm. 11) | Rogers-type bilinear $q$-exponential generating function (repaired) | `Papers/arxiv_2410_18058/MehlerRogers.lean`: `tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_repaired`, `tsum_hahnPoly_mul_hahnPoly_mul_pow_div_qPochhammer_of_max` |
| Sec. 2, `L477–509` (Thm. 12) | Double ordinary generating function (repaired) | `Papers/arxiv_2410_18058/MehlerRogers.lean`: `tsum_hahnPoly_add_mul_pow_repaired` |
| Sec. 2, `L511–537` (Thm. 13) | Double $q$-exponential generating function | `Papers/arxiv_2410_18058/MehlerRogers.lean`: `tsum_hahnPoly_add_mul_pow_div_qPochhammer` |
| Statement discrepancies & non-vacuity | Concrete $\mathbb{R}$ counterexamples and $\mathbb{R}/\mathbb{C}$ domain inhabitation | `Papers/arxiv_2410_18058/Errata.lean` & `## Formalization Notes` |

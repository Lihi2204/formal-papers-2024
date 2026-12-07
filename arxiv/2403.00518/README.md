# Quadratic Functions as Solutions of Polynomial Equations (`arXiv:2403.00518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eszter Gselmann and Mehak Iqbal, *Quadratic functions as solutions of
polynomial equations* (`arXiv:2403.00518v1`). All definitions, background theorems, examples,
main characterizations, counterexamples, and adjusted formulations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_00518`.

## Formalization Notes

The notes below record verified mathematical discrepancies in the compiled source
`main.tex` (`arXiv:2403.00518v1`, Eszter Gselmann and Mehak Iqbal,
*Quadratic functions as solutions of polynomial equations*, 2024-03-01). Each entry is backed by a
compiled counterexample and a sharp amended theorem in `namespace Papers.arxiv_2403_00518` under
standard Lean axioms.

### 1. Theorem 4 (`\label{theorem_KisLac}`, `main.tex:490–498` with Definition 5, `main.tex:467–472`)

- **Compiled statement**: For fields $\mathbb{F} \subset \mathbb{K}$ of characteristic zero and
  $n \in \mathbb{N}_+$, Theorem 4 asserts equivalence of (i) $D \in \mathscr{D}_n(\mathbb{F}, \mathbb{K})$,
  (ii) $D \in \mathrm{cl}(\mathscr{O}_n(\mathbb{F}, \mathbb{K}))$, and (iii) $D$ is additive on
  $\mathbb{F}$, $D(1) = 0$, and $D/\mathrm{id}$ on $\mathbb{F}^\times$ is a generalized polynomial
  of degree at most $n$ (with a minor codomain typo $\mathbb{C}$ for $\mathbb{K}$ in the preamble,
  `main.tex:491`).
  However, Definition 5 (`main.tex:467–472`) defines $\mathscr{O}_n(\mathbb{F}, \mathbb{K})$ as the
  linear span of $k$-fold compositions $d_1 \circ \dots \circ d_k$ for $0 \le k \le n$, where the
  $k = 0$ term is the identity/inclusion map $\mathrm{id} : \mathbb{F} \to \mathbb{K}$.
- **Note**: Because the $k = 0$ term includes the subfield embedding $\iota : \mathbb{F} \hookrightarrow \mathbb{K}$
  (which satisfies $\iota(1) = 1 \neq 0$), $\iota \in \mathscr{O}_n(\mathbb{F}, \mathbb{K}) \subset
  \mathrm{cl}(\mathscr{O}_n(\mathbb{F}, \mathbb{K}))$, whereas every higher-order derivation
  $D \in \mathscr{D}_n(\mathbb{F}, \mathbb{K})$ satisfies $D(1) = 0$.
- **Formalized counterexample**:
  `Papers.arxiv_2403_00518.algebraMap_mem_pointwiseClosure_diffOpSet_and_not_isHigherDerivation`
  in `Papers/arxiv_2403_00518/HigherDerivations.lean` shows that for every subfield
  `F : Subfield K` and every `n : ℕ`, `F.subtype` belongs to `pointwiseClosure (diffOpSet F n)`
  but not to `IsHigherDerivation F n`.
- **Formalization**: Requiring $D(1) = 0$ in condition (ii) (equivalently restricting to
  $1 \le k \le n$, i.e. `diffOpNoConstSet F n`) restores the exact equivalence of all three
  conditions, proved as `kissLaczkovich_tfae`, `isHigherDerivation_iff_mem_pointwiseClosure_diffOpSet`,
  and `isHigherDerivation_iff_isMulGenPolyAtMost` in `Papers/arxiv_2403_00518/KissLaczkovich.lean`.

### 2. Theorem 6 (`\label{thm_mult}`, `main.tex:721–734`)

- **Compiled statement**: For any field $\mathbb{K}$ of characteristic zero, subfield
  $\mathbb{F} \subset \mathbb{K}$, and quadratic function $q : \mathbb{F} \to \mathbb{K}$
  multiplicative on $\mathbb{F}^\times$, Theorem 6 asserts the existence of $\mathbb{K}$-valued
  homomorphisms $\varphi_1, \varphi_2 : \mathbb{F} \to \mathbb{K}$ and $c \in \{0, 1\}$ such that
  $q(x) = c\,\varphi_1(x)\varphi_2(x)$ for all $x \in \mathbb{F}$.
- **Note**: In the proof (`main.tex:907–923` and `936–942`, with a $\mathbb{C}$-for-$\mathbb{K}$
  slip at `main.tex:742`), decomposing $a$ as an exponential polynomial and constructing
  $\varphi_1, \varphi_2$ requires extracting square roots of discriminants in $\mathbb{K}$. Over a
  characteristic-zero field $\mathbb{K}$ that is not quadratically closed, a multiplicative
  quadratic function need not factor as a product of two $\mathbb{K}$-valued homomorphisms.
  Specifically, for $\mathbb{K} = \mathbb{F} = \mathbb{Q}(\sqrt[3]{2})$, the map
  $q(x) = N_{\mathbb{K}/\mathbb{Q}}(x) / x$ (with $q(0) = 0$), which equals $\sigma_1(x)\sigma_2(x)$
  for the two non-identity complex embeddings $\sigma_1, \sigma_2 : \mathbb{Q}(\sqrt[3]{2}) \hookrightarrow \mathbb{C}$,
  takes values in $\mathbb{Q}(\sqrt[3]{2})$, is quadratic, and is multiplicative, yet the only ring
  endomorphism of $\mathbb{Q}(\sqrt[3]{2})$ is the identity and $q(x) \neq x^2$.
- **Formalized counterexample**:
  `Papers.arxiv_2403_00518.exists_counterexample_thm_mult` in
  `Papers/arxiv_2403_00518/MultiplicativeFunctions.lean` constructs `q` on
  `K = AdjoinRoot (X ^ 3 - 2 : ℚ[X])` (`F = ⊤`) and proves no `φ₁, φ₂ : F →ₙ+* K` represent `q`.
- **Formalization**: Over any quadratically closed field (in particular `[IsAlgClosed K]`), the
  $\mathbb{K}$-valued representation holds (`exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_quadClosed`,
  `isQuadraticFun_and_multiplicative_iff`); over an arbitrary characteristic-zero field $\mathbb{K}$,
  the representation holds unconditionally with homomorphisms valued in `AlgebraicClosure K`
  (`exists_ringHom_mul_of_isQuadraticFun_multiplicative_algClosure`,
  `isQuadraticFun_and_multiplicative_iff_algClosure`).

### 3. Corollary 2 (`main.tex:1129–1173`)

- **Compiled statement**: For fields $\mathbb{F} \subset \mathbb{K}$ of characteristic zero, a
  homomorphism $\varphi : \mathbb{F} \to \mathbb{K}$, and a quadratic function
  $q : \mathbb{F} \to \mathbb{K}$ satisfying
  $q(xy) = \varphi(x)^2 q(y) + q(x)\varphi(y)^2$ for all $x, y \in \mathbb{F}$, Corollary 2 asserts
  there exists $d \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$ such that
  $q(x) = \varphi(4 x d(x) - d(x^2))$ for all $x \in \mathbb{F}$.
- **Note**: First, applying $\varphi$ to $4 x d(x) - d(x^2)$ requires $4 x d(x) - d(x^2)$ to
  lie in the domain $\mathbb{F}$ of $\varphi$. Second, in the proof (`main.tex:1153–1159`),
  $\tilde{q}(x) := \varphi^{-1}(q(x))$ is only defined when $\mathrm{range}(q) \subseteq \mathrm{range}(\varphi)$.
  When $\varphi$ is not surjective, solutions need not take values in $\mathrm{range}(\varphi)$:
  for $\mathbb{K} = \mathbb{F} = \mathbb{Q}(X)$, $\varphi(f(X)) = f(X^2)$, and
  $q(f) = \frac{d}{dX}(\varphi(f)^2)$, we have $q(X) = 4 X^3 \notin \mathrm{range}(\varphi)$
  (since every element of $\mathrm{range}(\varphi)$ is invariant under $X \mapsto -X$, while
  $4(-X)^3 = -4X^3 \neq 4X^3$).
- **Formalized counterexamples**:
  `Papers.arxiv_2403_00518.exists_counterexample_cor_homMulAdditive` and
  `Papers.arxiv_2403_00518.exists_counterexample_cor_homMulAdditive_higherDerivation` in
  `Papers/arxiv_2403_00518/AdditiveFunctions.lean`.
- **Formalization**: Unconditionally for any $\varphi : \mathbb{F} \to \mathbb{K}$, $q$ is
  characterized by a second-order derivation $d \in \mathscr{D}_2(\varphi(\mathbb{F}), \mathbb{K})$
  on the image subfield $\varphi(\mathbb{F})$ via
  $q(x) = 4\varphi(x)\,d(\varphi(x)) - d(\varphi(x^2))$
  (`isQuadraticFun_and_homMulAdditive_iff_range`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_iff_range`). Under the image hypothesis
  $\mathrm{range}(q) \subseteq \mathrm{range}(\varphi)$ (or when $\varphi \in \mathrm{Aut}(\mathbb{K})$
  with $\mathbb{F} = \mathbb{K}$), the exact factored form $q(x) = \varphi(4 x d(x) - d(x^2))$ holds
  (`isQuadraticFun_and_nonUnitalHomMulAdditive_range_subset_iff`,
  `isQuadraticFun_and_ringEquivMulAdditive_iff`).

### 4. Remark 7 (`main.tex:1341–1371`)

- **Compiled statement**: Specializing $(\spadesuit)$ to $\varphi_1 = \varphi_2 = \mathrm{id}$ (and
  $\varphi_1 = \varphi_2 = \varphi$), Remark 7 displays the cubic identity
  $a(x^3) - 6 x a(x^2) + 3 x^2 a(x) = 0$ (and $a(x^3) - 6\varphi(x)a(x^2) + 3\varphi(x)^2 a(x) = 0$)
  and defines $d(x) := \varphi^{-1}(a(x))$ to conclude $a = \varphi \circ d$ with
  $d \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$.
- **Discrepancies**:
  1. Setting $x = y = z$ and $\varphi_1 = \varphi_2 = \varphi$ in $(\spadesuit)$ yields
     $2 a(x^3) - 6\varphi(x)a(x^2) + 6\varphi(x)^2 a(x) = 0$, which upon dividing by $2$ gives
     $a(x^3) - 3\varphi(x)a(x^2) + 3\varphi(x)^2 a(x) = 0$, not $-6\varphi(x)a(x^2)$. Any nonzero
     first-order derivation $d \in \mathscr{D}_1(\mathbb{C}, \mathbb{C}) \subset \mathscr{D}_2(\mathbb{C}, \mathbb{C})$
     satisfies $d(x^3) - 6 x d(x^2) + 3 x^2 d(x) = -6 x^2 d(x) \neq 0$.
  2. Just as in Corollary 2, forming $d = \varphi^{-1} \circ a$ requires
     $\mathrm{range}(a) \subseteq \mathrm{range}(\varphi)$; on
     $\mathbb{K} = \mathbb{F} = \mathbb{Q}(X)$ with $\varphi(f(X)) = f(X^2)$, the map
     $a(f) = \frac{d}{dX}(\varphi(f))$ satisfies $(\spadesuit)$ with $\varphi_1 = \varphi_2 = \varphi$,
     yet $a(X) = 2X \notin \mathrm{range}(\varphi)$.
- **Formalized counterexamples**:
  `Papers.arxiv_2403_00518.cubic_typo_counterexample` in
  `Papers/arxiv_2403_00518/KissLaczkovich.lean`, and
  `Papers.arxiv_2403_00518.exists_counterexample_spadesuit_diag_range` /
  `Papers.arxiv_2403_00518.exists_counterexample_spadesuit_diag_higherDerivation` in
  `Papers/arxiv_2403_00518/FirstOrderMoments.lean`.
- **Formalization**: With the corrected cubic identity
  $a(x^3) - 3\varphi(x)a(x^2) + 3\varphi(x)^2 a(x) = 0$, $(\spadesuit)$ at $\varphi_1 = \varphi_2 = \mathrm{id}$
  is equivalent to $a \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$
  (`satisfiesSpadesuit_subtype_iff_isHigherDerivation_two`), and at $\varphi_1 = \varphi_2 = \varphi$
  is unconditionally equivalent to $a(x) = d(\varphi(x))$ for $d \in \mathscr{D}_2(\varphi(\mathbb{F}), \mathbb{K})$
  (`satisfiesSpadesuit_diag_iff_exists_higherDerivation_range`), or to $a = \varphi \circ d$ under
  $\mathrm{range}(a) \subseteq \mathrm{range}(\varphi)$ or $\varphi \in \mathrm{Aut}(\mathbb{K})$
  (`satisfiesSpadesuit_diag_range_subset_iff`, `satisfiesSpadesuit_ringEquiv_diag_iff`).

### 5. Theorem 8 (`main.tex:1392–1450`)

- **Compiled statement**: For fields $\mathbb{F} \subset \mathbb{K}$ of characteristic zero,
  $r \in \mathbb{N}_+$, and a family $(q_\alpha)_{\alpha \in \mathbb{N}^r}$ of quadratic functions
  $\mathbb{F} \to \mathbb{K}$ with $q_0(x) = x^2$ satisfying the multiplicative generalized moment
  equation $q_\alpha(xy) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} q_\beta(x) q_{\alpha-\beta}(y)$
  on $\mathbb{F}^\times$, Theorem 8 asserts there exists a sequence of multiplicative-additive maps
  $a_\alpha : \mathbb{F}^\times \to \mathbb{K}$ such that $q_\alpha(x) = B_\alpha(a(x)) x^2$ and,
  for **every** multi-index $\alpha \in \mathbb{N}^r$, there exists
  $d_\alpha \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$ with
  $a_\alpha(x) = 4 d_\alpha(x)/x - d_\alpha(x^2)/x^2$ ($x \in \mathbb{F}^\times$).
- **Note**: Applying Theorem 5 yields a unique sequence of multiplicative-additive maps
  $a_\alpha : \mathbb{F}^\times \to \mathbb{K}$ with $q_\alpha(x) = B_\alpha(a(x)) x^2$ on
  $\mathbb{F}^\times$. However, invoking Theorem 7 (`main.tex:1443–1449`) to represent $a_\alpha$
  by $d_\alpha \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$ requires the zero-extended product
  $x \mapsto x^2 a_\alpha(x)$ to be a **quadratic** function on $\mathbb{F}$. While this holds
  automatically for $|\alpha| = 1$ (since $B_{e_i}(a(x)) = a_{e_i}(x)$, giving
  $x^2 a_{e_i}(x) = q_{e_i}(x)$), it fails in general at $|\alpha| = 3$. Specifically, for any
  $r \ge 1$, on $\mathbb{K} = \mathbb{F} = \mathbb{Q}(X)$, setting
  $q_\alpha(x) = \left(\frac{d}{dX}\right)^{\alpha_0}(x^2)$ when $\alpha_i = 0$ for all $i > 0$
  and $q_\alpha(x) = 0$ otherwise defines a family of quadratic functions satisfying all hypotheses
  of Theorem 8, yet for $\alpha = 3 e_0$ the unique component $a_{3 e_0}$ satisfies
  $u^2 a_{3 e_0}(u) = 4/u$ for $u \in \{X, X+1, X-1\}$ and $1^2 a_{3 e_0}(1) = 0$, violating the
  parallelogram identity at $(X, 1)$:
  $\frac{4}{X+1} + \frac{4}{X-1} = \frac{8X}{X^2 - 1} \neq \frac{8}{X}$.
- **Formalized counterexamples**:
  `Papers.arxiv_2403_00518.exists_counterexample_thm_polyEq` and
  `Papers.arxiv_2403_00518.exists_counterexample_thm_polyEq_field` in
  `Papers/arxiv_2403_00518/PolynomialEquations.lean` establish the failure for every rank `r > 0`.
- **Formalization**: Unconditionally, a unique multiplicative-additive sequence $a = (a_\alpha)$
  with $a_0 = 0$ represents $q_\alpha(x) = B_\alpha(a(x)) x^2$ (`existsUnique_mulAdditive_bellPoly_of_isQuadraticFun_momentSeq`);
  every weight-1 component ($|\alpha| = 1$) admits $d_\alpha \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$
  (`exists_higherDerivation_two_of_multiIndexSize_eq_one`); and an arbitrary component $a_\alpha$
  admits $d_\alpha \in \mathscr{D}_2(\mathbb{F}, \mathbb{K})$ if and only if its zero-extended
  product `mulSqMul (a α)` is quadratic on $\mathbb{F}$
  (`exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun`,
  `quadratic_momentSeq_bellPoly_and_higherDerivation_characterization`).

## Source & Attribution

- **Title**: *Quadratic functions as solutions of polynomial equations*
- **Author(s)**: Eszter Gselmann, Mehak Iqbal
- **Copyright**: Copyright © 2024 Eszter Gselmann, Mehak Iqbal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00518 (`arXiv:2403.00518v1`, submitted 2024-03-01); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, example, lemma, proposition, theorem, and corollary in
`main.tex` (`arXiv:2403.00518v1`) is formalized under standard Lean
axioms, with no external axioms. Where a statement in `arXiv:2403.00518v1` requires a missing
hypothesis or contains a mathematical discrepancy (five items across Theorem 4, Theorem 6,
Corollary 2, Remark 7, and Theorem 8), the formalization proves both an explicit counterexample to
the literal claim and the sharp repaired characterization; see `## Formalization Notes`. The
unsolved Open Problem (`main.tex:1373–1386`) is formalized as a solution set and `K`-submodule
together with its known derivation and diagonal solution families.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2403_00518.lean` | Public umbrella re-exporting all 10 modules |
| `Papers/arxiv_2403_00518/MultiAdditive.lean` | Jordan homomorphisms, Kuczma's derivation extension (Theorem 1), multi-additive & symmetric maps, difference operators, Polarization formula (Theorem 2, Corollary 1, Lemma 1), generalized monomials & polynomials, quadratic functions & polar forms, normal polynomials |
| `Papers/arxiv_2403_00518/BellPolynomials.lean` | Multi-indices (`multiIndexSize`, `multiIndexFactorial`, `multiIndexChoose`, `multiIndexPow`) and multivariate complete Bell polynomials `mvBellPoly` / `evalMvBellPoly` via formal `exp`/`log` |
| `Papers/arxiv_2403_00518/MomentSequences.lean` | Generalized moment sequences of rank `r` (Definition 6, Remark 5) and the Bell-polynomial representation theorem (Theorem 5), both additive and multiplicative |
| `Papers/arxiv_2403_00518/TorsionFreeRank.lean` | Cardinal torsion-free rank, translate varieties, finite-dimensional variety criterion, and Székelyhidi's theorem on generalized vs. normal polynomials (Theorem 3) |
| `Papers/arxiv_2403_00518/HigherDerivations.lean` | Higher-order derivations `𝒟_n(F, K)` (Definition 4), differential operators `𝒪_n(F, K)` and pointwise closure (Definition 5), compositions of derivations (Remark 4), and Theorem 4 counterexample |
| `Papers/arxiv_2403_00518/KissLaczkovich.lean` | Djoković's difference characterization, Kiss–Laczkovich equivalence (Theorem 4), cited Gselmann–Kiss–Vincze cubic & quartic criteria for `𝒟₂(F, K)`, and Remark 7 cubic-typo counterexample |
| `Papers/arxiv_2403_00518/MultiplicativeFunctions.lean` | Quadratic variety on `Fˣ` (Lemma 2), Examples 1–3, multiplicative quadratic functions (Theorem 6), sharp quadratic/algebraic closure and `AlgebraicClosure K` characterizations, and `ℚ(∛2)` counterexample |
| `Papers/arxiv_2403_00518/AdditiveFunctions.lean` | Quadratic functions with `q / π₂` additive on `Fˣ` (Theorem 7), compositions of two derivations beyond Example 2 (Remark 6), homomorphism-twisted Corollary 2, `φ.fieldRange` / image-condition / automorphism repairs, and `RatFunc ℚ` counterexample |
| `Papers/arxiv_2403_00518/FirstOrderMoments.lean` | First-order quadratic moment functions and the spadesuit equation `(\spadesuit)` (Proposition 1), diagonal specialization to `𝒟₂` (Remark 7 + `RatFunc ℚ` counterexample), and Open Problem solution space & known families |
| `Papers/arxiv_2403_00518/PolynomialEquations.lean` | Quadratic generalized moment sequences of rank `r` (Theorem 8): unique Bell representation, weight-1 `𝒟₂` representation, exact `IsQuadraticFun (mulSqMul _)` characterization, converse construction, and `RatFunc ℚ` counterexample for every `r > 0` at weight `3` |

## Statement Correspondence

All declaration names below are in `namespace Papers.arxiv_2403_00518`.

| Source (`main.tex`, `arXiv:2403.00518v1`) | Main Lean Declaration(s) |
|---|---|
| Theorem 1 (`\label{T14.2.1}`, L143–151) | `existsUnique_derivation_extending` (via `PaperLib.FieldTheory.DerivationExtension.Transcendence`) |
| Definition 1 (L214–219) | `IsMultiAdditive`, `IsSymmetric`, `diag` |
| Theorem 2 (`\label{Thm_polarization}`, L265–279) | `iterDiffOp_diag_eq_factorial_smul`, `iterDiffOp_diag_polarization` |
| Corollary 1 (L281–287) | `iterate_diffOp_diag_eq_factorial_smul` |
| Lemma 1 (`\label{mainfact}`, L289–293) | `eq_zero_of_diag_eq_zero`, `eq_zero_of_diag_eq_zero_of_pos` |
| Definition 2 & Remark 1 (L296–317) | `IsGenMonomial`, `IsGenPolyAtMost`, `IsGenPoly`, `IsQuadraticFun`, `polarForm`, `isQuadraticFun_iff_parallelogram` |
| Definition 3 & Remarks 2–3 (L331–385) | `IsNormalPoly`, `IsNormalPoly.isGenPoly` |
| Theorem 3 (`\label{thm_torsion}`, L387–389) | `torsionFreeRank`, `isNormalPoly_iff_finiteDimensional_translateVariety`, `torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly` |
| Definition 4 & Remark 4 (`\label{pathologic}`, L441–462) | `IsHigherDerivation`, `higherDerivations`, `compDerivationsOn_isHigherDerivation`, `compDerivationsOn_not_isHigherDerivation_pred`, `exists_isHigherDerivation_not_pred_iff_not_isAlgebraic_rat` |
| Definition 5 (L467–472) | `diffOpSubmodule`, `IsDiffOpAtMost`, `diffOpSet`, `diffOpNoConstSet`, `pointwiseClosure` |
| Theorem 4 (`\label{theorem_KisLac}`, L490–498) | `kissLaczkovich_tfae`, `isHigherDerivation_iff_isMulGenPolyAtMost`, `isHigherDerivation_iff_mem_pointwiseClosure_diffOpSet`, `algebraMap_mem_pointwiseClosure_diffOpSet_and_not_isHigherDerivation` |
| Definition 6 & Remark 5 (`\label{dfn_moment}`, L524–561) | `SatisfiesMomentEq`, `IsAddExponential`, `IsGenMomentSeq`, `IsContGenMomentSeq`, `SatisfiesMulMomentEq`, `IsMulGenMomentSeq` |
| Theorem 5 (`\label{thm_moment}`, L565–575) | `existsUnique_additive_bellPoly_of_isGenMomentSeq`, `isGenMomentSeq_iff_exists_bellPoly`, `exists_cont_bellPoly_of_isContGenMomentSeq`, `exists_mulAdditive_bellPoly_of_isMulGenMomentSeq` |
| Lemma 2 (`\label{lem_variety}`, L583–594) | `mulTranslate`, `quadraticVariety`, `mulTranslate_mem_quadraticVariety`, `isClosed_quadraticVariety` |
| Examples 1–3 (`\label{Ex1}`, L599–677) | `isQuadraticFun_mul_ringHom`, `isQuadraticFun_derivation_sq`, `derivation_sq_div_sq_add`, `isGenMonomial_derivation_pow`, `derivation_pow_div_pow_add` |
| Theorem 6 (`\label{thm_mult}`, L721–951) | `isQuadraticFun_and_multiplicative_iff`, `isQuadraticFun_and_multiplicative_iff_algClosure`, `exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_quadClosed`, `exists_counterexample_thm_mult` |
| Theorem 7 (`\label{thm_add}`, L956–1065) | `mulAdditive_div_sq_iff`, `exists_higherDerivation_two_of_isQuadraticFun_mulAdditive`, `isQuadraticFun_and_mulAdditive_iff` |
| Remark 6 (L1068–1117) | `derivation_sq_eq_four_mul_sub_sq`, `comp_two_derivations_solution_not_example_two`, `isQuadraticFun_mulAdditive_iff_sq` |
| Corollary 2 (L1129–1173) | `isQuadraticFun_and_homMulAdditive_iff_range`, `isQuadraticFun_and_nonUnitalHomMulAdditive_range_subset_iff`, `isQuadraticFun_and_ringEquivMulAdditive_iff`, `exists_counterexample_cor_homMulAdditive` |
| Proposition 1 (`\label{prop_moment1}`, L1187–1338) | `SatisfiesSpadesuit`, `isQuadraticFun_and_moment1_iff`, `isQuadraticFun_and_nonUnitalMoment1_iff`, `isQuadraticFun_moment1_iff_sq` |
| Remark 7 (L1341–1371) | `satisfiesSpadesuit_subtype_iff_isHigherDerivation_two`, `satisfiesSpadesuit_diag_iff_exists_higherDerivation_range`, `satisfiesSpadesuit_diag_range_subset_iff`, `cubic_typo_counterexample`, `exists_counterexample_spadesuit_diag_range` |
| Open Problem (L1373–1386) | `OpenProblemSpadesuitSolutions`, `openProblemSpadesuitSubmodule`, `mem_openProblemSpadesuitSolutions_of_homDerivation_left`, `mem_openProblemSpadesuitSolutions_of_homDerivation_right`, `openProblemSpadesuitSolutions_diag` |
| Theorem 8 (L1392–1450) | `existsUnique_mulAdditive_bellPoly_of_isQuadraticFun_momentSeq`, `exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun`, `exists_higherDerivation_two_of_multiIndexSize_eq_one`, `quadratic_momentSeq_bellPoly_and_higherDerivation_characterization`, `quadratic_momentSeq_of_bellPoly`, `exists_counterexample_thm_polyEq` |

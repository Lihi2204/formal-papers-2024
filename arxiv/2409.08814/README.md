# Automorphisms and Derivations of All Two-Dimensional Algebras over an Arbitrary Field (`arXiv:2409.08814`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Sh. Eshmirzayev and U. Bekbaev, *A description of automorphisms and derivations of all two-dimensional algebras over an arbitrary field* (`arXiv:2409.08814`, staged TeX file `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, compiled lines 1–1420). Every definition, lemma, and theorem in this directory is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2409.08814`)

**Source**: Sh. Eshmirzayev and U. Bekbaev, *A description of automorphisms and derivations of all two-dimensional algebras over an arbitrary field*, `arXiv:2409.08814v3` (`Aut-Der-2dimalg-Arxiv-16.08.26.tex`, compiled lines 1–1420).

All counterexamples, non-vacuity witnesses, and repaired theorems cited below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Repairable Statement Discrepancies

### Discrepancy 1 — Theorem 2.5, $A_{10}(\beta_1)$ boundary guard at $\beta_1 = 4$ and $\beta_1 = 0$

- **Compiled source location**: `Aut-Der-2dimalg-Arxiv-16.08.26.tex:154-163` (`arXiv:2409.08814`, Theorem 2.5).
- **Source statement**: States $A_{10}(\beta_1) \simeq A_{10}(\beta'_1(a))$ subject to
  $$(\beta_1 a^3 - 3a - 1)(\beta_1 a^2 + \beta_1 a + 1)(\beta_1^2 a^3 + 6\beta_1 a^2 + 3\beta_1 a + \beta_1 - 2) \neq 0,$$
  where $\beta'_1(t) = \dfrac{(\beta_1^2 t^3 + 6\beta_1 t^2 + 3\beta_1 t + \beta_1 - 2)^2}{(\beta_1 t^2 + \beta_1 t + 1)^3}$ for $t \neq -\tfrac{1}{2}$ and $\beta'_1(-\tfrac{1}{2}) = 4 - \beta_1$.
- **Discrepancy**: At $\beta_1 = 4$ and $a = -\tfrac{1}{2}$, all three factors of the guard vanish ($\beta_1 a^3 - 3a - 1 = 0$, $\beta_1 a^2 + \beta_1 a + 1 = 0$, and $\beta_1^2 a^3 + 6\beta_1 a^2 + 3\beta_1 a + \beta_1 - 2 = 0$), while for every $a \neq -\tfrac{1}{2}$ the guard forces $\beta'_1(a) \neq 0$. Thus no $a \in \mathbb{F}$ satisfies the guard with $\beta'_1(a) = 0$, even though $A_{10}(4) \simeq A_{10}(0)$ via the invertible basis change $\begin{pmatrix} 1 & 0 \\ -2 & -1 \end{pmatrix}$ (an isomorphism explicitly used later in the proof of Theorem 3.1 on line 760). Similarly, at $\beta_1 = 0$, no finite $a$ realizes $\beta'_1(a) = 0 = \beta_1$.
- **Lean counterexample witness**: `Papers.arxiv_2409_08814.erratum1_algA10_four_zero_rat` (`ClassificationCharNe.lean`), verified over `ℚ` (with standing hypotheses `Module.finrank ℚ _ = 2`, `NonAssocAlgebra.IsNonZeroMul`, `(2 : ℚ) ≠ 0`, `(3 : ℚ) ≠ 0`).
- **Lean repair**: `Papers.arxiv_2409_08814.nonempty_algEquiv_algA10_iff` (`ClassificationCharNe.lean`) and `Papers.arxiv_2409_08814.ClassFormCharNe.SameClass` (`ClassificationTags.lean`) include $\beta'_1 = \beta_1$ and $\beta'_1 = 4 - \beta_1$ unconditionally alongside the guarded rational-function branch for $a \neq -\tfrac{1}{2}$ with $\beta_1 a^2 + \beta_1 a + 1 \neq 0$.

---

### Discrepancy 2 — Theorem 2.6, $A_{8,2}(\beta_1) \simeq A_{10,2}(\beta'_1)$ Artin–Schreier shift

- **Compiled source location**: `Aut-Der-2dimalg-Arxiv-16.08.26.tex:293` (`arXiv:2409.08814`, Theorem 2.6).
- **Source statement**: *"Algebras $A_{8,2}(\beta_1)$ and $A_{10,2}(\beta'_1)$ are isomorphic if and only if there exists $1 \neq s \in F^*$ such that $\beta_1 = s^3 + s$, $\beta'_1 = (1 + s)/s$."*
- **Discrepancy**: On lines 282–292, Theorem 2.6 records the intra-family isomorphism $A_{10,2}(\beta_1) \simeq A_{10,2}(\beta_1 + a + a^2)$ for every $a \in \mathbb{F}$. By transitivity of algebra isomorphism, $A_{8,2}(s^3 + s) \simeq A_{10,2}((1 + s)/s) \simeq A_{10,2}((1 + s)/s + a + a^2)$ for all $a \in \mathbb{F}$. Without the Artin–Schreier shift $+ a + a^2$, $\beta'_1 = 0$ is excluded whenever $s \neq 0, 1$, even though over $\overline{\mathbb{F}_2}$ choosing $s$ with $s^3 + s = 1$ and $a$ with $a^2 + a = (1 + s)/s$ gives $A_{8,2}(1) \simeq A_{10,2}(0)$.
- **Lean counterexample witness**: `Papers.arxiv_2409_08814.erratum2_algA8_one_algA10_zero` (`ClassificationCharTwo.lean`), verified over `AlgebraicClosure (ZMod 2)`.
- **Lean repair**: `Papers.arxiv_2409_08814.ClassFormCharTwo.nonempty_algEquiv_algA8Char2_algA10Char2_iff` (`ClassificationCharTwo.lean`) and `Papers.arxiv_2409_08814.ClassFormCharTwo.SameClass` (`ClassificationTags.lean`) characterize $A_{8,2}(\beta_1) \simeq A_{10,2}(\beta'_1)$ by $\exists s \neq 0, 1,\ \beta_1 = s^3 + s \land \exists a,\ \beta'_1 = (1 + s)s^{-1} + a + a^2$.

---

### Discrepancy 3 — Theorem 2.7, $A_{9,3}(\beta_1)$ boundary guard at $\beta_1 = 1$ and $\beta_1 = 0$

- **Compiled source location**: `Aut-Der-2dimalg-Arxiv-16.08.26.tex:357-366` (`arXiv:2409.08814`, Theorem 2.7).
- **Source statement**: In characteristic $3$, states $A_{9,3}(\beta_1) \simeq A_{9,3}(\beta'_1(a))$ subject to
  $$(\beta_1 a^3 - 1)(\beta_1 a^2 + \beta_1 a + 1)(\beta_1^2 a^3 + \beta_1 + 1) \neq 0,$$
  where $\beta'_1(t) = \dfrac{(\beta_1^2 t^3 + \beta_1 + 1)^2}{(\beta_1 t^2 + \beta_1 t + 1)^3}$ for $t \neq 1$ and $\beta'(1) = 2\beta_1 + 1$.
- **Discrepancy**: In characteristic $3$, at $\beta_1 = 1$ and $a = 1$, all three factors of the guard vanish ($1 - 1 = 0$, $1 + 1 + 1 = 0$, $1 + 1 + 1 = 0$), while for $a \neq 1$ over $\mathbb{F}_3$ ($a \in \{0, 2\}$) we have $\beta'_1(0) = 1 \neq 0$ and $\beta'_1(2) = 1 \neq 0$. Nonetheless, $A_{9,3}(1) \simeq A_{9,3}(2 \cdot 1 + 1) = A_{9,3}(0)$ over $\mathbb{F}_3$ via $\begin{pmatrix} 1 & 0 \\ 1 & -1 \end{pmatrix}$. Likewise, at $\beta_1 = 0$, no finite $a$ realizes $\beta'_1(a) = 0 = \beta_1$.
- **Lean counterexample witness**: `Papers.arxiv_2409_08814.erratum3_algA9_one_zero_zmod3` (`ClassificationCharThree.lean`), verified over `ZMod 3` (complemented by `Papers.arxiv_2409_08814.witness_algA9Char3_zmod3` in `SimilarityClassification.lean`).
- **Lean repair**: `Papers.arxiv_2409_08814.ClassFormCharThree.nonempty_algEquiv_algA9Char3_iff` (`ClassificationCharThree.lean`) and `Papers.arxiv_2409_08814.ClassFormCharThree.SameClass` (`ClassificationTags.lean`) include $\beta'_1 = \beta_1$ and $\beta'_1 = 2\beta_1 + 1$ unconditionally alongside the guarded branch for $a \neq 1$ with $\beta_1 a^2 + \beta_1 a + 1 \neq 0$.

---

### Discrepancy 4 — Theorem 3.2, missing invertibility guard in $\mathrm{Aut}(A_{8,2}(0))$

- **Compiled source location**: `Aut-Der-2dimalg-Arxiv-16.08.26.tex:1203-1210` (`arXiv:2409.08814`, Theorem 3.2).
- **Source statement**: Writes
  $$\mathrm{Aut}(A_{8,2}(0)) = \left\{ \begin{pmatrix} 1 + b & b \\ 0 & 1 \end{pmatrix} : b \in \mathbb{F} \right\}.$$
- **Discrepancy**: An algebra automorphism must be bijective (`det ≠ 0`). Here $\det \begin{pmatrix} 1 + b & b \\ 0 & 1 \end{pmatrix} = 1 + b$, which vanishes when $b = 1$ in characteristic $2$, yielding the singular matrix $\begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$.
- **Lean counterexample witness**: `Papers.arxiv_2409_08814.erratum4_algA8Char2_zero_zmod2` (`AutDerCharTwo.lean`), verified over `ZMod 2` (complemented by `Papers.arxiv_2409_08814.witness_algA8Char2_zmod2` in `SimilarityClassification.lean`).
- **Lean repair**: `Papers.arxiv_2409_08814.autMatrices_algA8Char2_zero` (`AutDerCharTwo.lean`) proves `autMatrices (algA8Char2 0) = {g | ∃ b : F, 1 + b ≠ 0 ∧ g = mat2Mk (1 + b) b 0 1}`.

---

### Discrepancy 5 — Theorem 3.2, quantifier scope of $\beta_1 = d + d^2$ in $\mathrm{Aut}(A_{10,2}(\beta_1))$

- **Compiled source location**: `Aut-Der-2dimalg-Arxiv-16.08.26.tex:1249-1264` (`arXiv:2409.08814`, Theorem 3.2).
- **Source statement**: Writes
  $$\mathrm{Aut}(A_{10,2}(\beta_1)) = \left\{ I, \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \begin{pmatrix} d & 1 \\ 1 + d^2 & d \end{pmatrix}, \begin{pmatrix} d & 1 \\ 1 + d + d^2 & 1 + d \end{pmatrix}, \begin{pmatrix} 1 + d & 1 \\ 1 + d + d^2 & d \end{pmatrix}, \begin{pmatrix} 1 + d & 1 \\ d^2 & 1 + d \end{pmatrix} \right\}, \text{ where } \beta_1 = d + d^2.$$
- **Discrepancy**: Over a characteristic-$2$ field that is not quadratically closed, $\beta_1 = d + d^2$ need not have a root $d \in \mathbb{F}$ (for instance, $\beta_1 = 1$ over $\mathbb{F}_2$, where $d + d^2 = 0$ for all $d \in \mathbb{F}_2$). Scoping $\exists d \in \mathbb{F},\ \beta_1 = d + d^2$ over the entire set would make it empty when no root exists, whereas the first two matrices $I$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ are automorphisms unconditionally for every $\beta_1 \in \mathbb{F}$, and only the four matrices with upper-right entry $b = 1$ depend on a root $d$ of $\beta_1 = d + d^2$.
- **Lean counterexample witness**: `Papers.arxiv_2409_08814.erratum5_algA10Char2_one_zmod2` (`AutDerCharTwo.lean`), verified over `ZMod 2`.
- **Lean repair**: `Papers.arxiv_2409_08814.autMatrices_algA10Char2` (`AutDerCharTwo.lean`) decomposes the set as the union `{1, mat2Mk 1 0 1 1} ∪ {g | ∃ d : F, β₁ = d + d ^ 2 ∧ ...}`.

---

### 2. Formalization Notes (Canonical Domains & Typographical Conventions)

The following items are not mathematical discrepancies on the canonical classification domains, and are recorded for transparency when reading the Lean signatures alongside the TeX source:

1. **Canonical parameter domain in $\mathrm{Der}(A_{2,2}(\alpha_1, \alpha_4, \beta_2))$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:1090`)**: Theorem 3.2 is explicitly scoped to *"the algebras, listed in Theorem 2.6"* (line 1085), where $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ carries the canonical domain constraint $\alpha_4 \neq 0 \lor (\alpha_4 = 0 \land \beta_2 = 1)$ (lines 204–209). On that canonical domain, $\alpha_4 \neq 0 \lor \beta_2 \neq 1$ is equivalent to $\alpha_4 \neq 0$, and $\mathrm{Der}(A_{2,2}(\alpha_1, \alpha_4, \beta_2)) = \{0\}$ holds (`derMatrices_algA2Char2_of_ne`). Outside Theorem 2.6's canonical domain (when $\alpha_4 = 0$ and $\beta_2 \neq 1$), `derMatrices_algA2Char2_zero` and `algA2Char2_zero_zero_der_ne_singleton_zero_zmod2` (`AutDerCharTwo.lean`) show that the derivation space is $1$-dimensional (`mat2Mk 0 0 c (c * (1 + β₂))`).
2. **Boundary parameter $\beta_1 = 4$ in Theorem 3.1, $A_{10}(\beta_1)$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:483-498, 760`)**: Theorem 3.1 lists $\mathrm{Aut}(A_{10}(\beta_1))$ and $\mathrm{Der}(A_{10}(\beta_1))$ for $\beta_1 \neq 0, 4$ and $\beta_1 = 0$, noting in the proof (line 760) that $\beta_1 = 4$ reduces to $\beta_1 = 0$ via $A_{10}(4) \simeq A_{10}(0)$. For completeness on every `ClassFormCharNe.a10 β₁` tag in the standard basis, `AutDerCharNe.lean` also proves the explicit $\beta_1 = 4$ formulas `autMatrices_algA10_four` and `derMatrices_algA10_four`.
3. **Minor typographical slips in compiled TeX**:
   - Line 227: writes $\mathbf{c} = (\alpha_1, \beta_1, \beta_2) \in \mathbb{F}^2$ for $\mathbb{F}^3$ in $A_{4,2}(\mathbf{c})$.
   - Line 450: writes $Der(A_6(\alpha_1, \beta_1)) = \{0\}$ for $Der(A_6(\alpha_1, \alpha_4)) = \{0\}$.
   - Line 1151: writes $Der(A_{5,2}(1, 0)) = \begin{pmatrix} 0 & 0 \\ c & 0 \end{pmatrix}$ without set braces or $: c \in \mathbb{F}$.
   - Line 1215: writes $a, b \in \mathbb{F}$ for $a, c \in \mathbb{F}$ in $Der(A_{8,2}(0)) = \left\{\begin{pmatrix} a & a \\ c & c \end{pmatrix} : \dots\right\}$.
   - Lines 1348, 1363, 1366: write $Aut_{8,3}(\beta_1)$ for $Aut(A_{8,3}(\beta_1))$, $\{I \cup \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}\}$ for $\{I, \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}\}$, and omit a closing parenthesis / opening set brace in $Der(A_{9,3}(\beta_1))$.

## Source & Attribution

- **Title**: *A description of automorphisms and derivations of all two-dimensional algebras over an arbitrary field*
- **Author(s)**: Sh. Eshmirzayev, U. Bekbaev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.08814 (`arXiv:2409.08814`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Over an arbitrary field `F` (`[Field F]`), the paper studies general non-unital, non-associative two-dimensional `F`-algebras (`[NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]` with `Module.finrank F A = 2`), represented in coordinates via `TwoDimAlgebra.StructMatrix F`, intrinsic non-unital algebra automorphisms `A ≃ₙₐ[F] A`, and intrinsic derivation Lie algebras `TauCeti.derivationLieAlgebra F A`.

All compiled mathematical content of Sections 1–3 (`Aut-Der-2dimalg-Arxiv-16.08.26.tex`, lines 1–1420) is formalized:

1. **Section 2, Definitions 2.1–2.4 & Equation (2.1)** (`MatrixBridge.lean`): For any $m$-dimensional algebra `A` with basis `b : Module.Basis (Fin m) F A`, the $m \times m^2$ matrix of structure constants `mscMatrix b` characterizes multiplication (`repr_mul_eq_mscMatrix_mulVec`), algebra homomorphisms (`map_mul_iff_toMatrix_mscMatrix`), algebra isomorphisms (`nonempty_algEquiv_iff_exists_gl_mscMatrix`), automorphisms (`automorph_iff_toMatrix_mscMatrix`), and derivations (`mem_derivationLieAlgebra_iff_toMatrix_mscMatrix`) via Kronecker products `Matrix.kroneckerMap (· * ·)`.
2. **Section 2, Theorems 2.5–2.7** (`CanonicalAlgebras.lean`, `ClassificationTags.lean`, `ClassificationCharNe.lean`, `ClassificationCharTwo.lean`, `ClassificationCharThree.lean`): Canonical structure-constants classification of all non-trivial two-dimensional algebras (`NonAssocAlgebra.IsNonZeroMul A`) into:
   - $A_1 \dots A_{12}$ when $\mathrm{Char}(F) \neq 2, 3$ (`exists_algEquiv_and_unique_classFormCharNe`),
   - $A_{1,2} \dots A_{11,2}$ when $\mathrm{Char}(F) = 2$ (`exists_algEquiv_and_unique_classFormCharTwo`),
   - $A_{1,3} \dots A_{11,3}$ when $\mathrm{Char}(F) = 3$ (`exists_algEquiv_and_unique_classFormCharThree`),
   together with necessary and sufficient intra-family and cross-family parameter isomorphism conditions (`SameClass`). Notice that in the source paper Theorems 2.5–2.7 are recalled from Bekbaev's classification paper; here they are proved in full from first principles over an arbitrary field `F` under standard Lean axioms.
3. **Section 3, Relative Trace Covariance, `(SE4)`, & Theorems 3.1–3.3** (`TraceReductions.lean`, `AutDerCharNe.lean`, `AutDerCharTwo.lean`, `AutDerCharThree.lean`): Relative trace matrix $P(M)$ covariance (`traceMatrix_changeBasis`, `traceMatrix_mul_aut`, `traceMatrix_mul_der`), the 8-equation derivation system `(SE4)` (`mem_derMatrices_mat2Mk_iff`), and complete explicit $2 \times 2$ matrix sets `autMatrices` and `derMatrices` (plus intrinsic `Subsingleton (M.Alg ≃ₙₐ[F] M.Alg)` and `TauCeti.derivationLieAlgebra F M.Alg = ⊥` rigidity corollaries) across every canonical family in characteristic $\neq 2, 3$ (Theorem 3.1, including the boundary parameter $A_{10}(4)$), characteristic $2$ (Theorem 3.2), and characteristic $3$ (Theorem 3.3).
4. **Arbitrary-Field Similarity Synthesis & Zero-Multiplication Algebras** (`SimilarityClassification.lean`): Basis transition conjugation laws (`autMatricesOfBasis_eq_conj_struct`, `derMatricesOfBasis_eq_conj_struct`, `autMatrices_changeBasis_eq`, `derMatrices_changeBasis_eq`), exhaustive canonical-tag coverage (`autMatrices_exhaustive`, `derMatrices_exhaustive`), trivial zero-multiplication algebras (`autMatrices_zero`, `derMatrices_zero`, `aut_derMatricesOfBasis_of_not_isNonZeroMul`), and combined arbitrary-field theorems (`arbitraryField_classification_and_autDer`, `allTwoDimAlgebras_classification`).

## Module Map

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| `Papers/arxiv_2409_08814.lean` | Root umbrella re-exporting all submodules | Sections 1–3 |
| `Papers/arxiv_2409_08814/MatrixBridge.lean` | $m$-dimensional `mscMatrix`, Kronecker characterizations, $2 \times 2$ / $4 \times 4$ matrix bridges | Section 2, Defs. 2.1–2.4, Eq. (2.1) (lines 58–96) |
| `Papers/arxiv_2409_08814/TraceReductions.lean` | `autMatrices`, `derMatrices`, `(SE4)` system, $P(M)$ trace reductions | Section 3 (lines 545–569, 901–928) |
| `Papers/arxiv_2409_08814/CanonicalAlgebras.lean` | Canonical `StructMatrix` families $A_1 \dots A_{12}$, $A_{1,2} \dots A_{11,2}$, $A_{1,3} \dots A_{11,3}$ | Section 2, Thms. 2.5–2.7 (lines 99–397) |
| `Papers/arxiv_2409_08814/ClassificationTags.lean` | `ClassFormCharNe`, `ClassFormCharTwo`, `ClassFormCharThree`, `SameClass` | Section 2, Thms. 2.5–2.7 (lines 99–397) |
| `Papers/arxiv_2409_08814/ClassificationCharNe.lean` | Proof of Theorem 2.5 ($\mathrm{Char}(F) \neq 2, 3$) and `erratum1_algA10_four_zero_rat` | Section 2, Thm. 2.5 (lines 99–191) |
| `Papers/arxiv_2409_08814/ClassificationCharTwo.lean` | Proof of Theorem 2.6 ($\mathrm{Char}(F) = 2$) and `erratum2_algA8_one_algA10_zero` | Section 2, Thm. 2.6 (lines 193–305) |
| `Papers/arxiv_2409_08814/ClassificationCharThree.lean` | Proof of Theorem 2.7 ($\mathrm{Char}(F) = 3$) and `erratum3_algA9_one_zero_zmod3` | Section 2, Thm. 2.7 (lines 307–397) |
| `Papers/arxiv_2409_08814/AutDerCharNe.lean` | Proof of Theorem 3.1 ($\mathrm{Char}(F) \neq 2, 3$) and rigidity corollaries | Section 3, Thm. 3.1 (lines 408–1083) |
| `Papers/arxiv_2409_08814/AutDerCharTwo.lean` | Proof of Theorem 3.2 ($\mathrm{Char}(F) = 2$), `erratum4_algA8Char2_zero_zmod2`, `erratum5_algA10Char2_one_zmod2` | Section 3, Thm. 3.2 (lines 1085–1277) |
| `Papers/arxiv_2409_08814/AutDerCharThree.lean` | Proof of Theorem 3.3 ($\mathrm{Char}(F) = 3$) and rigidity corollaries | Section 3, Thm. 3.3 (lines 1279–1413) |
| `Papers/arxiv_2409_08814/SimilarityClassification.lean` | Basis conjugation laws, exhaustive tag coverage, arbitrary-field synthesis, concrete witnesses | Sections 1–3 (lines 52–1413) |

## Key Declarations & Concrete Witnesses

- **Headline arbitrary-field synthesis**:
  - `Papers.arxiv_2409_08814.arbitraryField_classification_and_autDer`
  - `Papers.arxiv_2409_08814.allTwoDimAlgebras_classification`
- **Characteristic-specific classifications (Theorems 2.5–2.7)**:
  - `Papers.arxiv_2409_08814.exists_algEquiv_and_unique_classFormCharNe`
  - `Papers.arxiv_2409_08814.exists_algEquiv_and_unique_classFormCharTwo`
  - `Papers.arxiv_2409_08814.exists_algEquiv_and_unique_classFormCharThree`
- **Exhaustive canonical automorphism and derivation tables (Theorems 3.1–3.3)**:
  - `Papers.arxiv_2409_08814.ClassFormCharNe.autMatrices_exhaustive` and `Papers.arxiv_2409_08814.ClassFormCharNe.derMatrices_exhaustive`
  - `Papers.arxiv_2409_08814.ClassFormCharTwo.autMatrices_exhaustive` and `Papers.arxiv_2409_08814.ClassFormCharTwo.derMatrices_exhaustive`
  - `Papers.arxiv_2409_08814.ClassFormCharThree.autMatrices_exhaustive` and `Papers.arxiv_2409_08814.ClassFormCharThree.derMatrices_exhaustive`
- **Concrete intended-domain witnesses**:
  - `Papers.arxiv_2409_08814.witness_ratProd` ($\mathbb{Q} \times \mathbb{Q} \simeq A_3(1/2, 2, 1/2)$ in characteristic $0 \neq 2, 3$)
  - `Papers.arxiv_2409_08814.witness_algA8Char2_zmod2` ($A_{8,2}(1)$ over `ZMod 2` in characteristic $2$)
  - `Papers.arxiv_2409_08814.witness_algA9Char3_zmod3` ($A_{9,3}(2)$ over `ZMod 3` in characteristic $3$)

## Statement Discrepancies and Repairs

Five minor boundary/parameter statement discrepancies in the compiled preprint (`Aut-Der-2dimalg-Arxiv-16.08.26.tex`, lines 1–1420) were identified during formalization and resolved with both machine-checked counterexample witnesses and sharp repaired theorems:

1. **Theorem 2.5, $A_{10}(\beta_1)$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:154-163`)**: Nonvanishing guard excludes $a = -1/2$ at $\beta_1 = 4$, omitting $A_{10}(4) \simeq A_{10}(0)$ (`Papers.arxiv_2409_08814.erratum1_algA10_four_zero_rat`; repaired in `Papers.arxiv_2409_08814.nonempty_algEquiv_algA10_iff`).
2. **Theorem 2.6, $A_{8,2}(\beta_1) \simeq A_{10,2}(\beta'_1)$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:293`)**: Cross-family condition omits the Artin–Schreier shift $+ a + a^2$ (`Papers.arxiv_2409_08814.erratum2_algA8_one_algA10_zero`; repaired in `Papers.arxiv_2409_08814.ClassFormCharTwo.nonempty_algEquiv_algA8Char2_algA10Char2_iff`).
3. **Theorem 2.7, $A_{9,3}(\beta_1)$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:357-366`)**: Nonvanishing guard excludes $a = 1$ at $\beta_1 = 1$ in characteristic $3$, omitting $A_{9,3}(1) \simeq A_{9,3}(0)$ (`Papers.arxiv_2409_08814.erratum3_algA9_one_zero_zmod3`; repaired in `Papers.arxiv_2409_08814.ClassFormCharThree.nonempty_algEquiv_algA9Char3_iff`).
4. **Theorem 3.2, $\mathrm{Aut}(A_{8,2}(0))$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:1203-1210`)**: Omits the invertibility guard $1 + b \neq 0$ (`Papers.arxiv_2409_08814.erratum4_algA8Char2_zero_zmod2`; repaired in `Papers.arxiv_2409_08814.autMatrices_algA8Char2_zero`).
5. **Theorem 3.2, $\mathrm{Aut}(A_{10,2}(\beta_1))$ (`Aut-Der-2dimalg-Arxiv-16.08.26.tex:1249-1264`)**: Scoping `where β₁ = d + d²` across all six matrices excludes $I$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ when $\beta_1 = d + d^2$ has no root in $F$ (`Papers.arxiv_2409_08814.erratum5_algA10Char2_one_zmod2`; repaired in `Papers.arxiv_2409_08814.autMatrices_algA10Char2`).

Full details and minor typographical notes are recorded in [Formalization Notes](#formalization-notes).

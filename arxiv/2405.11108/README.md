# Transposed Poisson Structures on Witt-Type Algebras (`arXiv:2405.11108`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Transposed Poisson structures on Witt-type algebras* by Ivan Kaygorodov, Abror Khudoyberdiyev, and Zarina Shermatova (`arXiv:2405.11108`).

All definitions, intermediate lemmas, main theorems, and statement errata counterexamples and sharp repairs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical transposed Poisson and graded $\delta$-derivation APIs from `PaperLib` and constructing all Lie algebras on `AddMonoidAlgebra ℂ _`. Detailed notes on two repairable statement discrepancies (including formally proved counterexamples and repairs) are recorded in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Transposed Poisson structures on Witt-type algebras*
- **Author(s)**: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina Shermatova
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.11108 (`arXiv:2405.11108v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited literature results**: Both external theorems cited in `main.tex` — `[FKL]` Theorem `dif` on $\mathcal{W}(a, b)$ and `[kk23]` Proposition 16 on $W_0(G)$ — are proved unconditionally under standard Lean axioms rather than axiomatized (`WittAB.lean` and `WittGroup.lean`).
- **Source discrepancies**: Two repairable statement discrepancies in the preprint (`Lemma l01` without finite generation, and the `n ≠ 0` recurrence formulas `(i)`–`(ii)` in `Theorem main3`) are formally disproved by explicit counterexamples and sharply repaired in `Papers.arxiv_2405_11108.Preliminaries` and `Papers.arxiv_2405_11108.HeisenbergWitt`; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source section |
| :--- | :--- | :--- |
| `Papers/arxiv_2405_11108.lean` | Umbrella re-export of all nine modules | All |
| `Papers/arxiv_2405_11108/Preliminaries.lean` | `IsHalfDerivation`, invariance of `[L, L]` and `Ann(L)`, `IsPoissonMul`, `comm_ad`, `eq_sum_gradeProj_of_mem`, `lemma_l01_counterexample` | Section 1 (`Preliminaries`, `main.tex:335-379, 431-439`) |
| `Papers/arxiv_2405_11108/WittAB.lean` | `WittAB a b`, `eulerDeriv`, proof of `[FKL]` Theorem `dif` | Section 2 (`main.tex:475-486`) |
| `Papers/arxiv_2405_11108/SchrodingerWittDefs.lean` | `SchrodingerWitt a b s`, `equivHalf`, `subalgebraHom`, `halfGrading`, `commMul`, `mutationMul` | Section 2 (`main.tex:446-454, 459-476, 779-785, 856-861, 863-866`) |
| `Papers/arxiv_2405_11108/SchrodingerWittHalfDeriv.lean` | Lemmas `12even` and `lemm10`, `b ≠ -1` triviality, Theorem `main2` | Section 2 (`main.tex:490-651`) |
| `Papers/arxiv_2405_11108/SchrodingerWittPoisson.lean` | Transposed Poisson classification on $\mathcal{W}(a, -1, s)$ and non-Poisson proof | Section 2 (`main.tex:790-793`) |
| `Papers/arxiv_2405_11108/WittGroupDefs.lean` | `WittAlgebra G F f₀`, `WittGroup G n`, `wittDeriv`, `grading`, `mutationMul` | Section 3 (`main.tex:879-885, 1031-1046`) |
| `Papers/arxiv_2405_11108/WittGroup.lean` | Theorem `main5`, Theorem `tpwn`, and Remark `ab1` for all $n \in \mathbb{Z}$ and monoids $F$ | Section 3 (`main.tex:888-924, 927-1010, 1018-1050`) |
| `Papers/arxiv_2405_11108/HeisenbergWittDefs.lean` | `HeisenbergWitt G n`, `hwDeriv`, `grading`, basis and bracket API | Section 4 (`main.tex:1056-1063`) |
| `Papers/arxiv_2405_11108/HeisenbergWitt.lean` | Theorem `main3` (`n = 0` & `n ≠ 0`), statement errata counterexamples, and final non-existence theorem | Section 4 (`main.tex:1066-1068, 1071-1100, 1180-1350, 1353-1361`) |

## Main Formalized Results

### Section 1: Preliminaries
- **Transposed Poisson structures and $\frac{1}{2}$-derivations** (`main.tex:339-361`): Reuses `LieAlgebra.IsTransposedPoissonMul`, `LieAlgebra.IsTransposedPoissonAlgebra`, and `LieAlgebra.IsDeltaDerivation` (`PaperLib.Algebra.TransposedPoisson.LieStructure`, `PaperLib.Algebra.Lie.DeltaDerivation.Basic`) via `Papers.arxiv_2405_11108.IsHalfDerivation` and `Papers.arxiv_2405_11108.IsPoissonMul`.
- **Trivial $\frac{1}{2}$-derivations and invariance of $[\mathfrak{L}, \mathfrak{L}]$ and $\operatorname{Ann}(\mathfrak{L})$** (`main.tex:366-367`): `Papers.arxiv_2405_11108.IsTrivialHalfDerivation`, `Papers.arxiv_2405_11108.isHalfDerivation_smul_id`, `Papers.arxiv_2405_11108.IsHalfDerivation.mem_derivedSeries_one`, `Papers.arxiv_2405_11108.IsHalfDerivation.map_derivedSeries_one_le`, `Papers.arxiv_2405_11108.IsHalfDerivation.mem_center`, and `Papers.arxiv_2405_11108.IsHalfDerivation.map_center_le`.
- **Lemma `l01`** (`main.tex:374-379`): Counterexample without finite generation in `Papers.arxiv_2405_11108.lemma_l01_counterexample`; repaired under finite generation in `LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule`, and bypassed in Sections 3–4 via `Papers.arxiv_2405_11108.eq_sum_gradeProj_of_mem`.
- **Lemma `l1` and triviality criterion** (`main.tex:431-439`): Reuses `LieAlgebra.IsTransposedPoissonMul.isDeltaDerivation_mulLeft` and `LieAlgebra.not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id`; orthogonality between Poisson and transposed Poisson structures is proved in `Papers.arxiv_2405_11108.not_isPoissonMul_of_isTransposedPoissonMul`.

### Section 2: Deformative Schrödinger-Witt Algebras $\mathcal{W}(a, b, s)$
- **Lie algebra and isomorphism** (`main.tex:446-454, 459-476`): `Papers.arxiv_2405_11108.SchrodingerWitt`, `Papers.arxiv_2405_11108.SchrodingerWitt.equivHalf` ($\mathcal{W}(a + 1, b, 0) \simeq \mathcal{W}(a, b, \frac{1}{2})$), `Papers.arxiv_2405_11108.SchrodingerWitt.subalgebraHom` ($\mathcal{W}(a, b) \hookrightarrow \mathcal{W}(a, b, s)$), and `Papers.arxiv_2405_11108.SchrodingerWitt.halfGrading`.
- **Theorem `dif` (`[FKL]`)** (`main.tex:480-486`): `Papers.arxiv_2405_11108.WittAB.halfDeriv_trivial_of_ne_neg_one` (`b ≠ -1`) and `Papers.arxiv_2405_11108.WittAB.halfDeriv_neg_one` (`b = -1`).
- **Lemmas `12even` and `lemm10`, and $b \neq -1$ corollary** (`main.tex:491-641`): `Papers.arxiv_2405_11108.homogeneous_even_halfDeriv_ne_neg_one`, `Papers.arxiv_2405_11108.homogeneous_odd_halfDeriv_ne_neg_one`, `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_neg_one_half`, `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_neg_one`, and `Papers.arxiv_2405_11108.not_isTransposedPoissonAlgebra_of_ne_neg_one`.
- **Theorem `main2` ($b = -1$)** (`main.tex:643-651`): `Papers.arxiv_2405_11108.halfDeriv_neg_one_half`, `Papers.arxiv_2405_11108.halfDeriv_neg_one`, and `Papers.arxiv_2405_11108.isHalfDerivation_iff_exists_commMul`.
- **Transposed Poisson classification on $\mathcal{W}(a, -1, s)$** (`main.tex:790-793`): `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra_half`, `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra`, `Papers.arxiv_2405_11108.isTransposedPoissonAlgebra_mutationMul`, and `Papers.arxiv_2405_11108.isTransposedPoissonAlgebra_iff_exists_mutation`.

### Section 3: Not-Finitely Graded Witt Algebras $W_n(G)$ and $W_{f_0}(G, F)$
- **Theorem `main5`** (`main.tex:888-893`): `Papers.arxiv_2405_11108.halfDeriv_wittGroup` (and general `Papers.arxiv_2405_11108.halfDeriv_wittAlgebra`).
- **Theorem `tpwn`** (`main.tex:987-1010, 1018-1027`): `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra_wittGroup` and `Papers.arxiv_2405_11108.isTransposedPoissonAlgebra_mutationMul_wittGroup`.
- **Remark `ab1`** (`main.tex:1031-1046`): Generalized to arbitrary additive submonoids `F : AddSubmonoid ℂ` and `f₀ : F` via `Papers.arxiv_2405_11108.WittAlgebra`, `Papers.arxiv_2405_11108.halfDeriv_wittAlgebra`, `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra_wittAlgebra`, and `Papers.arxiv_2405_11108.isTransposedPoissonAlgebra_mutationMul_wittAlgebra`.

### Section 4: Not-Finitely Graded Heisenberg-Witt Algebras $HW_n(G)$
- **Theorem `main3` (`n = 0`)** (`main.tex:1071-1075`): `Papers.arxiv_2405_11108.halfDeriv_zero` and converse `Papers.arxiv_2405_11108.isHalfDerivation_shiftSum_zero`.
- **Theorem `main3` (`n ≠ 0`) and statement errata** (`main.tex:1076-1090`): Sharp triviality in `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_zero`, literal form in `Papers.arxiv_2405_11108.main3_ne_zero_literal`, and recurrence counterexamples in `Papers.arxiv_2405_11108.errata_main3_no_nonzero_finsupp`, `Papers.arxiv_2405_11108.errata_main3_clause_i_counterexample`, and `Papers.arxiv_2405_11108.errata_main3_clause_ii_counterexample`.
- **Final non-existence theorem** (`main.tex:1340-1350, 1353-1361`): `Papers.arxiv_2405_11108.eq_zero_of_isTransposedPoissonMul` and `Papers.arxiv_2405_11108.not_isTransposedPoissonAlgebra` for every `n : ℤ` and nontrivial `G : AddSubgroup ℂ`.

## Formalization Notes

This file records discrepancies identified in `main.tex` (`arXiv:2405.11108`) during formalization, together with standard-Lean-axioms counterexamples and sharp repairs in `Papers/arxiv_2405_11108/`.

### 1. Lemma `l01` (`main.tex:374-379`): Missing Finite-Generation Hypothesis

- **Compiled claim (`main.tex:374-379`, `arXiv:2405.11108`)**:
  > Let $\mathfrak{L} = \bigoplus_{g \in G} \mathfrak{L}_g$ be a $G$-graded Lie algebra. Then $\Delta(\mathfrak{L}) = \bigoplus_{g \in G} \Delta_g(\mathfrak{L})$.
- **Discrepancy**: The statement (`main.tex:374-379`) omits a finite-generation hypothesis on $\mathfrak{L}$ (and Lemma `l01` is later invoked at `main.tex:905-906` and `1098-1099` on the infinitely generated algebras $W_n(G)$ and $HW_n(G)$). Without finite generation, a $\frac{1}{2}$-derivation need not have finitely many nonzero homogeneous components.
- **Formal counterexample (standard Lean axioms)**:
  `Papers.arxiv_2405_11108.lemma_l01_counterexample` (`Papers/arxiv_2405_11108/Preliminaries.lean`) constructs the infinite-dimensional $\mathbb{Z}$-graded abelian Lie algebra `AbelianGradedLie` over $\mathbb{C}$ (`ℤ →₀ ℂ`) and the $\frac{1}{2}$-derivation `doubleIndexEnd` ($e_k \mapsto e_{2k}$), proving that its homogeneous projection `gradeProj` is nonzero for every $g \in \mathbb{Z}$ and hence `doubleIndexEnd` does not lie in $\bigoplus_{g \in \mathbb{Z}} \Delta_g(\mathfrak{L})$.
- **Repair and downstream impact**:
  - Under the missing finite-generation assumption, the direct-sum decomposition holds (`LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule` in `PaperLib.Algebra.Lie.DeltaDerivation.Graded`).
  - For arbitrary $G$-graded Lie algebras (including $W_n(G)$ and $HW_n(G)$), evaluating $\varphi$ at any homogeneous element $x \in \mathfrak{L}_h$ only involves finitely many components of $\varphi(x)$ (`Papers.arxiv_2405_11108.eq_sum_gradeProj_of_mem`), which suffices to prove Theorems `main5`, `tpwn`, `main3`, and the final non-existence theorem unconditionally.

### 2. Theorem `main3`, `n ≠ 0` Recurrence Clauses `(i)`–`(ii)` (`main.tex:1076-1090`, proof `1258-1275`)

- **Compiled claims (`main.tex:1076-1090`, `arXiv:2405.11108`)**:
  In the $n \neq 0$ branch of Theorem `main3`, `main.tex:1081-1089` expresses the coefficients $a^{d, k}$ ($d \in G \setminus \{0\}$) from the recurrence (`n10`) $d \, a^{d, k} + (k - n) \, a^{d, k - n} = 0$ via:
  - `(i)` (`main.tex:1086`): for $t \in \mathbb{Z}_+ \setminus \{0\}$ and $m \in \{1, \dots, |n| - 1\}$,
    $$a^{d, tn + m} = (-1)^t d^{-t} \left(\prod_{p=1}^{t-1} (pn + m)\right) a^{d, m},$$
  - `(ii)` (`main.tex:1088`): for $t \in \mathbb{Z}_- \setminus \{0\}$ and $m \in \{0, \dots, |n| - 1\}$,
    $$a^{d, tn + m} = d^t \left(\prod_{p=1}^{t} (pn - m)\right)^{-1} a^{d, m}.$$
- **Discrepancies**:
  1. **Finite-support vanishing**: Any $\frac{1}{2}$-derivation $\varphi$ sends $L_{0,0}$ to an element of $HW_n(G)$, so $(a^{d, k})_{k \in \mathbb{Z}}$ is finitely supported. When $d \neq 0$ and $n \neq 0$, no nonzero finitely supported sequence satisfies (`n10`) (`Papers.arxiv_2405_11108.errata_main3_no_nonzero_finsupp`), so every $\frac{1}{2}$-derivation of $HW_n(G)$ ($n \neq 0$) is trivial ($\varphi = a^{0,0}\,\mathrm{id}$). Because $a^{d, k} = 0$ for all $d \neq 0$, the literal equations of `main.tex:1076-1090` are vacuously satisfied (`Papers.arxiv_2405_11108.main3_ne_zero_literal`), though they describe only the zero family.
  2. **Omitted $p = 0$ factor in `(i)` (`main.tex:1086`)**: For general (non-finitely-supported) sequences solving (`n10`), iterating (`n10`) yields $\prod_{p=0}^{t-1} (pn + m)$ (starting at $p = 0$, giving the extra factor $m$); starting at $p = 1$ misses the factor $m$.
  3. **Empty product and inverted exponent in `(ii)` (`main.tex:1088`)**: Because $t < 0$, the product $\prod_{p=1}^{t} (pn - m)$ is empty, and iterating (`n10`) downward gives $d^{-t}$ (a positive power of $d$) in the numerator rather than $d^t$, along with shifted index limits.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2405_11108.errata_main3_no_nonzero_finsupp`: every finitely supported solution `a : ℤ →₀ ℂ` to `(n10)` vanishes when `d ≠ 0` and `n ≠ 0`.
  - `Papers.arxiv_2405_11108.errata_main3_clause_i_counterexample`: for $n = 3, d = 1$, constructs an explicit sequence $a : \mathbb{Z} \to \mathbb{C}$ satisfying `(n10)` everywhere with $a(2) = 1$ and $a(5) = -2$, whereas literal clause `(i)` at $t = 1, m = 2$ evaluates to $-1 \neq -2$.
  - `Papers.arxiv_2405_11108.errata_main3_clause_ii_counterexample`: for $n = 2, d = 2$, constructs an explicit sequence $a : \mathbb{Z} \to \mathbb{C}$ satisfying `(n10)` everywhere with $a(1) = 1$ and $a(-1) = 2$, whereas literal clause `(ii)` at $t = -1, m = 1$ evaluates to $2^{-1} \neq 2$.
- **Sharp repair**:
  `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_zero` (`Papers/arxiv_2405_11108/HeisenbergWitt.lean`) proves that for every $n \neq 0$ and nontrivial $G : \mathrm{AddSubgroup}\ \mathbb{C}$, every $\frac{1}{2}$-derivation of $HW_n(G)$ is trivial (`IsTrivialHalfDerivation φ`), and `Papers.arxiv_2405_11108.main3_ne_zero_literal` recovers the literal statement with $a = 0$.

### 3. Minor Proof-Presentation Notes

These items do not affect theorem statements and are handled directly in the Lean proofs:

- **Proof of Lemma `lemm10` (`main.tex:597, 616-620, 627-633`)**: `main.tex:597` prints $L_{n+m+j+\frac{1}{2}}$ (for $L_{n+m+j+1}$), `main.tex:616` shifts the $L$-index by $+\frac{3}{2}$ rather than $+1$, and `main.tex:627-633` divides by $(n - m - j)(2(n+m)+a+1)$; the formalization in `homogeneous_odd_halfDeriv_ne_neg_one` avoids division by cross-multiplying polynomial identities (`linear_combination`).
- **Remark `ab1` (`main.tex:1037`)**: Assuming $F$ is a nontrivial additive submonoid of $\mathbb{C}$ is not needed for the classification; `halfDeriv_wittAlgebra` and `exists_mutation_of_isTransposedPoissonAlgebra_wittAlgebra` hold for every `F : AddSubmonoid ℂ`.
- **Final theorem (`main.tex:1353-1354`)**: When $n = 0$, the expansion in `main.tex:1353-1354` sums over $d \in G \setminus \{0\}$ and omits the $d = 0$ term ($0 \in G \cap \mathbb{Z}$); `eq_zero_of_isTransposedPoissonMul` eliminates all $k \in G \cap \mathbb{Z}$ including $k = 0$ by comparing $L$- and $H$-components.

# Maps on the mirror Heisenberg-Virasoro algebra, II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies and index typos observed while formalizing the compiled LaTeX source `main.tex` (`arXiv:2405.07014`) of Xuelian Guo, Ivan Kaygorodov, and Liming Tang, *Maps on the mirror Heisenberg-Virasoro algebra, II*. The two mathematical statement discrepancies in Sections 1–2 below are accompanied by machine-checked counterexamples on the complex mirror Heisenberg–Virasoro algebra $\mathfrak{D}$ (`MHV`) and sharp amended statements, while Section 3 records three typographical index misprints in the printed equations of $(\star)$ and $(\ast)$ corrected relative to the paper's own proofs.

---

### 1. Sufficiency of $\Upsilon_\Omega$ in the Classification of Lie Biderivations on $\mathfrak{D}$ (Section 1.1, Theorem 6)

- **Compiled source location (`arXiv:2405.07014`)**: `main.tex`, Section 1.1, Theorem 6 (lines 236–263).
- **Note**:
  Theorem 6 states that a bilinear map $f$ on $\mathfrak{D}$ is a Lie biderivation if and only if $f(x, y) = \lambda [x, y] + \Upsilon_\Omega(x, y)$ for some $\lambda \in \mathbb{C}$ and finitely supported sequence $\Omega = (\mu_k)_{k \in \mathbb{Z}}$, where $\Upsilon_\Omega(d_m, d_n) = \sum_{k \in \mathbb{Z}} (k + \frac{1}{2})\mu_k h_{m+n+k+1/2}$ and $\Upsilon_\Omega$ vanishes on all other basis pairs.
  In the proof (lines 257–260), the authors infer that $\Upsilon_\Omega$ lifts from $\widetilde{\mathfrak{D}} \cong \mathfrak{D}/Z(\mathfrak{D})$ to $\mathfrak{D}$ simply by defining $\Upsilon_\Omega$ to vanish on $Z(\mathfrak{D}) = \langle \mathbf{c}, \mathbf{l} \rangle$. However, in $\mathfrak{D}$ (unlike in $\widetilde{\mathfrak{D}}$), the Heisenberg elements satisfy $[h_{m+1/2}, h_{n+1/2}] = (m + \frac{1}{2})\delta_{m+n+1,0}\mathbf{l} \neq 0$. Evaluating the left Leibniz identity for $\Upsilon_\Omega$ on $(d_m, h_{r+1/2}, d_n)$ gives
  $$\Upsilon_\Omega([d_m, h_{r+1/2}], d_n) = 0,$$
  whereas
  $$[\Upsilon_\Omega(d_m, d_n), h_{r+1/2}] + [d_m, \Upsilon_\Omega(h_{r+1/2}, d_n)] = \sum_{k \in \mathbb{Z}} \left(k + \tfrac{1}{2}\right)\mu_k [h_{m+n+k+1/2}, h_{r+1/2}] = \left(m + n + r + \tfrac{1}{2}\right)\left(r + \tfrac{1}{2}\right)\mu_{-m-n-r-1}\,\mathbf{l},$$
  which is nonzero whenever $\Omega \neq 0$ (choosing $r = -m - n - k - 1$ for any $k$ with $\mu_k \neq 0$). In particular, for $\Omega = \delta_0$ ($\mu_0 = 1$ and $\mu_k = 0$ for $k \neq 0$) and $(m, r, n) = (0, -1, 0)$, the discrepancy is $\frac{1}{4}\mathbf{l} \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2405_07014.upsilon_single_zero_not_isLieBiderivation` (`Papers/arxiv_2405_07014/MHVBiderivation.lean`).
- **Formalized statement**: Necessity holds (`IsLieBiderivation.mhv_eq_inner_add_upsilon`, in fact with $\Omega = 0$), and the sharp repaired characterization (`isLieBiderivation_mhv_iff` in `Papers/arxiv_2405_07014/MHVBiderivation.lean`) is that a bilinear map $f$ on $\mathfrak{D}$ is a Lie biderivation if and only if $f$ is inner, i.e. $f(x, y) = \lambda [x, y]$ for some $\lambda \in \mathbb{C}$.

---

### 2. Swapped Prefactor Indices in the Heisenberg Product of $\mathcal{A}$ (Section 2, Theorem 13)

- **Compiled source location (`arXiv:2405.07014`)**: `main.tex`, Section 2, Theorem 13 (line 391).
- **Note**:
  Line 391 prints the multiplication rule $h_{m+1/2} h_{n+1/2} = \frac{1}{2}(n + \frac{1}{2})\delta_{n+m+1,0}\mathbf{l}$ with $n + \frac{1}{2}$ in the prefactor. With this prefactor, the commutator on $(h_{1/2}, h_{-1/2})$ ($m = 0, n = -1$) evaluates to
  $$h_{1/2} h_{-1/2} - h_{-1/2} h_{1/2} = \frac{1}{2}\left(-1 + \frac{1}{2}\right)\mathbf{l} - \frac{1}{2}\left(0 + \frac{1}{2}\right)\mathbf{l} = -\frac{1}{2}\mathbf{l} \neq \frac{1}{2}\mathbf{l} = [h_{1/2}, h_{-1/2}],$$
  violating compatibility with the Lie bracket of $\mathfrak{D}$. By contrast, Theorem 16 (lines 599 and 1000) derives the consistent formula $\rho(m, n) = \frac{1}{2}(m + \frac{1}{2})\delta_{m+n+1,0}$.
- **Lean counterexample**: `Papers.arxiv_2405_07014.swappedRho_not_isCompatibleMHVLSA` (`Papers/arxiv_2405_07014/LeftSymmetricDefs.lean`).
- **Formalized statement**: Using $\rho(m, n) = \frac{1}{2}(m + \frac{1}{2})\delta_{m+n+1,0}$ (`gradedMHVLSAData` in `Papers/arxiv_2405_07014/LeftSymmetricDefs.lean`), `isCompatibleMHVLSA_gradedMHVLSAData`, `mhv_graded_lsa_classification`, and `hasNaturalGradingMHV_classification` (`Papers/arxiv_2405_07014/LeftSymmetricClass.lean`) establish the full classification.

---

### 3. Index Misprints in the Printed Defining Equations of $(\star)$ and $(\ast)$ (Section 2.1, Lemmas 14 and 15)

- **Compiled source location (`arXiv:2405.07014`)**: `main.tex`, Section 2.1, Lemma 14 (lines 413 and 415) and Lemma 15 (line 506).
- **Note**:
  1. In Lemma 14, line 413 prints $h(m, k)a(a, m+k) - h(n, k)a(m, n+k) = 0$ (and line 484 repeats $a(a, m+k)$), where the first argument of $a$ is $n$, matching the left-symmetric identity $(h_{n+1/2}, h_{m+1/2}, d_k) = (h_{m+1/2}, h_{n+1/2}, d_k)$ at lines 479–481.
  2. In Lemma 14, line 415 prints $b(m, k)a(n, m+k) - b(m, k)a(m, n+k) = 0$ (and line 492 repeats $b(m, k)$ in the second term), where the coefficient in the second term is $b(n, k)$, matching $(h_{n+1/2}, h_{m+1/2}, h_{k+1/2}) = (h_{m+1/2}, h_{n+1/2}, h_{k+1/2})$ at lines 489–490.
  3. In Lemma 15, line 506 prints $g(m, k)\rho(n, m+k) - (n + \frac{1}{2})\rho(m+n, k) = 0$ with $m$ and $n$ swapped relative to line 560, which derives $g(n, k)\rho(m, n+k) = (m + \frac{1}{2})\rho(m+n, k)$.
- **Formalized statement**: Formalized in `SatisfiesStar` and `SatisfiesAst` (`Papers/arxiv_2405_07014/LeftSymmetricDefs.lean`) using the derived identities $h(m, k)a(n, m+k) - h(n, k)a(m, n+k) = 0$, $b(m, k)a(n, m+k) - b(n, k)a(m, n+k) = 0$, and $g(n, k)\rho(m, n+k) - (m + \frac{1}{2})\rho(m+n, k) = 0$, under which `isCompatibleCenterlessMHVLSA_iff_star` and `isCompatibleMHVLSA_iff_star_and_ast` hold unconditionally.

## Source & Attribution

- **Title**: *Maps on the mirror Heisenberg-Virasoro algebra, II*
- **Author(s)**: Xuelian Guo, Ivan Kaygorodov, Liming Tang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.07014 (`arXiv:2405.07014v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Top-level Lean module**: `Papers.arxiv_2405_07014` (`Papers/arxiv_2405_07014.lean`)

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2405.07014` (`Sections 1–2`). No `megatheorem`s or open-conjecture hypotheses are used; every prerequisite cited in the paper—including the classification of Lie biderivations on $\mathcal{W}(\frac{1}{2}, 0)$ (Tang, 2018) and the Kong–Chen–Bai classification of graded compatible left-symmetric algebra structures on the Virasoro algebra (2011)—is proved unconditionally from first principles.

## Main Results

1. **Mirror Heisenberg–Virasoro Algebra, Center, Quotient, and $\mathbb{Z}$-Grading (`Algebra.lean`, `Quotient.lean`)**:
   - Constructs the complex mirror Heisenberg–Virasoro Lie algebra $\mathfrak{D} = \mathrm{span}_{\mathbb{C}}\{d_m, h_{n+1/2}, \mathbf{c}, \mathbf{l} \mid m, n \in \mathbb{Z}\}$ (`MHV`), its centreless quotient $\widetilde{\mathfrak{D}}$ (`CenterlessMHV`), and $\mathcal{W}(\frac{1}{2}, 0)$ (`WOneHalfZero`), together with the Lie algebra isomorphism $\widetilde{\mathfrak{D}} \cong \mathcal{W}(\frac{1}{2}, 0)$ (`centerlessMHVEquivWOneHalfZero`), center identification $Z(\mathfrak{D}) = \langle \mathbf{c}, \mathbf{l} \rangle$ (`center_mhv_eq`), quotient isomorphism $\mathfrak{D}/Z(\mathfrak{D}) \cong \widetilde{\mathfrak{D}}$ (`mhvQuotientCenterEquiv`), perfectness of $\mathfrak{D}$ and $\widetilde{\mathfrak{D}}$ (`derivedSeries_mhv_eq_top`, `derivedSeries_centerlessMHV_eq_top`), and the $\mathbb{Z}$-grading $\mathfrak{D} = \bigoplus_{n \in \mathbb{Z}} \mathfrak{D}_n$ (`mhvGrading`, `lie_mem_mhvGrading`).

2. **Biderivations, Linear Commuting Maps, and Commutative Post-Lie Structures (`Biderivation.lean`, `WOneHalfZeroBiderivation.lean`, `MHVBiderivation.lean`)**:
   - Proves general structural results for Lie biderivations on perfect Lie algebras: vanishing on the center (`IsLieBiderivation.apply_center_right`, `IsLieBiderivation.apply_center_left`), injectivity and extension criterion for the quotient map $\pi : \mathrm{B}(\mathfrak{L}) \to \mathrm{B}(\mathfrak{L}/Z'(\mathfrak{L}))$ (`biderivationQuotientMap_injective`, `biderivationQuotientMap_bijective_iff`), and the biderivations induced by commuting maps and commutative post-Lie products (`IsLieCommutingMap.isLieBiderivation`, `IsCommutativePostLie.isLieBiderivation`, `IsCommutativePostLieOn.isLieBiderivation`).
   - Classifies all Lie biderivations on $\mathcal{W}(\frac{1}{2}, 0)$ and $\widetilde{\mathfrak{D}}$ as $f(x, y) = \lambda [x, y] + \Upsilon_\Omega(x, y)$ (`isLieBiderivation_wOneHalfZero_iff`, `isLieBiderivation_centerlessMHV_iff`).
   - Documents and disproves the sufficiency direction of Theorem 6 on $\mathfrak{D}$ via `upsilon_single_zero_not_isLieBiderivation`, proves the necessity decomposition (`IsLieBiderivation.mhv_eq_inner_add_upsilon`), and establishes the sharp classification showing that every Lie biderivation on $\mathfrak{D}$ is inner (`isLieBiderivation_mhv_iff`).
   - Classifies all linear commuting maps on $\mathfrak{D}$ as $\phi(x) = \lambda x + \tau(x)$ with $\tau : \mathfrak{D} \to Z(\mathfrak{D})$ (`isLieCommutingMap_mhv_iff`, Theorem 8) and proves that every commutative post-Lie algebra structure on $\mathfrak{D}$ is trivial (`isTrivialPostLie_of_isCommutativePostLie_mhv`, Theorem 10).

3. **Graded Left-Symmetric Algebra Structures and Their Biderivations (`LeftSymmetricDefs.lean`, `VirasoroLSA.lean`, `LeftSymmetricClass.lean`, `LeftSymmetric.lean`)**:
   - Characterizes compatible left-symmetric algebra structures satisfying the natural grading condition $(\diamond)$ on $\widetilde{\mathfrak{D}}$ via system $(\star)$ (`isCompatibleCenterlessMHVLSA_iff_star`, Lemma 14) and on $\mathfrak{D}$ via $(\star)$ and $(\ast)$ (`isCompatibleMHVLSA_iff_star_and_ast`, Lemma 15).
   - Proves the Kong–Chen–Bai classification of naturally graded compatible left-symmetric algebra structures on the Virasoro algebra (`virasoro_graded_lsa_classification`, Lemma 12) and determines all naturally graded compatible left-symmetric algebra structures on $\mathfrak{D}$ as the one-parameter family $\mathcal{A} = \mathcal{A}(\varepsilon)$ for $\varepsilon \in \mathbb{C} \setminus \{0\}$ with $\varepsilon^{-1} \notin \mathbb{Z}$ (`mhv_graded_lsa_classification`, `hasNaturalGradingMHV_classification`, `isCompatibleMHVLSA_gradedMHVLSAData`, Theorems 13 and 16, including Lemmas 17–18 proving $A = \varnothing$ and $B = \mathbb{Z}$).
   - Proves that every algebra biderivation of an algebra is a Lie biderivation of its sub-adjacent Lie algebra (`IsAlgBiderivation.isLieBiderivation_commBracket`, Lemma 19) and deduces that every algebra biderivation of the graded mirror Heisenberg–Virasoro left-symmetric algebra $\mathcal{A}$ is identically zero (`isAlgBiderivation_gradedMHVLSA_eq_zero`, Theorem 20).

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Introduction (lines 128–137) | Complex mirror Heisenberg–Virasoro algebra $\mathfrak{D}$ and bracket table | `Papers/arxiv_2405_07014/Algebra.lean` |
| Section 1 (Definition 1, Lemma 2, Lemma 3) | General Lie biderivations, vanishing on center, quotient map $\pi$ | `Papers/arxiv_2405_07014/Biderivation.lean` |
| Section 1.1 (Lemma 4, Lemma 5, Theorem 6) | Centreless quotient $\widetilde{\mathfrak{D}} \cong \mathcal{W}(\frac{1}{2}, 0)$ and biderivations on $\mathcal{W}(\frac{1}{2}, 0)$, $\widetilde{\mathfrak{D}}$, and $\mathfrak{D}$ | `Papers/arxiv_2405_07014/Quotient.lean`, `Papers/arxiv_2405_07014/WOneHalfZeroBiderivation.lean`, `Papers/arxiv_2405_07014/MHVBiderivation.lean` |
| Section 1.2 (Definition 7, Theorem 8, Definition 9, Theorem 10) | Linear commuting maps and commutative post-Lie algebra structures on $\mathfrak{D}$ | `Papers/arxiv_2405_07014/Biderivation.lean`, `Papers/arxiv_2405_07014/MHVBiderivation.lean` |
| Section 2 (Definition 11, Lemma 12, Theorem 13) | Compatible left-symmetric algebras, natural grading $(\diamond)$, Virasoro classification, graded mHV LSA $\mathcal{A}$ | `Papers/arxiv_2405_07014/LeftSymmetricDefs.lean`, `Papers/arxiv_2405_07014/VirasoroLSA.lean`, `Papers/arxiv_2405_07014/LeftSymmetricClass.lean` |
| Section 2.1 (Lemmas 14–15, Theorem 16, Lemmas 17–18) | Defining systems $(\star)$ and $(\ast)$ and full determination of structure functions | `Papers/arxiv_2405_07014/LeftSymmetricDefs.lean`, `Papers/arxiv_2405_07014/LeftSymmetricClass.lean` |
| Section 2.2 (Lemma 19, Theorem 20) | Sub-adjacent Lie biderivation transfer and triviality of biderivations on $\mathcal{A}$ | `Papers/arxiv_2405_07014/Biderivation.lean`, `Papers/arxiv_2405_07014/LeftSymmetric.lean` |
| Formalization Notes | Statement discrepancies, counterexamples, and amended formulations | `Papers/arxiv_2405_07014/MHVBiderivation.lean`, `Papers/arxiv_2405_07014/LeftSymmetricDefs.lean`, `## Formalization Notes` |

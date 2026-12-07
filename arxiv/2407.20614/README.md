# Formalization of *On Cover-Free Families of Finite Vector Spaces* (`arXiv:2407.20614`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Paper: Yunjing Shan and Junling Zhou, *On cover-free families of finite vector spaces* (`arXiv:2407.20614`, `main.tex`). All paper declarations live in `namespace Papers.arxiv_2407_20614`.

All main results of the paper — Theorem 1.1, Theorem 1.2(i)–(ii), Proposition 1.4, Theorem 2.2, Lemmas 1.3, 2.3–2.5, 3.1–3.12, Corollary 3.8, and Proposition 3.9 — hold without any extra hypotheses on Theorem 1.1 or Theorem 1.2 under standard Lean axioms. Three auxiliary statements and formulas in Sections 2 and 3.1 require exact mathematical repairs, each documented below together with a compiling Lean 4 counterexample on genuine finite vector spaces and a proof of the sharp amended statement. We also note a proof step on `main.tex` line 1190 that is completed unconditionally under standard Lean axioms with zero extra hypotheses.

---

### Discrepancy 1: Omitted $n = 2k - 1$ Equality Branch in Theorem 2.1

1. **Source location**: `main.tex` (`arXiv:2407.20614`), lines 228–244 (Theorem 2.1).
2. **Mathematical discrepancy & counterexample**:
   Theorem 2.1 states the upper bound $|\mathcal{H}| \le \binom{2k - 1}{k}_q$ for any intersecting family $\mathcal{H} \subseteq \left[V \atop k\right]$ when $2k - 1 \le n \le 2k$, and states that equality holds if and only if either (i) $n > 2k$ and $\mathcal{H}$ is a line-star, or (ii) $n = 2k$ and $\mathcal{H}$ is a line-star or a hyperplane co-star $\left[Y \atop k\right]$. At the lower endpoint $n = 2k - 1$, *every* two $k$-dimensional subspaces of $V$ satisfy $\dim(A \cap B) \ge 2k - (2k - 1) = 1$, so the entire Grassmannian $\mathcal{H} = \left[V \atop k\right]$ is an intersecting family of size $\binom{2k - 1}{k}_q$, yet neither branch (i) ($n > 2k$) nor branch (ii) ($n = 2k$) holds (and for $k \ge 2$, $\left[V \atop k\right]$ is not a line-star). Specifically, for $q = 2, k = 2, n = 3 = 2k - 1$ on $(\mathbb{Z}/2\mathbb{Z})^3$, $\mathcal{H} = \left[V \atop 2\right]_2$ is intersecting of size $\binom{3}{2}_2 = 7 > 3 = \binom{2}{1}_2$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2407_20614.ekr_middle_minus_one_equality_counterexample_zmod_two` in `Papers/arxiv_2407_20614/Shadows.lean`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2407_20614.card_eq_qBinom_pred_iff_of_subset_grassmannian` (`2 * k ≤ Module.finrank F V`),
   - `Papers.arxiv_2407_20614.card_eq_qBinom_iff_eq_grassmannian_of_two_mul_sub_one` (`Module.finrank F V = 2 * k - 1`), and
   - `Papers.arxiv_2407_20614.card_eq_ekr_bound_iff_of_subset_grassmannian` (unified across `2 * k - 1 ≤ Module.finrank F V`) in `Papers/arxiv_2407_20614/Main.lean` (backed by `Submodule.card_eq_qBinom_pred_iff_of_two_mul_le` and `Submodule.card_eq_qBinom_iff_of_finrank_eq_two_mul_sub_one` in `PaperLib/LinearAlgebra/FiniteDimensional/HsiehMiddle.lean`).

---

### Discrepancy 2: Omitted $k \le m$ (Inequality) and $k \ge 2$ (Equality Rigidity) in Lemma 2.7

1. **Source location**: `main.tex` (`arXiv:2407.20614`), lines 336–343 (Lemma 2.7).
2. **Mathematical discrepancy & counterexamples**:
   Lemma 2.7 considers a fiber-closed family $\mathcal{H} \subseteq \left[V \atop k, 0\right]_E$ (where $\dim E = 1$ and $E \oplus W = V$) with $|\mathcal{H}| = q^k \binom{m}{k}_q$ ($m \in \mathbb{R}$) and states:
   - *(a) Inequality $|\Delta(\mathcal{H})| \ge q^{k - 1} \binom{m}{k - 1}_q$ without $k \le m$ (or $\mathcal{H} \ne \emptyset$)*: When $k \ge 2$ and $\mathcal{H} = \emptyset$, choosing $m = k - 1 \in \mathbb{Z}^+$ satisfies $|\mathcal{H}| = 0 = q^k \binom{k - 1}{k}_q$ and vacuous fiber closure, whereas $|\Delta(\mathcal{H})| = 0 < q^{k - 1} = q^{k - 1} \binom{k - 1}{k - 1}_q$. (For $q = 2, n = 3, k = 2, m = 1$, $0 < 2$.)
   - *(b) Equality characterization ($m \in \mathbb{Z}^+$ and $\mathcal{H} = \biguplus_{B \in \left[M \atop 1\right]} \left[B \oplus E \atop 1, 0\right]_E$ for some $M \in \left[W \atop m\right]$) at $k = 1$*: When $k = 1$ and $\mathcal{H} \ne \emptyset$, $\Delta(\mathcal{H}) = \{\{\mathbf{0}\}\}$ always has cardinality $1 = q^0 \binom{m}{0}_q$ for *every* nonempty fiber-closed $\mathcal{H} \subseteq \left[V \atop 1, 0\right]_E$. Over $\mathbb{F}_2^3$ ($q = 2, n = 3, k = 1$), taking the union $\mathcal{H}$ of the disjoint line fibers over two distinct lines $B_1 \ne B_2$ in $W$ ($\dim W = 2$) gives a nonempty fiber-closed family of size $|\mathcal{H}| = 4 = 2^1 \binom{m}{1}_2$, so $\binom{m}{1}_2 = 2^m - 1 = 2$, i.e., $m = \log_2 3 \in (1, 2) \setminus \mathbb{Z}$, and $|\Delta(\mathcal{H})| = 1 = 2^0 \binom{m}{0}_2$, giving a counterexample to both $m \in \mathbb{Z}^+$ and subspace representability. (In the source proof, `main.tex` lines 376–378 invoke Theorem 2.2 at rank $k - 1 \ge 1$ and line 393 uses strict monotonicity of the $(k - 1)$-th Gaussian binomial coefficient, implicitly assuming $k \ge 2$.)
   - *Zero impact on Theorem 1.2*: Lemma 2.7 is invoked only in Subsection 3.2 (`main.tex` lines 1192–1196) where $k = t \ge 2$ and each $\Omega_t(E)$ ($E \in \mathcal{E}$) contains $M_t(F_0)$ for some $F_0 \in \mathcal{F}(E)$, giving $|\Omega_t(E)| \ge q^t \binom{2t - 1}{t}_q \ge q^t$ and hence $m_E \ge t$ automatically.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2407_20614.disjointShadow_empty_counterexample_zmod_two` (part (a), $k = 2, m = 1$) in `Papers/arxiv_2407_20614/Shadows.lean`.
   - `Papers.arxiv_2407_20614.disjointShadow_rank_one_equality_counterexample_zmod_two` (part (b), $k = 1, 1 < m < 2$) in `Papers/arxiv_2407_20614/Shadows.lean`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2407_20614.pow_mul_realQBinom_le_card_subspaceLowerShadow_of_disjoint_closed` (for all $1 \le k$ and $(k : \mathbb{R}) \le m$, plus `Papers.arxiv_2407_20614.subspaceLowerShadow_one_of_nonempty` for $k = 1$),
   - `Papers.arxiv_2407_20614.card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed` and `Papers.arxiv_2407_20614.card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_eq_disjointSubspaces` (for $2 \le k$ and $(k : \mathbb{R}) \le m$) in `Papers/arxiv_2407_20614/FiberShadow.lean`.

---

### Discrepancy 3: Missing Multiplicity-Averaging Factor in the Third-Branch Weight Formula (Subsection 3.1, Eq. (20))

1. **Source location**: `main.tex` (`arXiv:2407.20614`), Subsection 3.1, lines 668–699 (specifically line 695) and Eq. (20) on line 767.
2. **Mathematical discrepancy & counterexample**:
   In Subsection 3.1, for a pair $(F_0, T)$ with $F_0 \in \mathcal{F}_T$, $|\mathcal{F}_T| > \frac{q^{n - t} - 1}{q^t - 1}$, and $A \in \left[V \atop t\right] \setminus \{T\}$, line 695 defines
   $$\omega_{(F_0, T)}(A) = \frac{1}{q^{t(t - 1)} \binom{t + 1}{1}_q t_0} \quad \text{if } A \in \mathcal{A}(F', T) \text{ for some } F' \in \mathcal{F}_T.$$
   Because this constant depends only on whether $A \in \bigcup_{F' \in \mathcal{F}_T} \mathcal{A}(F', T)$ and is assigned to *every* $F_0 \in \mathcal{F}_T$, summing over $F_0 \in \mathcal{F}_T$ multiplies the constant by $|\mathcal{F}_T|$ rather than by the multiplicity $|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}| \le t_0$. When $|\mathcal{F}_T|$ exceeds $q^{t(t - 1)} \binom{t + 1}{1}_q t_0$, the single-$T$ fiber sum $\sum_{F_0 \in \mathcal{F}_T} \omega_{(F_0, T)}(A)$ already exceeds $1$, violating Eq. (20) ($\sum_{T \in \left[V \atop t\right]} \sum_{F_0 \in \mathcal{F}_T} \omega_{(F_0, T)}(A) \le 1$).
   Specifically, over $\mathbb{F}_2^{12}$ ($q = 2, t = 2, 2t = 4, n = 12$), decompose $V = E_0 \oplus T_0 \oplus W_0$ with $\dim E_0 = 1, \dim T_0 = 2, \dim W_0 = 9$, and set $\mathcal{F} = \{E_0 \oplus T_0 \oplus L : L \in \left[W_0 \atop 1\right]\}$. This $\mathcal{F}$ is a $4$-uniform cover-free family (pairwise intersections equal $E_0 \oplus T_0$ of dimension $3$, so two intersections cannot span a $4$-space) with $|\mathcal{F}_{T_0}| = \binom{9}{1}_2 = 511 > 341 = \frac{2^{10} - 1}{2^2 - 1}$ and $t_0 = \min\bigl\{\binom{2}{1}_2, 2^{-7}\binom{9}{1}_2\bigr\} = \binom{2}{1}_2 = 3$, giving denominator $2^{2(2-1)} \binom{3}{1}_2 t_0 = 4 \cdot 7 \cdot 3 = 84$ and column sum $\ge \frac{511}{84} > 1$ for any $A \in \bigcup_{F' \in \mathcal{F}_{T_0}} \mathcal{A}(F', T_0)$. Multiplying the third branch by the multiplicity ratio $\frac{|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}|}{|\mathcal{F}_T|}$ preserves Lemma 3.6's row sum identically while making each $(T, A)$ fiber sum equal $\frac{|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}|}{q^{t(t-1)} \binom{t+1}{1}_q t_0} \le \frac{1}{q^{t(t-1)} \binom{t+1}{1}_q}$, restoring Eq. (20) unconditionally.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2407_20614.rawCoverFreeWeight_col_gt_one_counterexample_zmod_two` in `Papers/arxiv_2407_20614/SetBridge.lean` (defined on `Papers.arxiv_2407_20614.rawCoverFreeWeight`).
4. **Sharp amended definition & theorems**:
   - `Papers.arxiv_2407_20614.coverFreeWeight`, `Papers.arxiv_2407_20614.sum_coverFreeWeight_ge`, `Papers.arxiv_2407_20614.sum_coverFreeWeight_eq_iff`, `Papers.arxiv_2407_20614.sum_coverFreeWeight_col_le_one`, and `Papers.arxiv_2407_20614.card_mul_qBinom_le_of_even_isSubspaceCoverFree` in `Papers/arxiv_2407_20614/UpperBound.lean`.

---

### Proof-Step Note (Completed Unconditionally under Standard Lean Axioms)

- **Location**: `main.tex` (`arXiv:2407.20614`), lines 1189–1190 (proof of $\Delta(\Omega_t(E)) \cap \Delta(\Omega_t(E')) = \emptyset$ for distinct $E \ne E'$ in $\mathcal{E}$, $t \ge 2$).
- **Observation**: Given $P \in \Delta(\Omega_t(E)) \cap \Delta(\Omega_t(E'))$ ($\dim P = t - 1 \ge 1$), `main.tex` concludes from $P \oplus E \in \Gamma$ and $P \oplus E' \in \Gamma$ that $E$ and $E'$ yield *two distinct* elements of $\Gamma(P)$, contradicting $|\Gamma(P)| \le 1$. When $\dim P = t - 1 \ge 1$, two distinct lines $E \ne E'$ disjoint from $P$ can span the *same* $t$-subspace $T := P \oplus E = P \oplus E'$.
- **Completion under standard Lean axioms (`Papers.arxiv_2407_20614.disjoint_subspaceLowerShadow_omegaByLine` in `Papers/arxiv_2407_20614/Equality.lean`)**: When $P \oplus E = P \oplus E' =: T$ ($\dim T = t \ge 2$, $T \le F_0 \in \mathcal{F}(E)$, $T \le F' \in \mathcal{F}(E')$), choosing a complement $R_0$ of $E \oplus E'$ inside $T$ ($\dim R_0 = t - 2$) and setting $Q := E \oplus R_0 \in \left[T \atop t - 1\right]$ gives $E \le Q$ and $E' \cap Q = \{\mathbf{0}\}$. Extending $Q$ by a line $L \le F'$ disjoint from $T$ yields $K' = Q \oplus L \in M_t(F') \subseteq \Omega$, so $Q \in \Delta(\Omega)$ and $|\Gamma(Q)| \le 1$; yet inside $F_0$, every $t$-subspace $K \in \left[F_0 \atop t\right]$ containing $Q$ contains $E$ and thus belongs to $N_t(F_0) \subseteq \Gamma$, giving $|\Gamma(Q)| \ge \binom{t + 1}{1}_q \ge q + 1 > 1$, a contradiction.

## Source & Attribution

- **Title**: *On cover-free families of finite vector spaces*
- **Author(s)**: Yunjing Shan, Junling Zhou
- **Copyright**: Copyright © 2024 Yunjing Shan, Junling Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20614 (`arXiv:2407.20614v1`); DOI: https://doi.org/10.1016/j.jcta.2025.106131; Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Yunjing Shan and Junling Zhou, *On cover-free families of finite vector spaces* (`arXiv:2407.20614`, `main.tex`).

Every definition, lemma, proposition, corollary, remark, and theorem of the paper is formalized over arbitrary finite division rings `[DivisionRing F] [Finite F]` and finite-dimensional left `F`-vector spaces `[AddCommGroup V] [Module F V] [FiniteDimensional F V]` (strictly generalizing finite fields $\mathbb{F}_q$ via Wedderburn / noncommutative Grassmannian infrastructure, with zero extra hypotheses on Theorems 1.1 and 1.2 and zero custom or `megatheorem` axioms). All paper-specific declarations are isolated in `namespace Papers.arxiv_2407_20614`.

## Architecture & Module Summary

### Reusable `PaperLib` Prerequisites (8 modules)

All external theorems cited by the paper — Hsieh's vector-space Erdős–Ko–Rado theorem, the Chowdhury–Patkós co-shadow and subspace Lovász theorems, and the Erdős–Frankl–Füredi uniform set cover-free theorem — are proved from first principles under standard Lean axioms in reusable `PaperLib` leaf modules:

| Module | Scope |
|:--- |:--- |
| `PaperLib/LinearAlgebra/FiniteDimensional/RealGaussianBinomial.lean` | Real-variable Gaussian $q$-binomial `Real.realQBinom q m k`, $q$-Pascal identities, strict monotonicity, and IVT surjectivity onto $[0, \infty)$ |
| `PaperLib/LinearAlgebra/FiniteDimensional/ComplementBijection.lean` | Canonical rank-complement bijections inside subspaces and ambient finite vector spaces |
| `PaperLib/LinearAlgebra/FiniteDimensional/GrassmannScheme.lean` | Projective/Grassmann incidence counts, disjoint-subspace counts, and spectral harmonic decomposition |
| `PaperLib/LinearAlgebra/FiniteDimensional/Hsieh.lean` | Hsieh's vector-space EKR theorem (`2 * k < finrank F V` upper bound & strict star rigidity, `2 * k ≤ finrank F V` upper bound) |
| `PaperLib/LinearAlgebra/FiniteDimensional/HsiehMiddle.lean` | Middle-dimension (`finrank F V = 2 * k`) star-or-hyperplane equality classification and sub-middle (`2 * k - 1`) classification |
| `PaperLib/LinearAlgebra/FiniteDimensional/ChowdhuryPatkos.lean` | Chowdhury–Patkós co-shadow bound & equality rigidity and subspace Lovász lower-shadow theorem & rigidity |
| `PaperLib/Combinatorics/SetFamily/SteinerCoverFree.lean` | Finite-set Steiner systems `Finset.IsSteinerSystemOn`, $r$-cover-free families `Finset.IsCoverFree`, and even-uniformity weight double counting |
| `PaperLib/Combinatorics/SetFamily/UniformCoverFree.lean` | Erdős–Frankl–Füredi (`1982`, Theorem 1) even & odd uniform set cover-free bounds and Steiner equality characterizations |

### Paper Modules (`Papers/arxiv_2407_20614/`, 9 leaf modules + umbrella)

All declarations in the modules below live in `namespace Papers.arxiv_2407_20614`:

| Module | Paper Sections & Items Covered |
|:--- |:--- |
| `Papers/arxiv_2407_20614/Defs.lean` | Section 1 Grassmannians, `IsSubspaceCoverFree`, `containingSubfamily`, `quotientFamily`, Lemma 1.3, Proposition 1.4, `IsQSteinerSystemOn` / `IsQSteinerSystem`, Remark 1.5, and `ZMod 2` spread/cover-free witnesses |
| `Papers/arxiv_2407_20614/Shadows.lean` | Section 2 lower/upper shadows, `projAlong`, `disjointSubspaces`, Lemmas 2.3, 2.4, 2.5, Remark 2.6, Lemma 3.1, Lemma 3.2, and Section 2 discrepancy counterexamples |
| `Papers/arxiv_2407_20614/FiberShadow.lean` | Theorem 2.2, subspace Lovász lower-shadow bridge, amended Lemma 2.7, and $(\mathbb{Z}/2\mathbb{Z})^4$ attainment witness |
| `Papers/arxiv_2407_20614/AuxSubspaces.lean` | Subsection 3.1 `auxDegreeBound` ($t_0$), `auxSubspaces` ($\mathcal{A}(F_0, T)$), Lemmas 3.3, 3.4, 3.5, and $\mathbb{F}_2$ regime witnesses |
| `Papers/arxiv_2407_20614/UpperBound.lean` | Subsection 3.1 repaired `coverFreeWeight`, Lemma 3.6, Theorem 1.2(i) inequality, Lemma 3.7(i)–(ii), and $(\mathbb{Z}/2\mathbb{Z})^3$ extremal witness |
| `Papers/arxiv_2407_20614/SetBridge.lean` | Section 1 set intersection-union equivalences, Theorem 1.1(i)–(ii), literal `rawCoverFreeWeight`, and symbolic $(\mathbb{Z}/2\mathbb{Z})^{12}$ counterexample to Eq. (20) |
| `Papers/arxiv_2407_20614/DegreeBounds.lean` | Subsection 3.2 `omegaSubspaces` ($\Omega$), `gammaSubspaces` ($\Gamma$), Lemma 3.7(i)–(iv), Corollary 3.8, Proposition 3.9, `omegaLines`/`gammaLines`/`omegaAbove`/`gammaAbove`, Lemma 3.10, and Lemma 3.11 |
| `Papers/arxiv_2407_20614/Equality.lean` | Lemma 3.2 full biconditional, Lemma 3.12, line-fiber decomposition ($\mathcal{F}(E)$, $\mathcal{E}$, $\Omega_t(E)$, $\Gamma_t(E)$), gap-free proof of $\Delta(\Omega_t(E)) \cap \Delta(\Omega_t(E')) = \emptyset$, and Theorem 1.2(i) equality characterization (`↔`) |
| `Papers/arxiv_2407_20614/Main.lean` | Section 1 set & subspace boundary remarks (`n = k`, `n = k + 1`), Grassmannian-vocabulary Theorem 2.1 (+ repaired `n = 2k - 1`), complete Theorem 1.2(i)–(ii), and intended-domain `ZMod 2` attainment & strict-inequality witnesses |
| `Papers/arxiv_2407_20614.lean` | Top-level public export umbrella |

## Source-to-Lean Correspondence

All paper declarations below are in `namespace Papers.arxiv_2407_20614`:

| Source Item (`main.tex`) | Primary Lean Declarations | File |
|:--- |:--- |:--- |
| Section 1 set boundary (`line 67`) & intersection-union (`line 120`) | `card_le_one_of_subset_powersetCard_of_card_eq`, `card_le_two_and_eq_iff_of_subset_powersetCard_of_card_eq_succ`, `subset_union_iff_subset_inter_union_inter` | `Main.lean`, `SetBridge.lean` |
| Theorem 1.1 (`lines 82–99`) | `erdos_frankl_furedi_even_real_of_forall_ne_not_subset_union`, `erdos_frankl_furedi_odd_real_of_forall_ne_not_subset_union` | `SetBridge.lean` |
| Section 1 subspace boundary (`line 120`) | `card_le_one_of_subset_grassmannian_of_finrank_eq`, `card_eq_one_iff_eq_singleton_top_of_subset_grassmannian` | `Main.lean` |
| Theorem 1.2 (`lines 133–147`, `1223–1225`) | `subspace_coverFree_even_real_image`, `subspace_coverFree_even_real`, `subspace_coverFree_odd_real`, `subspace_coverFree_main_real`, `subspace_coverFree_main` | `Main.lean` |
| Lemma 1.3 (`lines 152–179`) | `inf_sup_of_le`, `inf_sup_directSum_of_le`, `sup_inf_sup_of_disjoint`, `sup_inf_sup_directSum_of_disjoint` | `Defs.lean` |
| Proposition 1.4 (`lines 181–211`) | `isSubspaceCoverFree_image_inl_sup_map_inr_iff`, `IsQSteinerSystem.isSubspaceCoverFree`, `IsQSteinerSystem.isSubspaceCoverFree_image_inl_sup_map_inr` | `Defs.lean` |
| Remark 1.5 (`lines 213–215`) | `IsQSteinerSystemOn.isSubspaceCoverFree_image_sup`, `isQSteinerSystem_of_image_inl_sup_map_inr_eq` | `Defs.lean` |
| Theorem 2.1 (`lines 228–244`) | `card_le_ekr_bound_of_subset_grassmannian`, `card_eq_qBinom_pred_iff_of_subset_grassmannian`, `card_eq_ekr_bound_iff_of_subset_grassmannian` (counterexample: `ekr_middle_minus_one_equality_counterexample_zmod_two`) | `Main.lean`, `Shadows.lean` |
| Theorem 2.2 (`lines 250–256`) | `card_subspaceUpperShadow_le_realQBinom`, `card_subspaceUpperShadow_eq_realQBinom_iff` | `FiberShadow.lean` |
| Lemma 2.3 (`lines 261–267`), Lemma 2.4 (`lines 271–272`), Lemma 2.5 (`lines 284–323`), Remark 2.6 (`lines 326–328`) | `exists_bijective_isCompl_grassmannian`, `card_disjointSubspaces_top`, `card_disjointSubspaces`, `disjointSubspaces_eq_biUnion`, `disjointSubspaces_sup_eq`, `subspaceLowerShadow_disjointSubspaces_sup` | `Shadows.lean` |
| Lemma 2.7 (`lines 336–412`) | `pow_mul_realQBinom_le_card_subspaceLowerShadow_of_disjoint_closed`, `card_subspaceLowerShadow_eq_pow_mul_realQBinom_iff_of_disjoint_closed` (counterexamples: `disjointShadow_empty_counterexample_zmod_two`, `disjointShadow_rank_one_equality_counterexample_zmod_two`) | `FiberShadow.lean`, `Shadows.lean` |
| Lemma 3.1 (`lines 446–453`) | `card_containingSubfamily_eq_one_or_of_subset_grassmannian`, `isPrivateSubspace_or_of_sup_eq` | `Shadows.lean` |
| Lemma 3.2 (`lines 460–480`) | `pow_mul_qBinom_le_card_privateSubspaces`, `card_nonPrivateSubspaces_le`, `card_privateSubspaces_eq_iff_isIntersectingFamily_and_card_eq` | `Shadows.lean`, `Equality.lean` |
| Lemmas 3.3 (`lines 494–548`), 3.4 (`lines 554–563`), 3.5 (`lines 573–659`) | `auxDegreeBound`, `auxSubspaces`, `card_exists_auxSubspaces_le_auxDegreeBound`, `card_containingSubfamily_auxSubspaces_le_auxDegreeBound`, `sum_card_auxSubspaces_le`, `card_pairs_auxSubspaces_le`, `le_sum_card_auxSubspaces` | `AuxSubspaces.lean` |
| Lemma 3.6 (`lines 700–758`) & Theorem 1.2(i) bound (`lines 764–802`) | `coverFreeWeight`, `sum_coverFreeWeight_eq_one_of_card_eq_one`, `sum_coverFreeWeight_eq_of_one_lt_card_le`, `sum_coverFreeWeight_ge`, `sum_coverFreeWeight_eq_iff`, `sum_coverFreeWeight_col_le_one`, `card_mul_qBinom_le_of_even_isSubspaceCoverFree` (counterexample: `rawCoverFreeWeight_col_gt_one_counterexample_zmod_two`) | `UpperBound.lean`, `SetBridge.lean` |
| Lemma 3.7 (`lines 814–847`), Corollary 3.8 (`lines 853–860`), Proposition 3.9 (`lines 864–882`) | `extremal_private_and_containingSubfamily_of_card_mul_eq`, `card_omegaSubspaces_eq`, `card_gammaSubspaces_eq`, `finrank_inf_le_of_even_extremal`, `exists_isQSteinerSystemOn_of_even_extremal_two` | `UpperBound.lean`, `DegreeBounds.lean` |
| Lemma 3.10 (`lines 906–984`), Lemma 3.11 (`lines 991–1029`) | `card_gammaAbove_eq_zero_or_one_or_qBinom`, `card_containingSubfamily_mul_le_of_mem_subspaceLowerShadow`, `card_containingSubfamily_mul_eq_iff_card_gammaAbove_eq_one` | `DegreeBounds.lean` |
| Lemma 3.12 (`lines 1035–1114`) & Theorem 1.2(i) equality (`lines 1122–1220`) | `pow_mul_qBinom_le_card_subspaceLowerShadow_omega`, `exists_star_nonPrivateSubspaces_of_card_subspaceLowerShadow_omega_eq`, `disjoint_subspaceLowerShadow_omegaByLine`, `card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image` | `Equality.lean` |

## Verification

- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only (`0` `sorry`, `0` custom or `megatheorem` axioms).
- **Statement discrepancies**: Documented with compiling counterexamples in `## Formalization Notes`.

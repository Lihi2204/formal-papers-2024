# Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samin Riasat and Hessam Mahdavifar, *Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes* (`arXiv:2407.03606v3`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`update.tex`, `arXiv:2407.03606v3`) during Lean 4 formalization, together with compiling Lean counterexamples on canonical mathematical objects satisfying the paper's standing assumptions and the corresponding sharpened statements proved in the formalization.

---

### 1. Basis Dependence of the Coordinatewise Chordal Distance Formula

- **Source location**: `arXiv:2407.03606v3`, Section 2.3 (`\label{def:chordal}`, `\eqref{eq:8}`, lines 81–89).
- **Note**: For $m$-planes $U, V \in G_{m, n}(\mathbb{C})$ with chosen orthonormal bases $\{u_i\}_{1 \le i \le m}$ and $\{v_i\}_{1 \le i \le m}$, the paper defines $\theta_i := \arccos |u_i v_i^\dagger|$ and
  $$d_c(U, V) := \sqrt{\sum_{i = 1}^m \sin^2 \theta_i}.$$
  Unlike principal angles defined via singular values of $U^\dagger V$ (or the Frobenius norm $\frac{1}{\sqrt{2}} \Vert P_U - P_V \Vert_{\mathrm{F}}$ of orthogonal projectors), pairing arbitrary orthonormal bases $\{u_i\}$ and $\{v_i\}$ index-by-index depends on the choice of bases and can be strictly positive even when $U = V$.
- **Lean counterexample**: [`chordalDist_basis_dependent_counterexample`](Papers/arxiv_2407_03606/Channel.lean) constructs $U = V = \mathbb{C}^2$ (`⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))`) with orthonormal bases $u = (e_0, e_1)$ and $v = (e_1, e_0)$, showing `literalChordalFormula u v = √2 ≠ 0`, whereas the basis-independent subspace distance `subspaceDistFrob ⊤ ⊤` and `TauCeti.finiteGrassmannian.chordalDist W W` vanish identically.
- **Amended formalization**: [`Channel.lean`](Papers/arxiv_2407_03606/Channel.lean) defines `subspaceDistFrob U V` via the Frobenius norm squared $\Vert P_U - P_V \Vert_{\mathrm{F}}^2$ of orthogonal projections (`Submodule.starProjection`) and proves exact agreement `subspaceDistFrob_toEuclidean_eq : subspaceDistFrob U.toEuclidean V.toEuclidean = 2 * TauCeti.finiteGrassmannian.chordalDist U V ^ 2` on $G_{m, n}(\mathbb{C})$.

---

### 2. Erasure Count Formula in the Analog Operator Channel

- **Source location**: `arXiv:2407.03606v3`, Section 2.2 (`\label{def:channel}`, lines 51–67) and Section 2.4 (`\label{thm:1}`, lines 209–216).
- **Note**: For an input subspace $U \in \mathcal{P}(W)$ and output $V = \mathcal{H}_k(U) \oplus E$ with $E \cap U = \{0\}$, where $\mathcal{H}_k(U) \in \mathcal{P}_k(U)$ if $\dim(U) > k$ and $\mathcal{H}_k(U) = U$ otherwise, the source defines the erasure count as $\rho = \dim(V) - k$ (rather than $\dim(U) - \dim(\mathcal{H}_k(U))$). When $\dim(U) < k$ and $E = \{0\}$, one has $V = \mathcal{H}_k(U) = U$ (zero actual erasures and zero errors), yet the literal formula gives $\rho = \dim(U) - k < 0$, which makes $2(\rho + t) < d_{\min}^{(s)}(\mathcal{C})$ hold even when $V$ is equidistant from or strictly closer to a competing codeword $U' \in \mathcal{C}$.
- **Lean counterexamples**:
  - [`opChannel_literal_rho_counterexample`](Papers/arxiv_2407_03606/Channel.lean) exhibits a mixed-dimension code $\mathcal{C} = \{\mathbb{C}^2, \mathrm{span}\{e_1\}\}$ in $\mathbb{C}^2$ with $k = 1$, $U = \mathbb{C}^2$, $H = V = \mathrm{span}\{e_1\}$, and $E = \{0\}$: the literal erasure count is $\rho = \dim(V) - k = 0$ with $t = 0$ and $d_{\min}^{(s)}(\mathcal{C}) = 1$, so $2(\rho + t) = 0 < 1$, yet $d_s(\mathrm{span}\{e_1\}, V) = 0 < 1 = d_s(U, V)$, so minimum-distance decoding returns $\mathrm{span}\{e_1\} \neq U$.
  - [`opChannel_literal_rho_constDim_counterexample`](Papers/arxiv_2407_03606/Channel.lean) exhibits a constant-dimension code $\mathcal{C} = \{U_1, U_2\} \subseteq G_{3, 4}(\mathbb{C})$ with $U_1 = \mathrm{span}\{e_0, e_1, e_2\}$, $U_2 = \mathrm{span}\{e_1, e_2, e_3\}$, $k = 2$, $H = V = \mathrm{span}\{e_1, e_2\}$, and $E = \{0\}$: here $2(\rho + t) = 0 < 2 = d_{\min}^{(s)}(\mathcal{C})$, yet $d_s(U_1, V) = d_s(U_2, V) = 1$, so $U_1$ is not uniquely recovered.
- **Amended formalization**: Defining `opErasureCount U H := Module.finrank ℂ U - Module.finrank ℂ H` (which equals $\dim(U) - k$ when $\dim(U) \ge k$ and $0$ when $\dim(U) \le k$), [`mdd_recovers_of_two_mul_add_lt_subspaceMinDist`](Papers/arxiv_2407_03606/Channel.lean) proves strict recovery $d_s(U, V) < d_s(U', V)$ for all $U' \in \mathcal{C} \setminus \{U\}$ whenever $2(\rho + t) < d_{\min}^{(s)}(\mathcal{C})$.

---

### 3. Injectivity and Cardinality of CP Codes over Non-Prime Fields (`\eqref{eq:CPsize}`)

- **Source location**: `arXiv:2407.03606v3`, Section 2.5 (`\eqref{eq:CPsize}`, line 268).
- **Note**: The identity $|\mathrm{CP}| = |\mathcal{F}_p(k, q)| = |\mathcal{F}_p(k, q)'| = q^{k - \lfloor k/p \rfloor}$ requires the character-polynomial encoding map $f \mapsto (\chi(f(\alpha_1)), \dots, \chi(f(\alpha_n)))$ to be injective on $\mathcal{F}_p(k, q)$. Over prime fields ($q = p$), every nontrivial additive character $\chi : \mathbb{F}_p \to \mathbb{C}^\times$ is injective, so encoding is injective whenever $k < p$. Over non-prime extension fields $q = p^r$ ($r \ge 2$), $\ker \chi$ has cardinality $q / p > 1$, and distinct polynomials in $\mathcal{F}_p(k, q)$ can map to the same CP codeword.
- **Lean counterexamples**: [`not_injOn_cpEncode_gf4`](Papers/arxiv_2407_03606/CPCode.lean) and [`ncard_cpCodeSet_gf4_lt`](Papers/arxiv_2407_03606/CPCode.lean) take $q = 4, p = 2, n = 3, k = 3$ over $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$: the nonzero polynomial $X^3 \in \mathcal{F}_2(3, 4)$ evaluates to $1$ on all of $\mathbb{F}_4^\times$, where the trace character $\chi(x) = (-1)^{\mathrm{Tr}_{\mathbb{F}_4/\mathbb{F}_2}(x)}$ vanishes, so `cpEncode` sends $X^3$ and $0$ to the same codeword and $|\mathrm{CP}| < 4^{3 - \lfloor 3/2 \rfloor} = 16$ for every nontrivial additive character $\chi$.
- **Amended formalization**: [`injOn_cpEncode_of_card_eq_prime`](Papers/arxiv_2407_03606/CPCode.lean) and [`ncard_cpCodeSet_of_card_eq_prime`](Papers/arxiv_2407_03606/CPCode.lean) prove injectivity and $|\mathrm{CP}| = p^{k - \lfloor k/p \rfloor}$ whenever `Fintype.card F = p` (`Nat.Prime p`), `Set.range α = {x | x ≠ 0}`, `k < p`, and `χ ≠ 1`.

---

### 4. Divisibility Condition for $d_{\min}(\mathcal{C}) = d$ When $p \mid k$

- **Source location**: `arXiv:2407.03606v3`, Section 3.1.1 (`\label{thm:GRSdmin}`, lines 379 and 412).
- **Note**: The theorem states that $d_{\min}(\mathcal{C}) = d = n - k + 1$ whenever $k < p$ or $(k - 1) \mid (q - 1)$, arguing that $f(X) = X^{k - 1} - 1$ belongs to $\mathcal{F}_p(k, q)'$. By `\label{def:fpkq}`, a polynomial $g \in \mathcal{F}(k - 1, q)$ lies in $\mathcal{F}_p(k, q)'$ if and only if $g_{(j + 1) p - 1} = 0$ for all $j \ge 0$; thus $X^{k - 1} - 1 \in \mathcal{F}_p(k, q)'$ holds if and only if $p \nmid k$. When $p \mid k$ and $(k - 1) \mid (q - 1)$, $X^{k - 1} - 1 \notin \mathcal{F}_p(k, q)'$ and $d_{\min}(\mathcal{C})$ can strictly exceed $d$.
- **Lean counterexamples**: [`cpQuotGRSCode_card_four_k2_counterexample`](Papers/arxiv_2407_03606/CPCode.lean) and [`cpQuotGRSCode_gf4_k2_counterexample`](Papers/arxiv_2407_03606/CPCode.lean) take $q = 4, p = 2, n = 3, k = 2$ over $\mathbb{F}_4$: here $(k - 1) = 1 \mid 3 = (q - 1)$ and $d = n - k + 1 = 2$, yet $\mathcal{F}_2(2, 4)'$ consists solely of constant polynomials ($X \notin \mathcal{F}_2(2, 4)'$), so every nonzero codeword of $\mathcal{C}$ has weight $3$ and $d_{\min}(\mathcal{C}) = 3 > 2 = d$.
- **Amended formalization**: [`hammingMinDist_cpQuotGRSCode_of_dvd_of_not_dvd`](Papers/arxiv_2407_03606/CPCode.lean) proves $d_{\min}(\mathcal{C}) = n - k + 1$ under the hypotheses $(k - 1) \mid (q - 1)$ and $\neg (p \mid k)$ (in addition to `hammingMinDist_cpQuotGRSCode_of_lt` when $k < p$).

---

### 5. Minimum Distance and MDS Property of CP Codes for $q > p$ with $k < p$

- **Source location**: `arXiv:2407.03606v3`, Section 3.1.1 (`\label{thm:CPdmin}`, lines 476 and 489).
- **Note**: The proof asserts $d_{\min}(\mathrm{CP}) = d_{\min}(\mathcal{C})$ whenever $k < p$ or $q = p$, and the theorem concludes that $\mathrm{CP}$ is MDS when $k < p$ or $q = p$. While $k < p$ implies $\mathcal{C} = \mathrm{GRS}(\mathcal{F}(k - 1, q))$ (so $d_{\min}(\mathcal{C}) = d$), when $q = p^r$ with $r \ge 2$ and $k < p$, any nontrivial additive character $\chi : \mathbb{F}_q \to \mathbb{C}^\times$ is $q/p$-to-$1$, so distinct codewords of $\mathcal{C}$ can agree on $q/p - 1$ nonzero evaluation points after applying $\chi$, reducing $d_{\min}(\mathrm{CP})$ strictly below $d_{\min}(\mathcal{C})$.
- **Lean counterexamples**: [`cpCodeSet_card_eight_k1_counterexample`](Papers/arxiv_2407_03606/CPCode.lean) and [`cpCodeSet_gf8_k1_counterexample`](Papers/arxiv_2407_03606/CPCode.lean) take $q = 8, p = 2, n = 7, k = 1 < 2$ over $\mathbb{F}_8 = \mathrm{GaloisField}\,2\,3$: for every nontrivial additive character $\chi$, $|\{x \in \mathbb{F}_8 : \chi(x) = 1\}| = 4$ (so $3$ elements of $\mathbb{F}_8^\times$ satisfy $\chi(x) = 1$), giving $d_{\min}(\mathcal{C}) = 7$ while $d_{\min}(\mathrm{CP}) \le 4 < 7$.
- **Amended formalization**: [`hammingMinDist_cpCodeSet_of_card_eq_prime`](Papers/arxiv_2407_03606/CPCode.lean) and [`ncard_cpCodeSet_of_card_eq_prime_eq_pow_sub`](Papers/arxiv_2407_03606/CPCode.lean) prove $d_{\min}(\mathrm{CP}) = d_{\min}(\mathcal{C}) = n - k + 1$ and Singleton cardinality attainment over prime fields $q = p$.

---

### 6. Coordinate Rescaling vs GRS Column Multipliers in `CP-list-decode`

- **Source location**: `arXiv:2407.03606v3`, Section 3.2.1 (`\label{alg:cplist}`, line 769 vs line 734; see also line 308).
- **Note**: Line 734 specifies $\mathrm{GS}(y, s)$ as the Guruswami–Sudan list decoder for $\mathrm{GRS}(\mathcal{F}(k - 1, q))$ with column multipliers $v_i = \alpha_i$ (line 308), which returns polynomials $g \in \mathcal{F}(k - 1, q)$ with $d_{\mathrm{H}}(y, (\alpha_1 g(\alpha_1), \dots, \alpha_n g(\alpha_n))) \le n - \tau_s$. However, line 769 of Algorithm 2 sets $y_i \gets \alpha_i^{-1} \phi(m'_i)$ before calling $\mathrm{GS}(y, s)$. Because $f(X) = X g(X)$ satisfies $f(\alpha_i) = \alpha_i g(\alpha_i)$, dividing $\phi(m'_i) = f(\alpha_i)$ by $\alpha_i$ produces unweighted Reed–Solomon evaluations $g(\alpha_i)$ ($v_i = 1$). Passing $y_i = \alpha_i^{-1} \phi(m'_i)$ to an $\alpha$-weighted GRS decoder tests $\alpha_i \tilde{g}(\alpha_i) \approx \alpha_i^{-1} f(\alpha_i) = g(\alpha_i)$ instead of $\tilde{g}(\alpha_i) \approx g(\alpha_i)$.
- **Lean counterexample**: [`cpListDecodeLiteral_zmod5_counterexample`](Papers/arxiv_2407_03606/Decoding.lean) evaluates the literal combination `cpListDecodeLiteral` ($y_i = \alpha_i^{-1} \phi(m'_i)$ fed into $\alpha$-weighted `TauCeti.gsListDecode`) over $\mathbb{F}_5$ ($q = p = 5, n = 4, k = 2, s = 2$, $\alpha = (1, 2, 3, 4)$) on the noiseless received word $m' = \mathrm{CP}(X)$ for $f(X) = X \in \mathcal{F}_5(2, 5)$: `f ∉ cpListDecodeLiteral ... m' 2` even at zero channel errors.
- **Amended formalization**: [`Decoding.lean`](Papers/arxiv_2407_03606/Decoding.lean) defines `cpListDecode` using $y_i = \alpha_i^{-1} \phi(m'_i)$ with unweighted RS list decoding (`v = 1`) and `cpListDecodeWeighted` using unrescaled $y_i = \phi(m'_i)$ with $\alpha$-weighted GRS list decoding (`v = α`), proves they return identical outputs (`cpListDecode_eq_cpListDecodeWeighted`), and proves full decoding-ball correctness (`mem_cpListDecode_iff_cpEncode`, `mem_cpListDecode_of_hammingDist_le`).

---

### 7. Decoding Radius Formula, Non-Positivity of $t_s$, and Heuristic Bound `\eqref{eq:bound2}` (Section 4)

- **Source location**: `arXiv:2407.03606v3`, Section 4.1–4.2 (lines 911, 914, and `\eqref{eq:bound2}` on lines 962–971).
- **Discrepancies**:
  1. **Missing $s$ factor on line 911**: Line 911 writes $\lfloor \lfloor \sqrt{(k - 1) n (s + 1)} \rfloor / s \rfloor$, omitting $s$ inside the square root (compare $\lfloor \sqrt{(k - 1) n s (s + 1)} \rfloor$ on line 736 and $\lfloor \sqrt{(k - 1) n (1 + 1/s)} \rfloor$ on line 912).
  2. **Non-positivity of $t_1, t_2, \dots$ on line 914**: Line 914 states that $t_1, t_2, \dots$ is a bounded non-decreasing sequence of *positive* integers. For $k$ close to $n$, $t_s = n - 1 - \lfloor \sqrt{(k - 1) n (1 + 1/s)} \rfloor$ can be negative for small $s$ and can stabilize at $t_\infty = 0$.
  3. **Heuristic factor $q^{-1 - \lfloor k/p \rfloor}$ in `\eqref{eq:bound2}` (lines 962–971)**: To compare $\mathcal{C} = \mathrm{GRS}(\mathcal{F}_p(k, q)')$ against $\mathcal{C}' = \mathrm{GRS}(\mathcal{F}(k - 1, q))$, lines 960–971 apply a random-coding fraction $(1/q)^{1 + \lfloor k/p \rfloor}$ (the ratio $|\mathcal{F}_p(k, q)| / |\mathcal{F}(k, q)|$) and state $P_{\mathcal{C}}(w, t) \le q^{-1 - \lfloor k/p \rfloor} \overline{L}_{\mathcal{C}'}(w, t)$. Because $\mathcal{C}'$ has dimension $k$ (not $k + 1$), the actual subcode cardinality ratio is $|\mathcal{C}| / |\mathcal{C}'| = q^{-\lfloor k/p \rfloor}$ (in particular $\mathcal{C} = \mathcal{C}'$ whenever $q = p$ or $k < p$), and the deterministic inequality fails even at $t = t_\infty$.
- **Lean counterexamples**:
  - [`gsDecodingRadius_four_three_one_neg`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) proves `TauCeti.gsDecodingRadius 4 3 1 = -1` ($q = 5, n = 4, k = 3, s = 1$), [`gsDecodingRadius_two_two_one_neg`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) proves `TauCeti.gsDecodingRadius 2 2 1 = -1`, and [`gsAsymptoticRadius_two_two`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) proves `TauCeti.gsAsymptoticRadius 2 2 = 0` ($t_s \le 0$ for all $s \ge 1$).
  - [`bound2_zmod3_counterexample`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) proves over $\mathbb{F}_3$ ($q = p = 3, n = 2, k = 1, w = 1, t = 1 = t_1 = t_\infty$) that $\mathcal{C} = \mathcal{C}'$ and $P_{\mathcal{C}}(1, 1) = 1 > 1/3 = 3^{-1 - \lfloor 1/3 \rfloor} \overline{L}_{\mathcal{C}'}(1, 1)$.
  - [`bound2_gf4_counterexample`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) and [`exists_bound2_gf4_counterexample`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) prove over $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$ ($q = 4, p = 2, n = 3, k = 2, w = 2, t = 1 = t_\infty$, where $\mathcal{C} \subsetneq \mathcal{C}'$) that $P_{\mathcal{C}}(2, 1) = 1/3 > 5/24 \ge 4^{-1 - \lfloor 2/2 \rfloor} \overline{L}_{\mathcal{C}'}(2, 1)$.
- **Amended formalization**: [`ProbabilisticAnalysis.lean`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) establishes monotonicity and stabilization of `(TauCeti.gsDecodingRadius n k s).toNat` to `(TauCeti.gsAsymptoticRadius n k).toNat` (`exists_gsDecodingRadius_toNat_stabilizes`), proves the unconditional subcode inequality `\eqref{eq:bound1}` (`cpQuotGRSCode_falseDecodeProb_le_grsCode_avgNonCasualCodewords`), and derives the $n \to \infty$ exponential decay to $0$ (`tendsto_cpQuotGRSCode_avgNonCasualCodewords_zero`) directly from `\eqref{eq:bound1}` and the McEliece–Swanson / Chernoff / Jensen chain without requiring `\eqref{eq:bound2}`.

## Source & Attribution

- **Title**: *Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes*
- **Author(s)**: Samin Riasat, Hessam Mahdavifar
- **Copyright**: Copyright © 2024 Samin Riasat, Hessam Mahdavifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03606 (`arXiv:2407.03606v3`); arXiv cs.IT, eess.SP, math.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Formalized Version**: `arXiv:2407.03606v3` (`update.tex`, compiled content through `\end{document}`, excluding uncompiled `\hide{...}` blocks).
- **Axioms & Foundations**: Every declaration in `Papers.arxiv_2407_03606` and the supporting Guruswami–Sudan library module [`PaperLib/InformationTheory/Coding/GuruswamiSudan.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/GuruswamiSudan.lean) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Namespace**: All paper-specific definitions, lemmas, theorems, and local instances are scoped inside `namespace Papers.arxiv_2407_03606`.
- **Scope Notes**:
  - All formal definitions, theorems, decoding algorithms, degree/list-size bounds, and probabilistic asymptotic bounds in Sections 2–4 are formalized and proved.
  - Section 3.2.2 discusses standard asymptotic operation counts for Kötter interpolation and Gao–Shokrollahi / Roth–Ruckenstein factorization without formal theorem statements; its mathematical list-size bound $\ell \le \lfloor c / (k - 1) \rfloor$ is formalized in `card_cpListDecode_le`.
  - Section 4.2 concludes with empirical Monte Carlo simulation tables (`Table I`), and Section 5 contains narrative concluding remarks.

## Section-to-Module Mapping

| Source Section / Label (`arXiv:2407.03606v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1–2.3: Grassmann space $G_{m,n}(\mathbb{C})$, chordal & subspace distances | [`Channel.lean`](Papers/arxiv_2407_03606/Channel.lean) | `subspaceDistFrob`, `subspaceDistFrob_toEuclidean_eq`, `subspaceDistFrob_span_singleton`, `subspaceMinDist` |
| §2.2, §2.4: Analog operator channel & minimum-distance recovery | [`Channel.lean`](Papers/arxiv_2407_03606/Channel.lean) | `IsOpChannelOutput`, `opErrorCount`, `opErasureCount`, `IsMinDistDecoded`, `mdd_recovers_of_two_mul_add_lt_subspaceMinDist` |
| §2.5: Message spaces $\mathcal{F}(k, q)$, $\mathcal{F}_p(k, q)$, $\mathcal{F}_p(k, q)'$ | [`CPCode.lean`](Papers/arxiv_2407_03606/CPCode.lean) | `msgPolySubspace`, `frobeniusProjPoly`, `cpMsgPolySubspace`, `cpQuotPolySubspace`, `cpMsgEquivQuot`, `finrank_cpMsgPolySubspace`, `natCard_cpMsgPolySubspace` |
| §2.5: CP codes, cardinality, character invariance (`\label{def:cp}`, `\eqref{eq:CPsize}`) | [`CPCode.lean`](Papers/arxiv_2407_03606/CPCode.lean) | `cpEncode`, `cpCodeSet`, `cpSubspaceCode`, `isConstantDimCode_cpSubspaceCode`, `cpCodeSet_eq_of_ne_one`, `ncard_cpCodeSet_of_card_eq_prime` |
| §3.1.1: RS/GRS subcode view & minimum distance | [`CPCode.lean`](Papers/arxiv_2407_03606/CPCode.lean) | `cpQuotGRSCode`, `cpQuotGRSCode_le_grsCode`, `hammingMinDist_cpQuotGRSCode_of_lt`, `hammingMinDist_cpQuotGRSCode_of_dvd_of_not_dvd`, `hammingMinDist_cpCodeSet_of_card_eq_prime` |
| §3.1.2: Unit-circle quantization & unique CP decoder (`\eqref{eq:chi-inverse}`) | [`Decoding.lean`](Papers/arxiv_2407_03606/Decoding.lean) | `nearestRootOfUnity`, `charQuantize`, `grsUniqueDecode`, `cpUniqueDecode`, `cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt` |
| §3.2 (and cited `[Guruswami06, Theorem 4.8]`): Guruswami–Sudan GRS list decoding | [`GuruswamiSudan.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/GuruswamiSudan.lean) | `TauCeti.gsWeightBound`, `TauCeti.gsDecodingThreshold`, `TauCeti.gsDecodingRadius`, `TauCeti.gsListDecode`, `TauCeti.mem_gsListDecode_iff`, `TauCeti.card_gsListDecode_le` |
| §3.2: CP list decoding, radius & list-size bound | [`Decoding.lean`](Papers/arxiv_2407_03606/Decoding.lean) | `cpListDecode`, `cpListDecodeWeighted`, `cpListDecode_eq_cpListDecodeWeighted`, `mem_cpListDecode_iff_cpEncode`, `card_cpListDecode_le` |
| §4: Non-casual counts & average list-size bound | [`ProbabilisticAnalysis.lean`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) | `falseDecodeSet`, `falseDecodeCount`, `avgNonCasualCodewords`, `falseDecodeProb`, `falseDecodeProb_le_avgNonCasualCodewords`, `falseDecodeProb_eq_avgNonCasualCodewords_of_two_mul_lt` |
| §4.1–4.2: Stabilization of $t_s$, subcode bound, McEliece–Swanson, Chernoff, Jensen, $n \to \infty$ decay (`\eqref{eq:bound1}`, `\eqref{eq:mceliece1}`, `\eqref{eq:chernoff}`, `\eqref{eq:jensen}`) | [`ProbabilisticAnalysis.lean`](Papers/arxiv_2407_03606/ProbabilisticAnalysis.lean) | `exists_gsDecodingRadius_stabilizes`, `cpQuotGRSCode_falseDecodeProb_le_grsCode_avgNonCasualCodewords`, `avgNonCasualCodewords_le_of_le_hammingMinDist`, `avgNonCasualCodewords_le_binomLeTailProb`, `binomLeTailProb_mul_le_chernoff`, `chernoff_le_jensen`, `tendsto_cpQuotGRSCode_avgNonCasualCodewords_zero` |
| Umbrella export | [`../arxiv-2407.03606.lean`](Papers/arxiv_2407_03606/) | Re-exports `Channel`, `CPCode`, `Decoding`, and `ProbabilisticAnalysis` |

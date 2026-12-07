# Formalization of *Improved List Size for Folded Reed-Solomon Codes* (`arXiv:2410.09031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two discrepancies identified during formalization of Shashank Srivastava, *"Improved List Size for Folded Reed-Solomon Codes"* (`arXiv:2410.09031v1`), together with machine-checked counterexamples and amended statements in `Papers/arxiv_2410_09031/Errata.lean`.

### 1. Exact Affine-Subspace Dimension `k - 1` When `R n < k - 1` (Theorem 3.5)

- **Source location**: `arXiv:2410.09031v1`, Section 3, Theorem 3.5 (`prelims.tex`, lines 62–72).
- **Source claim**: For any $m$-folded Reed–Solomon code $\mathcal{C}^{\mathrm{FRS}}$ of blocklength $N = n / m$ and rate $R$, any integer $1 \le k \le m$, and any received word $g \in (\mathbb{F}_q^m)^N$, there exists an affine subspace $\mathcal{H} \subseteq \mathbb{F}_q[X]^{<Rn}$ of dimension $k - 1$ such that $\mathcal{L}\bigl(g, \frac{k}{k+1}\bigl(1 - \frac{m}{m-k+1}R\bigr)\bigr) \subseteq \mathrm{Enc}^{\mathrm{FRS}}(\mathcal{H})$ and $|\mathcal{H}| = q^{k-1}$.
- **Note**: When $R n < k - 1$ (equivalently $K < k - 1$, where $K = R n$ is the message polynomial degree bound), the ambient vector space $\mathbb{F}_q[X]^{<Rn}$ has dimension $R n < k - 1$ over $\mathbb{F}_q$. Consequently, $\mathbb{F}_q[X]^{<Rn}$ contains no affine subspace of dimension $k - 1$: every nonempty affine subspace of $\mathbb{F}_q[X]^{<Rn}$ has dimension at most $R n < k - 1$ and cardinality at most $q^{Rn}$, even though the decoding radius $\frac{k}{k+1}\bigl(1 - \frac{m}{m-k+1}R\bigr)$ can remain strictly positive in this regime (for example, it equals $\frac{9}{16} > 0$ in the counterexample below).
- **Counterexample (`Papers.arxiv_2410_09031.thm_lin_alg_rs_exact_dim_counterexample`)**: Over $\mathbb{F}_{11}$ (`ZMod 11`) with generator $\gamma = 2$, folding parameter $m = 4$, blocklength $N = 2$ ($n = 8 < 11$), message dimension $K = R n = 1$ ($R = 1/8$), and list parameter $k = 3 \in \{1, \dots, 4\}$, all standing hypotheses on $\mathcal{C}^{\mathrm{FRS}}$ hold, yet no affine subspace $\mathcal{H} \subseteq \mathbb{F}_{11}[X]^{<1}$ has direction dimension $k - 1 = 2$.
- **Formalization**: Replace "of dimension $k - 1$" by "of dimension at most $k - 1$" (and "exact dimension $k - 1$ whenever $k - 1 \le R n$"), and replace $|\mathcal{H}| = q^{k-1}$ by $|\mathcal{H}| \le q^{\min(k-1, Rn)}$. This amended statement is proved in `InformationTheory.exists_affineSubspace_frsOpenList_subset`, `InformationTheory.exists_affineSubspace_frsOpenList_subset_finrank_eq`, `InformationTheory.natCard_frsCode_list_le`, and `Papers.arxiv_2410_09031.guruswami_listDecodingBall_subset_affineSubspace`.

### 2. Ordinary-Derivative Proof of the Root-Multiplicity Claim in Positive Characteristic (Proof of Claim 5.3)

- **Source location**: `arXiv:2410.09031v1`, Section 5, proof of Claim 5.3 (`main.tex`, lines 230–234).
- **Source argument**: To show that each evaluation point $\gamma^{(i-1)m+j-1}$ ($i \in [N]$, $j \in [m - d + 1]$) is a root of the folded Wronskian determinant $D(X) = \det H(X)$ of multiplicity at least $d - r_i$, the proof differentiates $D(X)$ via ordinary formal derivatives $D^{(\ell)}(X)$ for $\ell \in \{0, 1, \dots, d - r_i - 1\}$ and deduces from $D^{(\ell)}(\gamma^{(i-1)m+j-1}) = 0$ for $0 \le \ell < d - r_i$ that $\gamma^{(i-1)m+j-1}$ is a root of $D(X)$ of multiplicity at least $d - r_i$.
- **Note**: Over a finite extension field $\mathbb{F}_q = \mathbb{F}_{p^s}$ ($s \ge 2$) of characteristic $p$ satisfying the standing parameter regime $p < d - r_i \le d \le m \le m N = n < q$, vanishing of the ordinary formal derivatives $D^{(\ell)}(\alpha) = 0$ for all $0 \le \ell < d - r_i$ does not imply that $(X - \alpha)^{d - r_i}$ divides $D(X)$, because $\ell! = 0$ in $\mathbb{F}_q$ for all $\ell \ge p$.
- **Counterexample (`Papers.arxiv_2410_09031.ordinary_derivative_multiplicity_char_two_counterexample`)**: Over $\mathbb{F}_8$ (`GaloisField 2 3`, $q = 8$) with folding parameter $m = 3$, blocklength $N = 2$ ($n = 6 < 8$), message degree bound $K = 3 \le 6$, subspace dimension $d = 3 \le m$, rank $r_i = 0$ ($d - r_i = 3$), and a primitive element $\gamma \in \mathbb{F}_8^\times$ of order $7 \ge 6$, all standing folded Reed–Solomon hypotheses hold, yet the nonzero polynomial $D(X) = (X - \gamma^0)^2 \in \mathbb{F}_8[X]$ of degree $2 \le d(K - 1)$ satisfies $D^{(\ell)}(\gamma^0) = 0$ for all $\ell < 3$ (since $D'(X) = 2(X - 1) = 0$ in characteristic $2$) while having root multiplicity $2 < 3$ at $\gamma^0 = 1$.
- **Formalization**: The statement of Claim 5.3 itself holds over all fields without restriction on the characteristic: choosing a basis of $\ker A_{i,j}$ (of dimension $\ge d - r_i$) and extending to a column-change matrix $U \in \mathrm{GL}_d(\mathbb{F}_q)$ produces $d - r_i$ columns of $W_\gamma(h U)(X)$ that vanish identically at $\alpha = \gamma^{(i-1)m+j-1}$, so $(X - \alpha)$ divides every entry of those $d - r_i$ columns and hence $(X - \alpha)^{d - r_i}$ divides $\det W_\gamma(h U)(X) = (\det U) D(X)$ (equivalently, one may use Hasse derivatives in place of ordinary derivatives). This characteristic-free proof is formalized in `InformationTheory.pow_sub_rank_dvd_foldedWronskian` and `Papers.arxiv_2410_09031.le_rootMultiplicity_foldedWronskian`.

## Source & Attribution

- **Title**: *Improved List Size for Folded Reed-Solomon Codes*
- **Author(s)**: Shashank Srivastava
- **Copyright**: Copyright © 2024 Shashank Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09031 (`arXiv:2410.09031v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2410.09031v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Formalized mathematical results**:
  1. Fractional Hamming distance, fractional agreement, open list-decoding balls $\mathcal{L}(g, \eta)$, fractional minimum distance, code rate, and $m$-folded Reed–Solomon codes $\mathcal{C}^{\mathrm{FRS}}$ over arbitrary and finite fields (`Preliminaries`).
  2. Alphabet-independent upper bounds $|\mathcal{H} \cap \mathcal{L}(g, \frac{k}{k+1}\Delta)| \le k(k+1)^{d-1}$ for any $d$-dimensional affine subspace $\mathcal{H} \subseteq \mathcal{C}$ ($d \ge 1$) of a linear code of fractional distance $\Delta$ (Theorem 2.1, Lemma 4.1, Lemma 4.3).
  3. Guruswami's linear-algebraic list-decoding affine-subspace containment theorem (Theorem 3.5, repaired to $\dim \mathcal{H} \le k - 1$ with equality $\dim \mathcal{H} = k - 1$ whenever $k - 1 \le R n$) and Corollary 4.2 giving list size at most $2$ at radius $\frac{2}{3}\bigl(1 - \frac{m}{m-1}R\bigr)$.
  4. The folded Wronskian linear-independence criterion (Lemma 5.1), the Guruswami–Kopparty subspace-design rank-deficit theorem (Theorem 5.2) $\sum_{i=1}^N (d - r_i) \le \frac{d \cdot R n}{m - d + 1}$, the root-multiplicity claim (Claim 5.3, proved across all characteristics via column operations), and the zero-rank block fraction bound $b < R$.
  5. The main inductive theorem (Theorem 5.4) establishing $|\mathcal{H} \cap \mathcal{L}(g, \frac{k}{k+1}(1 - \frac{m}{m-k+1}R))| \le (k - 1)d + 1$ for $d < k \le m$, and the main list-size theorem (Theorem 2.2, Corollary 5.5) establishing $|\mathcal{L}(g, \frac{k}{k+1}(1 - \frac{m}{m-k+1}R))| \le (k - 1)^2 + 1$ for $1 \le k \le m$.
  6. Fixed-$k$ list-decoding bounds at radius $\frac{k}{k+1}(1 - R - \varepsilon)$ (list size $\le (k - 1)^2 + 1$), capacity-achieving list-decoding bounds at radius $1 - R - \varepsilon$ (list size $< 4/\varepsilon^2 + 1$), explicit finite-field constructions over prime fields $\mathbb{F}_p$ via primitive roots, and concrete non-vacuity witnesses over $\mathbb{F}_7$ and $\mathbb{F}_{37}$.
- **Algorithmic complexity and open problems**: Every formalizable mathematical definition, lemma, proposition, theorem, and corollary in the compiled paper is proved; the informal Big-$\mathcal{O}((N m \log q)^2)$ runtime remark inside Theorem 3.5 and the open problems in Section 2.3 (Discussion) are informal remarks rather than formalizable mathematical theorems.

## Module & Source Correspondence

| Source Section / Label (`arXiv:2410.09031v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 (`prelims.tex`): Distance, agreement, rate, list ball | `Papers.arxiv_2410_09031.AffineBallIntersection` | `fractionalHammingDist`, `fractionalHammingAgr`, `listDecodingBall`, `codeFractionalDist`, `codeRate` |
| Section 3 (`prelims.tex`): Folded Reed–Solomon codes | `PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic` | `InformationTheory.frsEncode`, `InformationTheory.frsEncodeDegreeLT`, `InformationTheory.frsCode`, `InformationTheory.hammingMinDist_frsCode`, `InformationTheory.finrank_map_frsEncodeDegreeLT` |
| Section 3 (`prelims.tex`): Theorem 3.5 | `PaperLib.InformationTheory.Coding.FoldedReedSolomon.LinearAlgebraic`, `Papers.arxiv_2410_09031.FoldedRSListSize` | `InformationTheory.exists_affineSubspace_frsOpenList_subset`, `InformationTheory.exists_affineSubspace_frsCode_list_subset`, `guruswami_listDecodingBall_subset_affineSubspace` |
| Section 2 & Section 4 (`overview.tex`, `main.tex`): Theorem 2.1, Lemma 4.1, Lemma 4.3 | `Papers.arxiv_2410_09031.AffineBallIntersection` | `dimOne_affine_inter_listDecodingBall_le`, `dim_affine_inter_listDecodingBall_le`, `dim_affine_inter_listDecodingBall_le_of_finrank_le`, `linearCode_dim_affine_inter_listDecodingBall_le` |
| Section 4 (`main.tex`): Corollary 4.2 (`k = 2`, list size $\le 2$) | `Papers.arxiv_2410_09031.FoldedRSListSize` | `frsCode_listDecodingBall_two_thirds_finite_and_natCard_le`, `frsCode_listDecodingBall_two_thirds_card_le` |
| Section 5 (`main.tex`): Lemma 5.1, Theorem 5.2, Claim 5.3 | `PaperLib.InformationTheory.Coding.FoldedReedSolomon.Wronskian`, `Papers.arxiv_2410_09031.FoldedRSListSize` | `InformationTheory.foldedWronskian`, `InformationTheory.linearIndependent_iff_foldedWronskian_ne_zero`, `InformationTheory.pow_sub_rank_dvd_foldedWronskian`, `InformationTheory.sum_sub_rank_blockEvalMatrix_le_real`, `le_rootMultiplicity_foldedWronskian`, `badBlock_card_div_lt_rate` |
| Section 2 & Section 5 (`overview.tex`, `main.tex`): Theorem 5.4, Corollary 5.5, Theorem 2.2 | `Papers.arxiv_2410_09031.FoldedRSListSize` | `affine_inter_listDecodingBall_frsCode_le`, `frsCode_listDecodingBall_card_le` |
| Abstract & Section 2 (`main.tex`, `overview.tex`): Fixed-`k` and capacity bounds | `Papers.arxiv_2410_09031.FoldedRSListSize` | `frsCode_listDecodingBall_sub_eps_card_le`, `frsCode_listDecodingBall_capacity_card_lt`, `exists_explicit_frsCode_fixed_k_list_size`, `exists_explicit_frsCode_capacity_list_size` |
| Formalization notes (`prelims.tex`, `main.tex`) | `Papers.arxiv_2410_09031.Errata` | `thm_lin_alg_rs_exact_dim_counterexample`, `ordinary_derivative_multiplicity_char_two_counterexample` |

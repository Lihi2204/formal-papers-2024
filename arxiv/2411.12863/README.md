# Formalization of *On corona of König–Egerváry graphs* (`arXiv:2411.12863`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 2, Corollary 2.7, second sentence (`main.tex`, lines 566–568)**:
   The second sentence of Corollary 2.7 states *"Moreover, $H \circ X$ has a unique perfect
   matching if and only if $X$ is a König–Egerváry graph with a unique almost perfect matching"*,
   omitting the hypothesis that $H \circ X$ is König–Egerváry from the left-hand side (which is
   present in the preceding Corollary 2.6 for general family coronas and in the first sentence of
   Corollary 2.7). Without `IsKonigEgervary (H.corona X)` on the left-hand side, both parts of
   the right-hand side can fail:
   - $K_2 \circ K_2$ has a unique perfect matching, whereas $K_2$ has no almost perfect matching
     and $K_2 \circ K_2$ is not König–Egerváry.
   - Let $T$ be the 6-vertex graph consisting of two triangles joined by a bridge edge
     (`twoTriBridge`), and let $X = T \cup K_1$. Then $K_1 \circ X$ has a unique perfect
     matching and $X$ has a unique almost perfect matching, whereas $X$ is not König–Egerváry
     ($n(X) = 7$, $\alpha(X) = 3$, $\mu(X) = 3$).
   - **Lean counterexamples**: `Papers.arxiv_2411_12863.erratum_cor27_K2_K2_counterexample` and
     `Papers.arxiv_2411_12863.erratum_cor27_K1_counterexample` in
     `Papers/arxiv_2411_12863/KonigCorona.lean`.
   - **Sharp amended theorem**:
     `Papers.arxiv_2411_12863.isKonigEgervary_and_hasUniquePerfectMatching_corona_iff` in
     `Papers/arxiv_2411_12863/KonigCorona.lean` (equating `IsKonigEgervary (H.corona X) ∧
     HasUniquePerfectMatching (H.corona X)` with `IsKonigEgervary X ∧
     HasUniqueAlmostPerfectMatching X` for nonempty finite `H` and `X`).

2. **Section 2, Proof of Theorem 2.10 (`main.tex`, lines 784–786)**:
   Immediately after analyzing *Case 0* ($H[F] = K_0$), *Case 1* ($H[F] = K_1$), and *Case 2*
   ($H[F] = K_2$), the intermediate summary sentence on lines 784–786 reads *"if $G$ is a
   $1$-König-Egerváry graph, then $H[F] = K_1$ or $H[F] = K_2$, and all $X_i$ are König-Egerváry
   graphs"*, omitting *Case 0* ($H[F] = K_0$ with one $1$-König–Egerváry fiber and the rest
   König–Egerváry). The theorem statement itself (lines 607–619) and the converse/examples include
   all three cases.
   - **Lean counterexample**:
     `Papers.arxiv_2411_12863.erratum_th8_proof_case0_counterexample` in
     `Papers/arxiv_2411_12863/OneKonigCorona.lean` (for $P_3 \circ \{K_3, K_1, K_1\}$, $G$ is
     $1$-König–Egerváry while $F = \emptyset$ and $X_0 = K_3$ is not König–Egerváry).
   - **Sharp complete theorem**:
     `Papers.arxiv_2411_12863.isOneKonigEgervary_familyCorona_iff` in
     `Papers/arxiv_2411_12863/OneKonigCorona.lean` (proving the full three-case biconditional).

3. **Section 2, Proof of Corollary 2.11 (`main.tex`, lines 949–950)**:
   In the necessity direction of the proof of Corollary 2.11, lines 949–950 write *"If
   $n(H) = 1$, then either $X = K_3$ or, according to Theorem 2.10, $X$ is König-Egerváry with
   a perfect matching"*, restricting the $F = \emptyset$ alternative to $X = K_3$ whereas
   Corollary 2.11 (lines 936–937) and Theorem 2.10 allow any $1$-König–Egerváry graph $X$ without a
   perfect matching.
   - **Lean counterexample**:
     `Papers.arxiv_2411_12863.erratum_cor211_proof_counterexample` in
     `Papers/arxiv_2411_12863/OneKonigCorona.lean` (the 7-vertex $1$-König–Egerváry graph
     `fig1G1` satisfies `IsOneKonigEgervary (K_1 ∘ fig1G1)`, has no perfect matching, and is not
     isomorphic to $K_3$).
   - **Sharp complete theorem**:
     `Papers.arxiv_2411_12863.isOneKonigEgervary_corona_iff` in
     `Papers/arxiv_2411_12863/OneKonigCorona.lean` (proving the full characterization for arbitrary
     nonempty finite $X$).

4. **Section 2, Corollary 2.13 (`main.tex`, lines 968–972)**:
   Corollary 2.13 states that the clique corona $G = H \circ K_n$ is $1$-König–Egerváry if and
   only if $G \in \{K_1 \circ K_2, K_1 \circ K_3, K_1 \circ K_4, K_2 \circ K_2\}$. However,
   $K_1 \circ K_4 \cong K_5$ has $n(K_5) = 5$, $\alpha(K_5) = 1$, and $\mu(K_5) = 2$, so
   $\alpha(K_5) + \mu(K_5) = 3 = n(K_5) - 2$, meaning $K_1 \circ K_4$ is $2$-König–Egerváry rather
   than $1$-König–Egerváry (as Section 3 on lines 985–986 also notes, $K_5 = K_1 \circ K_4$ is a
   $2$-König–Egerváry graph). By Corollary 2.11, since $K_4$ has a perfect matching and is not
   König–Egerváry, only $n \in \{2, 3\}$ yield a $1$-König–Egerváry graph for $H = K_1$.
   - **Lean counterexample**: `Papers.arxiv_2411_12863.not_isOneKonigEgervary_K1_K4` (and
     `isKKonigEgervary_section3_cliques`) in `Papers/arxiv_2411_12863/OneKonigCorona.lean`.
   - **Sharp amended theorem**: `Papers.arxiv_2411_12863.isOneKonigEgervary_corona_top_iff` (for
     $n \ge 1$ and nonempty $H$, $H \circ K_n$ is $1$-König–Egerváry iff $H \cong K_1$ with
     $n \in \{2, 3\}$, or $H \cong K_2$ with $n = 2$), together with
     `isOneKonigEgervary_corona_top_zero_iff` ($H \circ K_0 \cong H$).

## Source & Attribution

- **Title**: *On corona of Konig-Egervary graphs*
- **Author(s)**: Vadim E. Levit, Eugen Mandrescu
- **Copyright**: Copyright © 2024 Vadim E. Levit, Eugen Mandrescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12863 (`arXiv:2411.12863v1`, dated 2024-11-19); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All definitions, structural theorems, characterizations, examples, and
  figures (Figures 1, 2, and 3) from Sections 1–3 of `main.tex`
  (`arXiv:2411.12863`, dated 2024-11-19). The open research problem posed at the end of Section 3
  (characterizing $k$-König–Egerváry corona graphs for $k \ge 2$) is not formalized.
- **Standing assumptions & formalization notes**: For corona theorems (`Theorem 2.1`, `Theorem 2.2`,
  `Corollaries 2.3–2.8`, `Theorem 2.10`, `Corollaries 2.11` and `2.13`), finiteness and
  nonemptiness of vertex sets are stated explicitly (`[Fintype V]`, `[Nonempty V]`,
  `[∀ v, Nonempty (W v)]`). See `## Formalization Notes` for the omitted König–Egerváry hypothesis
  on the left-hand side of Corollary 2.7 sentence 2 (`erratum_cor27_K2_K2_counterexample` and
  `erratum_cor27_K1_counterexample`, with sharp biconditional
  `isKonigEgervary_and_hasUniquePerfectMatching_corona_iff`), the Case 0 omission on lines 784–786
  of the proof of Theorem 2.10 (`erratum_th8_proof_case0_counterexample`), the `X = K_3`
  restriction on lines 949–950 of the proof of Corollary 2.11
  (`erratum_cor211_proof_counterexample`), and the `K_1 ∘ K_4` discrepancy in Corollary 2.13
  (`not_isOneKonigEgervary_K1_K4`).

## Module Map

| Source section | Lean module | Key declarations |
|---|---|---|
| Section 1 (Preliminaries, Lemma 2.9, Figure 1) | [Defs.lean](Papers/arxiv_2411_12863/Defs.lean) | `konigDeficiency`, `IsKKonigEgervary`, `IsKonigEgervary`, `IsOneKonigEgervary`, `IsPerfectMatchingSet`, `IsAlmostPerfectMatchingSet`, `HasUniqueAlmostPerfectMatching`, `lemma_two_nine`, `hasUniqueAlmostPerfectMatching_iff_exists_iso_sum_unit`, `isOneKonigEgervary_fig1G1`, `isKonigEgervary_fig1G1_del_v1`, `not_isKonigEgervary_fig1G1_del_v2`, `isOneKonigEgervary_fig1G2`, `isKonigEgervary_fig1G2_del_e2`, `not_isKonigEgervary_fig1G2_del_e1` |
| Section 2 (Corona structure, Theorem 2.1, Figure 2) | [CoronaStructure.lean](Papers/arxiv_2411_12863/CoronaStructure.lean) | `familyCorona`, `coneGraph`, `coronaPerfectSet`, `familyCoronaConstIso`, `indepNum_familyCorona`, `maxMatchingSize_familyCorona`, `familyCorona_connected_iff`, `familyCorona_isBipartite_iff`, `familyCorona_isAcyclic_iff`, `familyCorona_isTree_iff`, `fig2G`, `indepNum_fig2G`, `maxMatchingSize_fig2G` |
| Section 2 (Theorem 2.2, Corollaries 2.3–2.8, Figure 2 & 3) | [KonigCorona.lean](Papers/arxiv_2411_12863/KonigCorona.lean) | `not_isKonigEgervary_fig2G`, `isKonigEgervary_familyCorona_iff`, `isKonigEgervary_corona_iff`, `isKonigEgervary_corona_top_iff`, `isKonigEgervary_and_hasPerfectMatching_familyCorona_iff`, `isKonigEgervary_and_hasUniquePerfectMatching_familyCorona_iff`, `isKonigEgervary_and_hasPerfectMatching_corona_iff`, `isKonigEgervary_and_hasUniquePerfectMatching_corona_iff`, `twoTriBridge`, `erratum_cor27_K2_K2_counterexample`, `erratum_cor27_K1_counterexample`, `isKonigEgervary_and_hasPerfectMatching_corona_top_iff`, `not_isKonigEgervary_P2_C4`, `not_isKonigEgervary_P3_K3_K1_K1`, `isKonigEgervary_K1_qK1_pK2`, `isOneKonigEgervary_K1_pK2`, `isOneKonigEgervary_fig3G1`, `isKonigEgervary_fig3G2` |
| Section 2–3 (Theorem 2.10, Corollaries 2.11 & 2.13, Section 3) | [OneKonigCorona.lean](Papers/arxiv_2411_12863/OneKonigCorona.lean) | `isOneKonigEgervary_familyCorona_iff`, `erratum_th8_proof_case0_counterexample`, `isOneKonigEgervary_corona_iff`, `erratum_cor211_proof_counterexample`, `isOneKonigEgervary_corona_top_iff`, `not_isOneKonigEgervary_K1_K4`, `isOneKonigEgervary_corona_top_zero_iff`, `isOneKonigEgervary_pathCoronaG1` (including `H[F] ≃g K_1`), `isOneKonigEgervary_pathCoronaG2` (including `H[F] ≃g K_2`), `not_isOneKonigEgervary_pathCoronaG3` (including `H[F] ≃g 2K_1`), `not_isOneKonigEgervary_K2_K4_K2` (including `H[F] ≃g K_2`), `isOneKonigEgervary_K2_K3_K1`, `isOneKonigEgervary_P3_K3_K1_K1`, `isOneKonigEgervary_P3_K1_K3_K1`, `isTwoKonigEgervary_P4_K2`, `isTwoKonigEgervary_P4_K2_P3`, `isKKonigEgervary_section3_cliques` |
| Umbrella export | [../arxiv_2411_12863.lean](Papers/arxiv_2411_12863/) | Re-exports `Defs`, `CoronaStructure`, `KonigCorona`, `OneKonigCorona` |

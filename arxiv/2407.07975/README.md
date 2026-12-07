# Formalization of `arXiv:2407.07975v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Nicolaides and Peter Rowley, *The Bruhat Order of a Finite Coxeter
Group and Elnitsky Tilings* (`arXiv:2407.07975v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Robert Nicolaides and Peter Rowley, *The Bruhat Order of a Finite Coxeter Group and
Elnitsky Tilings*, `arXiv:2407.07975v2` (`main.tex`).

Below we record three statement discrepancies in `arXiv:2407.07975v2` concerning coset and action
conventions and an omitted core-freeness hypothesis, together with machine-checked counterexamples
on finite Coxeter groups and the corresponding amended formulations in
`Papers/arxiv_2407_07975/ParabolicEmbedding.lean`.

---

### 1. Left vs. Right Minimal Coset Representatives in $\varphi_\ll^J$

- **Compiled source location (`arXiv:2407.07975v2`)**: Section 2, lines 224–235 (Lemma 2.4) and line 246; cf. Section 4.1 Figure 4
  (lines 508–520) and Section 4.2 Figure 5 (lines 603–621).
- **Note**: Line 224 and Lemma 2.4 define $W^J$ as the set of minimal *left* coset
  representatives ($w = w^J w_J$ with $w^J \in W^J$, $w_J \in W_J$), and line 246 defines
  $\varphi_\ll^J$ on $W^J$ via right multiplication $(L_\ll^J(u^J))\varphi_\ll^J(w) =
  L_\ll^J((u^J w^{-1})^J)$. Right multiplication does not descend to left cosets $W / W_J$: for
  $W = \mathrm{Sym}(3)$ (`A_2`) with $J = \{s_1\}$ (where $W_J$ is core-free and $W^J = \{1, s_2,
  s_1 s_2\}$), the map $u \mapsto (u s_2^{-1})^J$ sends both $s_2$ and $s_1 s_2$ to $1$, so it is
  not injective on $W^J$ and does not define a permutation in $\mathrm{Sym}(|W^J|)$. By contrast,
  Figures 4 and 5 in Section 4 explicitly enumerate minimal *right* coset representatives ${}^J W$
  ($w = w_J \cdot {}^J w$), on which right coset multiplication $W_J u \mapsto W_J u w^{-1}$ is a
  well-defined bijection.
- **Lean counterexample**: `Papers.arxiv_2407_07975.leftCoset_rightMul_not_injective_sym3` in
  `Papers/arxiv_2407_07975/ParabolicEmbedding.lean`.
- **Formalized statement**: `MinimalRightCosets` and `parabolicPermHom` formulate $\varphi_\ll^J$ on
  minimal right coset representatives ${}^J W = \{u \in W \mid \forall i \in J,\; \neg\,
  \mathrm{IsLeftDescent}\; u\; i\}$ (`CoxeterSystem.minimalRightCosetRep`), matching all explicit
  calculations and Hasse diagrams in Section 4.

---

### 2. Left-to-Right Permutation Composition vs. Inverse Multiplication in $\varphi_\ll$

- **Compiled source location (`arXiv:2407.07975v2`)**: Section 1, line 127 and line 153; Section 2,
  line 246.
- **Note**: Line 127 specifies that permutations act on the right and are multiplied from
  left to right: $(x)(\sigma \tau) = ((x)\sigma)\tau$. Under left-to-right composition, defining
  $(L_\ll(u))\varphi_\ll(w) = L_\ll(u w^{-1})$ gives
  $((L_\ll(u))\varphi_\ll(w_1))\varphi_\ll(w_2) = L_\ll(u w_1^{-1} w_2^{-1}) =
  L_\ll(u (w_2 w_1)^{-1})$, which reverses multiplication order (an anti-homomorphism) whenever
  $W$ is non-abelian. Under left-to-right composition the homomorphism is
  $(L_\ll^J(u))\varphi_\ll^J(w) = L_\ll^J({}^J(u w))$ (whose inverse is $u \mapsto {}^J(u w^{-1})$,
  matching the applications of Lemma 2.2 on lines 315, 322, and 327); equivalently, under Mathlib's
  right-to-left composition on `Equiv.Perm (Fin m)` (related to the right-action symmetric group by
  the Bruhat-preserving group isomorphism $\sigma \mapsto \sigma^{-1}$), the literal formula
  $\varphi_\ll^J(w)(L_\ll^J(u)) = L_\ll^J({}^J(u w^{-1}))$ is a group homomorphism directly.
- **Lean counterexample**: `Papers.arxiv_2407_07975.rightAction_inv_formula_not_hom_sym3` in
  `Papers/arxiv_2407_07975/ParabolicEmbedding.lean`.
- **Formalized statement**: `parabolicPermHom` and `cayleyPermHom` define the group homomorphism
  $W \to^* \mathrm{Equiv.Perm}(\mathrm{Fin}\,|{}^J W|)$ in left-action composition via
  $L_\ll^J(u) \mapsto L_\ll^J({}^J(u w^{-1}))$.

---

### 3. Omitted Core-Free Hypothesis on $W_J$ in Theorem 1.6 and Lemma 3.3

- **Compiled source location (`arXiv:2407.07975v2`)**: Section 1, Theorem 1.6
  (`\label{Theorem Bruhat Equivelence}`, lines 170–176) and Section 3, Lemma 3.3
  (`\label{Lemma Strong E-embedding Restriction}`, lines 310–316); cf. Theorem 1.1 (line 111) and
  Section 2 (line 248).
- **Note**: Definition 1.3 requires a strong E-embedding $\varphi: W \hookrightarrow
  \mathrm{Sym}(n)$ to be an injective homomorphism, and line 248 notes that $\varphi_\ll^J$ is an
  embedding provided $W_J$ is core-free in $W$. However, Theorem 1.6 and Lemma 3.3 omit the
  hypothesis that $W_J$ is core-free. Even when $I \subseteq J \subsetneq S$ and $\varphi_\ll^I$ is
  a strong E-embedding (so $W_I$ is core-free), $W_J$ need not be core-free: in the finite
  reducible Coxeter group $W = \mathrm{A}_1 \times \mathrm{A}_1$ with $I = \emptyset$ and
  $J = \{s_1\}$, $W_I = \{1\}$ is core-free and $\varphi_\ll^I$ is a strong E-embedding, whereas
  $W_J = \langle s_1 \rangle \trianglelefteq W$ has nontrivial normal core, so $\varphi_\ll^J$ has
  kernel $W_J$ and is not an embedding despite $\ll^J$ refining the Bruhat order on ${}^J W$ with
  $L_{\ll^J}(1) = 0$. (In addition, line 315 of the proof of Lemma 3.3 applies agreement of $\ll^I$
  and $\ll^J$ on ${}^J W$ to $(u w^{-1})^I$ and $(u s w^{-1})^I$, which need not lie in ${}^J W$;
  monotonicity follows instead by combining Lemma 2.3 with parabolic Bruhat monotonicity,
  Lemma 2.5.)
- **Lean counterexample**: `Papers.arxiv_2407_07975.parabolicPermHom_not_injective_A1xA1` in
  `Papers/arxiv_2407_07975/ParabolicEmbedding.lean`.
- **Formalized statement**: We prove both the unconditional homomorphism-level equivalence
  `isStrongEHom_parabolicPermHom_iff` (and `isStrongEHom_parabolicPermHom_of_subset`) for arbitrary
  $J \subseteq S$, and the embedding-level equivalence `isStrongEEmbedding_parabolicPermHom_iff`
  (and `isStrongEEmbedding_parabolicPermHom_of_subset`) under the explicit core-freeness hypothesis
  `(cs.parabolic J).normalCore = ⊥` (characterized by
  `parabolicPermHom_injective_iff_normalCore_eq_bot`).

## Source & Attribution

- **Title**: *The Bruhat Order of a Finite Coxeter Group and Elnitsky Tilings*
- **Author(s)**: Robert Nicolaides, Peter Rowley
- **Copyright**: Copyright © 2024 Robert Nicolaides, Peter Rowley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07975 (`arXiv:2407.07975v2`, submitted 2024-07-10); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_07975.lean` and `Papers/arxiv_2407_07975/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, lemma, definition, and worked Coxeter-group family from Sections 1–4 of
`arXiv:2407.07975v2` is formalized inside `namespace Papers.arxiv_2407_07975` under standard Lean
axioms, with zero custom axioms and zero external megatheorems:

1. **Strong E-embeddings and Bruhat reformulation (Sections 1–3)**:
   - Disjoint-transposition characterization of involutions in $\mathrm{Sym}(n)$, strong
     E-embeddings (`IsStrongEEmbedding`), and proof that every strong E-embedding is an
     E-embedding (`IsStrongEEmbedding.isEEmbedding`, Proposition 3.2 via Lemma 3.1).
   - Equivalence between the right-weak simple-reflection definition and the strong-Bruhat
     all-reflection condition (`isStrongEEmbedding_iff_bruhat`, Proposition 1.4), together with the
     reflection $t$-sandwich inequality (`bruhatLE_mul_reflection_mul`, Lemma 2.3).
2. **Cayley and parabolic permutation constructions & main theorem (Sections 1, 3, 4)**:
   - Parabolic permutation homomorphisms $\varphi_\ll^J : W \to \mathrm{Sym}([W : W_J])$ on minimal
     right coset representatives ${}^J W$, kernel equality $\ker(\varphi_\ll^J) =
     \mathrm{core}_W(W_J)$, and restriction compatibility across $I \subseteq J$ (Lemma 3.3).
   - Equivalence between total Bruhat refinements $\ll^J$ (with $L_{\ll^J}(1) = 0$) and strong
     E-embeddings $\varphi_\ll^J$ for core-free $W_J$ (`isStrongEEmbedding_parabolicPermHom_iff`,
     Theorem 1.6) and for the regular Cayley case $J = \emptyset$
     (`isStrongEEmbedding_cayleyPermHom_iff`, Theorem 1.5).
   - Constructive proof of Theorem 1.1 (`exists_elnitsky_tiling_of_core_free` and
     `exists_elnitsky_tiling_of_core_free_pi_div_four`): for any finite Coxeter group $W$ and any
     core-free standard parabolic subgroup $W_J$ of index $m = [W : W_J]$, there is an E-embedding
     into $\mathrm{Sym}(m)$ producing a geometric Elnitsky tiling of the $2m$-polygon for every
     $w \in W$ and every reduced expression of $w$.
3. **Worked Coxeter families and polygon tilings (Sections 4.1–4.3)**:
   - **Type $\mathrm{D}_5$ (`TypeD5.lean`)**: permutation Coxeter system in $\mathrm{Sym}(10)$,
     core-free parabolic subgroup $\mathrm{D}_4$ of index $10$, classification of the two Bruhat
     refinements on ${}^J W$, identification of $\varphi_\ll^J$ with Elnitsky's $\mathrm{D}_5$
     representation, reduced words of length $20$ for $w_0$, horizontal reflection symmetry,
     octagonal megatile geometry, and $20$-gon tilings.
   - **Type $\mathrm{A}_2 \times \mathrm{A}_3$ (`TypeA2A3.lean`)**: reducible product Coxeter
     system, core-free parabolic subgroup $W_{\{s_1, s_3, s_4\}}$ of index $12$, $3 \times 4$
     Bruhat grid, explicit generator permutations in $\mathrm{Sym}(12)$, and $24$-gon tiling for
     $s_1 s_2 s_3 s_4 s_5 s_4 s_3 s_4$.
   - **Type $\mathrm{E}_8$ (`TypeE8.lean`)**: Weyl Coxeter system of $\mathrm{E}_8$, core-free
     standard parabolic subgroup $\mathrm{E}_7$ of index $240$, proof that $c^{15} = w_0$ is
     reduced of length $120$ for $c = s_1 \cdots s_8$, existence and uniqueness of the
     right-to-left lexicographically least reduced word for $w_0$, and $480$-gon tilings for both
     reduced expressions.

Reusable paper-independent geometry of Elnitsky borders, $2n$-polygons, symmetric-group Bruhat
border precedence, and E-embedding word tilings is developed in
`PaperLib/Combinatorics/CoxeterPoset/{ElnitskyPolygon,ElnitskyBruhat,ElnitskyTiling}.lean`.
Statement discrepancies noted during formalization are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2407.07975v2`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Defs. 1.2–1.3, Prop. 1.4), Sec. 2 (Lemmas 2.1–2.5), Sec. 3 (Lemma 3.1, Prop. 3.2) | `Papers/arxiv_2407_07975/StrongEmbedding.lean` | `IsStrongEHom`, `IsStrongEEmbedding`, `bruhatLE_mul_reflection_mul`, `bruhatLE_mul_prod_of_disjoint_swaps`, `IsStrongEEmbedding.isEEmbedding`, `isStrongEEmbedding_iff_bruhat` |
| Sec. 1 (Thms. 1.1, 1.5, 1.6), Sec. 2 ($\varphi_\ll^J$), Sec. 3 (Lemma 3.3), Sec. 4 (Proof of Thm. 1.1) | `Papers/arxiv_2407_07975/ParabolicEmbedding.lean` | `MinimalRightCosets`, `rankPos`, `parabolicPermHom`, `cayleyPermHom`, `parabolicPermHom_injective_iff_normalCore_eq_bot`, `isStrongEEmbedding_parabolicPermHom_iff`, `isStrongEEmbedding_cayleyPermHom_iff`, `exists_elnitsky_tiling_of_core_free` |
| Sec. 4.1 (Tilings for $\mathrm{D}_5$, Figs. 1–4) | `Papers/arxiv_2407_07975/TypeD5.lean` | `d5CoxeterSystem`, `d4_parabolic_normalCore_eq_bot`, `isBruhatRefinement_d4Idx_iff`, `d5Embed_simple`, `d5_tilings_of_w0`, `d5_s1_megatile_geometry` |
| Sec. 4.2 (Tilings for $\mathrm{A}_2 \times \mathrm{A}_3$, Figs. 5–6) | `Papers/arxiv_2407_07975/TypeA2A3.lean` | `coxeterSystemA2xA3`, `a2a3_parabolic_normalCore_eq_bot`, `a2a3CosetRep_bruhatLE_iff`, `a2a3Embed_simple`, `a2a3ExampleWord_tiling_pi_div_four` |
| Sec. 4.3 (New tilings for $\mathrm{E}_8$, Figs. 7–8) | `Papers/arxiv_2407_07975/TypeE8.lean` | `e8CoxeterSystem`, `index_e7Parabolic_eq`, `normalCore_e7Parabolic_eq_bot`, `e8CoxeterElement_pow_fifteen_eq_longest`, `e8CoxeterPow15Word_isReduced`, `e8LexLeastLongestWord`, `exists_elnitsky_tiling_e8` |
| Umbrella export | `Papers/arxiv_2407_07975.lean` | Re-exports all five paper modules |

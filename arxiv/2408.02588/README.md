# The Codegree Turán Density of 3-Uniform Tight Cycles (`arXiv:2408.02588v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht**, *"The codegree Turán density of 3-uniform tight cycles"*, `arXiv:2408.02588v1`.

## Source & Attribution

- **Title**: *The codegree Turán density of 3-uniform tight cycles*
- **Authors**: Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht
- **Copyright**: Copyright © 2024 Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2408.02588v1 (`arXiv:2408.02588v1`); published in *Journal of Combinatorial Theory, Series B* (2026), DOI: https://doi.org/10.1016/j.jctb.2025.07.007
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2408_02588.lean` and `Papers/arxiv_2408_02588/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the preprint `arXiv:2408.02588v1` by translating its mathematical definitions, constructions, claims, and theorems into machine-checked Lean 4 proofs. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, intermediate claims, and theorems of `arXiv:2408.02588v1` (`CodegC10.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional open-conjecture hypotheses:

- **Codegree Turán theory and supersaturation**: For finite $3$-uniform hypergraphs (`TauCeti.UniformHypergraph 3 V`), we formalize pair neighborhoods $N_H(S)$, minimum pair codegree $\delta_2(H)$, the codegree Turán number $\mathrm{ex}_2(n, F)$, and the codegree Turán density $\gamma(F) = \lim_{n \to \infty} \mathrm{ex}_2(n, F) / n$. We prove under standard Lean axioms that the limit $\gamma(F)$ exists for every $F$ (Mubayi–Zhao, Proposition 1.2, via sixth-moment tuple sampling), that $\gamma(F) \le \pi(F)$, and that hypergraph homomorphisms $F \to G$ imply $\pi(F) \le \pi(G)$ and $\gamma(F) \le \gamma(G)$ (Mubayi–Zhao, Proposition 1.4, via multipartite blow-up supersaturation).
- **Lower-bound construction and cycle reductions**: For tight cycles $C_\ell$ (`tightCycle 3 ℓ hℓ`), we prove $\gamma(C_\ell) = \pi(C_\ell) = 0$ whenever $3 \mid \ell$, formalize the modulo-$3$ residue-sum hypergraph of Example 1.1 with $\delta_2(H) \ge n / 3 - 1$ whose homomorphic and embedded tight cycles all satisfy $3 \mid \ell$ (yielding $\gamma(C_\ell) \ge 1 / 3$ whenever $3 \nmid \ell$), and construct the wrap-around homomorphism $C_{\ell + 3} \to C_\ell$ and multi-traversal homomorphism $C_{t \ell} \to C_\ell$.
- **Homomorphic $C_{10}$ existence and main theorem**: Using $K_4^-$ containment of every edge (Claim 1), exclusive apex/base pair coloring (Claim 2), acyclicity of $2$-cycles in the auxiliary apex digraph $D$ (Claim 3), and the degree jump inequalities between $B$ and $D$ (Claim 4), we prove that every $n$-vertex $3$-uniform hypergraph ($n \ge 9$) with $\delta_2(H) \ge (1 / 3 + \varepsilon) n$ admits a homomorphism from $C_{10}$, establishing $\gamma(C_{10}) = 1 / 3$ and Theorem 1.2:
  $$\gamma(C_\ell) = \frac{1}{3} \quad \text{for } \ell \in \{10, 13, 16\} \text{ and every } \ell \ge 19 \text{ with } 3 \nmid \ell.$$
  We also formalize the abstract's asymptotic copy-containment statement for $\ell \in \{10, 13, 16\}$ and all $\ell \ge 19$, as well as the Section 3 reduction of all remaining $\ell \ge 5$ ($3 \nmid \ell$) to the two cases $\gamma(C_5) \le 1 / 3$ and $\gamma(C_7) \le 1 / 3$.

## Module Structure

| Source Section (`CodegC10.tex`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 1 (pp. 1–2, lines 450–488) & Section 2 (lines 550–552) | `Papers/arxiv_2408_02588/CodegreeTuran.lean` | `pairNeighbors`, `minCodegree`, `codegTuranNumber`, `codegTuranDensity`, Mubayi–Zhao limit existence (`tendsto_codegTuranNumber_div`), $\gamma(F) \le \pi(F)$ (`codegTuranDensity_le_singleTuranDensity`), homomorphic supersaturation (`codegTuranDensity_le_of_eventually_isHom`, `codegTuranDensity_mono_of_isHom`, `singleTuranDensity_mono_of_isHom`) |
| Section 1 (pp. 2–3, lines 489–532, Example 1.1) | `Papers/arxiv_2408_02588/CycleConstructions.lean` | Tight-cycle homomorphisms $C_{\ell + 3} \to C_\ell$ (`isHom_tightCycleWrapMap`) and $C_{t \ell} \to C_\ell$ (`isHom_tightCycleMulMap`), $3$-partite embedding & $\pi(C_\ell) = 0$ for $3 \mid \ell$, Example 1.1 (`modThreeSumOne`, `modThreeExample`, `codegree_modThreeExample_ge`, `three_dvd_of_isHom_modThreeSumOne`) |
| Section 2 (pp. 3–5, lines 539–650, Claims 1–4) | `Papers/arxiv_2408_02588/HomomorphicTenCycle.lean` | `k4Minus`, `IsK4MinusAt`, Claim 1 (`exists_k4Minus_containing_edge`), `apexDigraph` and `baseGraph`, Claim 2 (`isApexPair_xor_isBasePair`), Claim 3 (`isOriented_apexDigraph`), Claim 4 (`outDegree_ge_of_baseGraph_degree_pos`, `baseGraph_degree_ge_of_outDegree_pos`, `inDegree_ge_of_inDegree_pos`), homomorphic $C_{10}$ theorem (`exists_isHom_tightCycle_ten_of_codegree_ge`) |
| Abstract, Section 1 (Theorem 1.2), & Section 3 (line 657) | `Papers/arxiv_2408_02588/MainTheorem.lean` | $\gamma(C_\ell) = 0$ for $3 \mid \ell$, $\gamma(C_\ell) \ge 1 / 3$ for $3 \nmid \ell$, $\gamma(C_{10}) = 1 / 3$, Theorem 1.2 (`codegTuranDensity_tightCycle_eq_one_third`), asymptotic copy containment (`exists_embeds_tightCycle_ten_of_codegree_ge`, `exists_embeds_tightCycle_of_codegree_ge`), Section 3 reduction (`codegTuranDensity_tightCycle_eq_one_third_of_five_and_seven`), and $12$-vertex witnesses |
| Umbrella export | `Papers/arxiv_2408_02588.lean` | Re-exports all four modules |

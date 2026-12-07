# Hypergraphs Accumulate

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Conlon and Bjarne Schülke, *Hypergraphs Accumulate*
(`arXiv:2405.08239`, *International Mathematics Research Notices*, 2025; DOI:
`10.1093/imrn/rnae289`).

## Source & Attribution

- **Title**: *Hypergraphs Accumulate*
- **Author(s)**: David Conlon, Bjarne Schülke
- **Copyright**: Copyright © 2025 David Conlon, Bjarne Schülke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08239 (`arXiv:2405.08239v1`); DOI: https://doi.org/10.1093/imrn/rnae289; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, constructions, and theorems of
  `main.tex` (Theorems 1.1, 1.2, and 2.1, together with the
  complete proofs of Parts I, II, and III in Section 3).

## Module & Source Mapping

- `Papers/arxiv_2405_08239.lean`: Root export module for `Papers.arxiv_2405_08239`.
- `Papers/arxiv_2405_08239/Defs.lean`: Section 3 definitions and structural properties of
  $k$-uniform ladders $L^{(k)}_\ell$ (`ladder`), single-apex-extended ladders $L^{(k)}_\ell(m)$
  (`extLadder`), and $k$-uniform zycles $Z^{(k)}_\ell$ (`zycle`, `zycleFamily`), including
  $k$-partiteness of $L^{(k)}_1$ (`isPartite_ladder_one`), non-$k$-partiteness of $L^{(k)}_2$
  (`not_isPartite_ladder_two`), blow-up embedding (`ladder_embeds_uniformBlowup_complete`), and
  zycle cycling/ladder homomorphisms (`zycle_isHom_of_dvd`, `ladder_isHom_zycle`).
- `Papers/arxiv_2405_08239/PartOne.lean`: Section 3.1 (Part I) proof of strict monotonicity
  $\pi(L^{(k)}_\ell) < \pi(L^{(k)}_{\ell + 1})$ for $k \ge 3$
  (`strictMono_singleTuranDensity_ladder`) and convergence to $\alpha^{(k)} \in (0, 1)$
  (`alpha`, `tendsto_singleTuranDensity_ladder_alpha`, `singleTuranDensity_ladder_lt_alpha`,
  `alpha_pos`, `alpha_lt_one`).
- `Papers/arxiv_2405_08239/PartTwo.lean`: Section 3.2 (Part II) blow-up pigeonhole extraction of
  a zycle homomorphism $Z^{(k)}_{\binom{t}{k - 1}!} \to H$
  (`exists_zycle_isHom_of_density_gt`), upper and lower Turán density bounds for zycles
  (`singleTuranDensity_zycle_le_alpha_add`, `alpha_le_singleTuranDensity_zycle`), and the family
  Turán density $\pi(\mathcal{Z}^{(k)}) = \alpha^{(k)}$ (`turanDensity_zycleFamily_eq_alpha`).
- `Papers/arxiv_2405_08239/PartThree.lean`: Section 3.3 (Part III) minimum-degree
  link-intersection bound $\pi(L^{(k)}_\ell) \le \frac{k - 2}{k - 1}$ and
  $\alpha^{(k)} \le \frac{k - 2}{k - 1}$ (`singleTuranDensity_ladder_le_div`, `alpha_le_div`), and
  the DeBiasio–Jiang $3$-graph (`debiasioJiang`, `not_embeds_zycle_debiasioJiang`) proving
  $\pi(Z^{(3)}_\ell) \ge 1 / 2$ (`le_singleTuranDensity_zycle_three`) and $\alpha^{(3)} = 1 / 2$
  (`alpha_three_eq_half`).
- `Papers/arxiv_2405_08239/Main.lean`: Theorem 2.1 (`thm_supersaturation`), Theorem 1.2
  (`thm_main`), and Theorem 1.1 (`thm_mainshort`).

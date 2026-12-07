# Formalization of arXiv:2403.19737 — *Piercing Independent Sets in Graphs without Large Induced Matching*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two boundary positivity hypotheses needed for the literal inequalities in
*Piercing Independent Sets in Graphs without Large Induced Matching* by Jiangdong Ai, Hong Liu,
Zixiang Xu, and Qiang Zhou (`main.tex`, `arXiv:2403.19737`),
together with their finite-graph witnesses in `Papers/arxiv_2403_19737/Errata.lean` and the
corresponding amended statements.

---

### 1. Positivity of $\log \omega(G)$ ($\omega(G) \ge 2$) in Theorem `\label{theorem1}`

- **Source location**: `main.tex` (`arXiv:2403.19737`),
  Section 1, Theorem `\label{theorem1}` (lines 138–140: *"Let $G$ be a graph without induced
  matching of size $t$, then $h(G) \le 10 t^t \omega(G)^{3t-3} \log \omega(G)$."*) and Section 2,
  final display (line 155).
- **Boundary behavior at $\omega(G) = 1$**: Let $G = \bot$ be the edgeless graph on two vertices
  ($\mathrm{Fin}\, 2$) and let $t = 2$. Since $G$ has no edges, it contains no induced matching of
  size $2$, and $\omega(G) = 1$. Its unique maximum independent set is $V(G)$, so every singleton
  intersects all maximum independent sets and $h(G) = 1$. On the other hand, $\log \omega(G) =
  \log 1 = 0$, so $10 \cdot 2^2 \cdot 1^3 \cdot \log 1 = 0 < 1 = h(G)$. In the final step of
  Section 2 (line 155), the estimate $\log 11 \le 4 \log \omega(G)$ requires $\omega(G) \ge 2$.
- **Lean witness**: `Papers.arxiv_2403_19737.exists_counterexample_theorem1_cliqueNum_one`
  (`Papers/arxiv_2403_19737/Errata.lean`).
- **Amended statements**:
  - `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log` and
    `Papers.arxiv_2403_19737.maxIndepPiercingENum_le_ten_mul_pow_mul_log`
    (`Papers/arxiv_2403_19737/MainTheorems.lean`), adding the sharp hypothesis `2 ≤ G.cliqueNum`.
  - `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_two_mul_choose_mul_pow_log`
    (`Papers/arxiv_2403_19737/VCBound.lean`), recording the preceding Section 2 inequality under
    `1 ≤ t` and `1 ≤ G.cliqueNum`.
  - `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingNum_le_cliqueNum_pow`
    (`Papers/arxiv_2403_19737/MainTheorems.lean`), proving Conjecture `\label{conj:Matching}` for
    all nonempty finite graphs (including $\omega(G) = 1$, where $h(G) = 1 = 1^c$).

---

### 2. Positive VC-dimension bound ($d \ge 1$) in Theorem `\label{thm:transversal}`

- **Source location**: `main.tex` (`arXiv:2403.19737`),
  Section 2, Theorem `\label{thm:transversal}` (lines 145–147: *"Let $\mathcal{F}$ be a set system
  with VC-dimension $d$, then $\tau(\mathcal{F}) \le 2 d \tau^*(\mathcal{F})
  \log(11 \tau^*(\mathcal{F}))$."*).
- **Boundary behavior at $d = 0$**: On the two-vertex edgeless graph $G = \bot$ (`Fin 2`), the
  maximum-independent-set family $\mathcal{F} = \{\{0, 1\}\}$ (`maxIndepFinsets G`) is nonempty,
  consists of nonempty sets, and satisfies $\mathrm{VC}(\mathcal{F}) = 0$ and
  $\tau(\mathcal{F}) = \tau^*(\mathcal{F}) = 1$, whereas
  $2 \cdot 0 \cdot 1 \cdot \log(11 \cdot 1) = 0 < 1 = \tau(\mathcal{F})$. Note that in Section 2
  (line 155), Theorem `\label{thm:transversal}` is applied with the upper bound
  $d = \binom{\omega(G) + t - 1}{t - 1} \ge 1$, so the proof of Theorem `\label{theorem1}` is
  unaffected once Theorem `\label{thm:transversal}` is stated for any upper bound $d \ge 1$ with
  $\mathrm{VC}(\mathcal{F}) \le d$.
- **Lean witnesses**:
  - `Papers.arxiv_2403_19737.exists_counterexample_thm_transversal_maxIndep_bot`
    (`Papers/arxiv_2403_19737/Errata.lean`, on `maxIndepFinsets (⊥ : SimpleGraph (Fin 2))`).
  - `Finset.exists_counterexample_transversal_vcDim_zero`
    (`PaperLib/Combinatorics/SetFamily/EpsilonNet.lean`).
- **Amended statements**:
  - `Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log`
    (`PaperLib/Combinatorics/SetFamily/EpsilonNet.lean`), stated for any `1 ≤ d` with
    `ℋ.vcDim ≤ d` and `∀ F ∈ ℋ, F.Nonempty`.
  - `Finset.transversalNatNum_le_two_mul_max_vcDim_one_mul_fracTransversalNum_log`
    (`PaperLib/Combinatorics/SetFamily/EpsilonNet.lean`), replacing `d` by `max ℋ.vcDim 1`
    whenever `∀ F ∈ ℋ, F.Nonempty`.

## Source & Attribution

- **Title**: *Piercing Independent Sets in Graphs without Large Induced Matching*
- **Author(s)**: Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou
- **Copyright**: Copyright © 2025 Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19737 (`arXiv:2403.19737v1`); DOI: https://doi.org/10.37236/13469; The Electronic Journal of Combinatorics (Rank #100)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Compiled TeX source**: `main.tex` (`arXiv:2403.19737`)
- **Root umbrella**: `Papers/arxiv_2403_19737.lean` (`Papers.arxiv_2403_19737`)
- **Axioms & verification**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no additional axioms, and zero open-conjecture hypotheses.
- **`PaperLib` combinatorics prerequisites**:
  - `PaperLib.Combinatorics.HereditaryGraph.WagonMatching` — Wagon's polynomial $\chi$-boundedness theorem for graphs without an induced matching of size $t$ (`SimpleGraph.chromaticNumber_le_pow_of_not_exists_isInducedMatching_of_nonempty`)
  - `PaperLib.Combinatorics.SetFamily.{FractionalTransversal, PoissonChernoff, RationalExpBound, DoubleSamplingTail, EpsilonNet}` — transversal and fractional transversal numbers (`Finset.transversalNatNum`, `Finset.fracTransversalNum`), compactness attainment, binomial Poisson–Chernoff tails, double-sampling symmetrization, and the Haussler–Welzl $\varepsilon$-net and transversal bounds (`Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log`)
  - `PaperLib.Combinatorics.Ramsey.DiagonalBounds` (`SimpleGraph.cliqueRamsey`, `SimpleGraph.cliqueRamsey_le_choose`), `PaperLib.Combinatorics.GraphImmersion.Clique` (`SimpleGraph.card_le_indepNum_mul_toNat_chromaticNumber`), `PaperLib.Combinatorics.SetFamily.Trace` (`Finset.vcDim`, `Finset.exists_shatters_card_eq_vcDim`), `PaperLib.Combinatorics.SimpleGraph.InducedMatching` (`SimpleGraph.IsInducedMatching`), and `PaperLib.Combinatorics.ErdosHajnal.Basic` (`SimpleGraph.HasErdosHajnalProperty`, `SimpleGraph.HasErdosHajnalGraph`)

## Mathematical Overview

All paper-specific definitions and theorems are isolated in `namespace Papers.arxiv_2403_19737`:

1. **Maximum-Independent-Set Piercing Numbers & Set-System Bridge (`Defs.lean`)**:
   - Formalizes `IsMaxIndepPiercingSet`, `maxIndepPiercingENum` (`ℕ∞`), and `maxIndepPiercingNum` (`ℕ`) for $h(G)$ on Mathlib's `SimpleGraph` and `SimpleGraph.IsMaximumIndepSet`, proving isomorphism invariance, attainment on nonempty finite graphs, exact evaluations `maxIndepPiercingNum ⊥ = 1` and `maxIndepPiercingNum ⊤ = Fintype.card V`, and the set-system bridge `maxIndepFinsets G` identifying `maxIndepPiercingNum G = (maxIndepFinsets G).transversalNatNum`.
2. **Fractional Transversal Chain & Ramsey VC-Dimension Bound (`VCBound.lean`)**:
   - Proves `1 ≤ (maxIndepFinsets G).fracTransversalNum ≤ |V| / α(G) ≤ χ(G) ≤ ω(G)^(2t - 2)` via uniform vertex weighting, the chromatic–independence product inequality, and Wagon's theorem.
   - Proves that every set `S` shattered by `maxIndepFinsets G` is an independent set (`isIndepSet_of_shatters_maxIndepFinsets`) admitting an injective private-neighbor partner map `u : S → V` disjoint from `S` (`exists_private_neighbor_map_of_shatters_maxIndepFinsets`), and deduces `(maxIndepFinsets G).vcDim < cliqueRamsey (G.cliqueNum + 1) t ≤ (G.cliqueNum + t - 1).choose (t - 1)`.
   - Combines these bounds with the Haussler–Welzl transversal theorem at `d := (G.cliqueNum + t - 1).choose (t - 1)` to obtain `maxIndepPiercingNum_le_two_mul_choose_mul_pow_log`.
3. **Main Theorems, Erdős–Hajnal Corollary & $C_5$ Witness (`MainTheorems.lean`)**:
   - Proves Theorem `\label{theorem1}` (`maxIndepPiercingNum_le_ten_mul_pow_mul_log`, `maxIndepPiercingENum_le_ten_mul_pow_mul_log`, and `maxIndepPiercingNum_le_ten_mul_pow_mul_log_of_isInducedSubgraphFree`) under `2 ≤ G.cliqueNum`.
   - Proves the Hajebi–Li–Spirkl Conjecture `\label{conj:Matching}` (`exists_pow_maxIndepPiercingNum_le_cliqueNum_pow` and `exists_pow_maxIndepPiercingENum_le_cliqueNum_pow`) with explicit exponent `c = 10 * t ^ t + 3 * t` for all `t : ℕ` and all nonempty finite graphs.
   - Proves Introduction Observation (3) (`hasErdosHajnalProperty_of_maxIndepPiercingNum_le_pow`) by iteratively removing minimum piercing sets to decrease `α(G)`, yielding `hasErdosHajnalGraph_starForest_one`.
   - Verifies on `cycleGraph 5` at `t = 2` (`exists_cycleGraph_five_maxIndepPiercingNum_witness`) that all invariants are simultaneously nontrivial (`ω = 2`, `α = 2`, `2K₂`-free, `vcDim = 2`, `maxIndepPiercingNum = 3 ≤ 320 log 2`).
4. **Boundary Counterexamples (`Errata.lean` & `## Formalization Notes`)**:
   - Formalizes nonempty-graph boundary counterexamples on `⊥ : SimpleGraph (Fin 2)` for $\omega(G) = 1$ in `\label{theorem1}` (`exists_counterexample_theorem1_cliqueNum_one`) and $d = \mathrm{VC}(\mathcal{F}) = 0$ in `\label{thm:transversal}` (`exists_counterexample_thm_transversal_maxIndep_bot`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Intro: piercing number $h(G)$ (lines 118, 125, 149) | `Defs.lean` | `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet`, `Papers.arxiv_2403_19737.maxIndepPiercingENum`, `Papers.arxiv_2403_19737.maxIndepPiercingNum` |
| Intro Observation (3): polynomial $h(G)$ implies Erdős–Hajnal (lines 125–126) | `MainTheorems.lean` | `Papers.arxiv_2403_19737.hasErdosHajnalProperty_of_maxIndepPiercingNum_le_pow`, `Papers.arxiv_2403_19737.hasErdosHajnalGraph_starForest_one` |
| Conj. `\label{conj:Matching}`: $h(G) \le \omega(G)^{O_t(1)}$ (lines 130–132) | `MainTheorems.lean` | `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingNum_le_cliqueNum_pow`, `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingENum_le_cliqueNum_pow` |
| Thm. `\label{theorem1}` & Sec. 2 end: $h(G) \le 10 t^t \omega(G)^{3t-3} \log \omega(G)$ (lines 138–140, 155–156) | `MainTheorems.lean` | `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log`, `Papers.arxiv_2403_19737.maxIndepPiercingENum_le_ten_mul_pow_mul_log`, `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log_of_isInducedSubgraphFree` |
| Sec. 2: $\tau(\mathcal{F})$, $\tau^*(\mathcal{F})$, VC-dim & Thm. `\label{thm:transversal}` (lines 143–147) | `FractionalTransversal.lean`, `EpsilonNet.lean`, `Defs.lean` | `Finset.transversalNatNum`, `Finset.fracTransversalNum`, `Finset.transversalNatNum_le_two_mul_vcDim_mul_fracTransversalNum_log`, `Papers.arxiv_2403_19737.maxIndepFinsets`, `Papers.arxiv_2403_19737.transversalNatNum_maxIndepFinsets` |
| Sec. 2: $\tau^*(\mathcal{F}) \le n/\alpha(G) \le \chi(G) \le \omega(G)^{2t-2}$ (lines 150–151) | `VCBound.lean`, `WagonMatching.lean` | `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_card_div_indepNum`, `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_toNat_chromaticNumber`, `Papers.arxiv_2403_19737.fracTransversalNum_maxIndepFinsets_le_pow` |
| Sec. 2: shattered-set private neighbors, $d < R(\omega(G) + 1, t) \le \binom{\omega(G) + t - 1}{t - 1}$ & intermediate bound (lines 154–155) | `VCBound.lean` | `Papers.arxiv_2403_19737.isIndepSet_of_shatters_maxIndepFinsets`, `Papers.arxiv_2403_19737.exists_private_neighbor_map_of_shatters_maxIndepFinsets`, `Papers.arxiv_2403_19737.vcDim_maxIndepFinsets_lt_cliqueRamsey`, `Papers.arxiv_2403_19737.vcDim_maxIndepFinsets_le_choose`, `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_two_mul_choose_mul_pow_log` |
| Non-vacuity witness ($C_5$, $t = 2$) | `MainTheorems.lean` | `Papers.arxiv_2403_19737.exists_cycleGraph_five_maxIndepPiercingNum_witness` |
| Boundary counterexamples ($\omega(G) = 1$, $d = 0$) | `Errata.lean`, `## Formalization Notes` | `Papers.arxiv_2403_19737.exists_counterexample_theorem1_cliqueNum_one`, `Papers.arxiv_2403_19737.exists_counterexample_thm_transversal_maxIndep_bot` |

## Module Map

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2403_19737/Defs.lean` | Piercing predicates, `maxIndepPiercingENum`, `maxIndepPiercingNum`, and `maxIndepFinsets` hypergraph bridge |
| `Papers/arxiv_2403_19737/VCBound.lean` | Fractional transversal chain, private-neighbor Ramsey VC-dimension bound, and intermediate Haussler–Welzl piercing bound |
| `Papers/arxiv_2403_19737/MainTheorems.lean` | Amended Theorem `\label{theorem1}`, Hajebi–Li–Spirkl Conjecture `\label{conj:Matching}`, Erdős–Hajnal corollary, and $C_5$ witness |
| `Papers/arxiv_2403_19737/Errata.lean` | Compiling boundary counterexamples on `⊥ : SimpleGraph (Fin 2)` |
| `Papers/arxiv_2403_19737.lean` | Public umbrella re-exporting all modules above |

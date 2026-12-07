# The Chromatic Number of Very Dense Random Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor boundary and constant clarifications encountered while formalizing
Zhifei Yan, *"The chromatic number of very dense random graphs"*, `arXiv:2405.13914v2`
(`Zhifei_chromatic.tex`). None of the three affects the paper's main
theorems (Theorems 1.1, 1.3, 1.4, and 1.5), which hold
as stated under standard Lean axioms.

---

### 1. Distinct-Vertex Guard and Slow-Growth Scale Bound for the Regularity Event `R`

- **Source location**: `arXiv:2405.13914v2`, Section 3, Definition of `R`
  (`Zhifei_chromatic.tex:497–509`, Lemma 3.3) and Appendix A, Lemma A.1
  (`Zhifei_chromatic.tex:2221–2238`).
- **Note**:
  1. Property `(ii)` of `R` states that for all `x, y ∈ V(G)`, `|N(x) ∩ N(y)| ≤ ω₀`, without an
     explicit `x ≠ y` guard. At `x = y`, `|N(x) ∩ N(x)| = |N({x})| ≥ n q / 2` by Property `(iii)`
     (since `|{x}| = 1 ≤ 1 / q`), whereas `ω₀³ log n ≤ n q` implies `ω₀ < n q / 2` for `n ≥ 8` and
     `ω₀ ≥ 1`; thus the literal diagonal instance `x = y` makes `R` empty.
  2. Lemma A.1 quantifies over arbitrary `ω₀(n) → ∞` satisfying `q ≥ ω₀³ n⁻¹ log n`. On the
     intended-regime sequence `q(n) = n^{-4/5}` (`witnessProb`), the choice
     `ω₀(n) = (2 / 5) log n` satisfies `ω₀ → ∞` and `ω₀³ n⁻¹ log n = (8 / 125) n⁻¹ (log n)⁴ ≤ q(n)`
     eventually, yet for sets `T` of size `|T| = ⌊ω₀ / q⌋ ≈ (2 / 5) n^{4/5} log n` (which satisfy
     `1 ≤ q |T| ≤ ω₀`), every graph `G` has `|N_G(T)| ≤ n - |T|`, whereas Property `(iv)` requires
     `|N_G(T)| ≥ (1 - e^{-q|T|/2}) n = n - n^{4/5 + o(1)} > n - |T|` for large `n`.
- **Lean counterexamples**:
  - `Papers.arxiv_2405_13914.regular_literal_diag_empty_counterexample`
    (`Papers/arxiv-2405.13914/PseudorandomRegularity.lean`)
  - `Papers.arxiv_2405_13914.regular_fast_omega_empty_counterexample`
    (`Papers/arxiv-2405.13914/PseudorandomRegularity.lean`)
- **Formalized statement**: `IsRegularGraph` includes `x ≠ y` in the common-neighbor bound `(ii)`,
  and `isSuperpolyDecay_not_isRegularGraph_of_slowGrowth` adds the slow-growth condition
  `ω₀(n) ≤ (1 / 4) log (n q / log n)` (together with `n² q³ ≤ e^{-ω₀}`, satisfied by the explicit
  choice `regularScale` matching Equation `(3.2)`), yielding Lemma 3.3
  (`isSuperpolyDecay_not_isRegularGraph`, `whpBinomialRandom_isRegularGraph`) across the full range
  `n⁻¹ log n ≪ q ≪ n^{-2/3}`.

---

### 2. At-Most-`r` Edges in the Deletion-Method Event `E(r, t)` for Real `r > 0`

- **Source location**: `arXiv:2405.13914v2`, Section 3, Lemma 3.6
  (`Zhifei_chromatic.tex:612–623`) and its application in the proof of Lemma 3.8
  (`Zhifei_chromatic.tex:701`).
- **Note**: Lemma 3.6 quantifies over real `r, t > 0` and defines `E(r, t)` as
  the event that *"for every graph `F` with `r` edges, the graph `G \ F` contains at least
  `𝔼[X] + t/2` members of `S`"*, and line 701 applies Lemma 3.6 at the real parameter
  `r = 4 ω₀ |T| log n`. Whenever `r > 0` is not an integer (for example `n = 3`, `k = 3`,
  `S = {K₃}`, `q = 1 / 2`, `t = 1`, `r = 3 / 2`), no simple graph `F` satisfies `e(F) = r`, so
  the universal quantification over `e(F) = r` holds vacuously for every `G`, giving
  `ℙ(E(r, t)) = 1 > exp(-r t / (k (2 𝔼[X] + t)))`.
- **Lean counterexample**:
  - `Papers.arxiv_2405_13914.deletion_literal_exact_edge_counterexample`
    (`Papers/arxiv-2405.13914/DeletionMethod.lean`)
- **Formalized statement**: `deletionRobustEvent` replaces `e(F) = r` with the standard inequality
  `(F.edgeSet.ncard : ℝ) ≤ r`, under which both the event inclusion
  `setOf_subgraphFamilyCount_ge_subset` and the exponential upper bound
  `measureReal_deletionRobustEvent_le_exp` hold for all real `r, t > 0`.

---

### 3. Factor of `2` in the Two-Sided Freedman Inequality

- **Source location**: `arXiv:2405.13914v2`, Section 6, Lemma 6.1,
  Equation `(6.3)` (`Zhifei_chromatic.tex:1238–1251`).
- **Note**: Equation `(6.3)` states the two-sided tail inequality for
  `|X_n - X_0|` as `ℙ(|X_n - X_0| ≥ t) ≤ exp(-t² / (2σ² + r t)) + ℙ(V_n ≥ σ²)` without a
  factor of `2` before the exponential term when combining the upper and lower tails `X_n - X_0 ≥ t`
  and `X_n - X_0 ≤ -t`. For the one-step symmetric fair-coin martingale (`X_0 = 0`,
  `X_1 ∈ {-1, +1}` with probability `1 / 2` each, `n = 1`, `r = 1`, `t = 1`, `σ² = 2`), one has
  `|X_1 - X_0| = 1 ≤ r` and `V_1 = 1 < σ²` everywhere, so `ℙ(V_1 ≥ 2) = 0` and
  `ℙ(|X_1 - X_0| ≥ 1) = 1 > e^{-1/5}`.
- **Lean counterexample**:
  - `Papers.arxiv_2405_13914.freedman_unscaled_two_sided_counterexample`
    (`Papers/arxiv-2405.13914/Concentration.lean`)
- **Formalized statement**: `measureReal_abs_martingale_sub_ge_le` includes the factor of `2` on
  the exponential term (`2 * exp (-t² / (2 σ² + r t)) + ℙ(V_n ≥ σ²)`), from which Theorem 2.2
  (`exists_const_concentration_maxTriangleMatchingSize`, `concentration_maxTriangleMatchingSize`)
  and Theorem 1.1 (`exists_const_chromaticNum_concentration`, `chromaticNum_concentration`) follow
  as stated.

## Source & Attribution

- **Title**: *The chromatic number of very dense random graphs*
- **Author(s)**: Zhifei Yan
- **Copyright**: Copyright © 2024 Zhifei Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13914v2 (`arXiv:2405.13914v2`, `arXiv:2405.13914`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes Zhifei Yan's preprint *"The chromatic number of very dense random graphs"*
(`arXiv:2405.13914v2`) in Lean 4 inside `namespace Papers.arxiv_2405_13914`, stated on canonical
`SimpleGraph` and `SimpleGraph.binomialRandom` (`G(Fin n, p)`) carriers.

- **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: every
  definition, observation, claim, lemma, corollary, and theorem in Sections 1–7 and Appendix A —
  including all cited external results used in the paper (Hall's marriage theorem on
  equipartitions, Ruciński's 1988 subgraph central limit theorem in both directions, Freedman's
  martingale concentration inequality, the Janson–Rödl–Ruciński deletion method, and the
  Kim–Vu / Janson–Oleszkiewicz–Ruciński upper-tail bound for triangles in `G(n, q)`). Zero
  additional axioms or external megatheorems are assumed.
- **Open conjectures (Section 8)**: the two open conjectures posed in Section 8
  (Conjecture 8.1 for `r ≥ 4` and Conjecture 8.2) are formalized as `Prop` predicates
  (`CliqueMatchingRemainderConjecture`, `ForallCliqueMatchingRemainderConjecture`, and
  `LogRegimeChromaticFluctuationConjecture`), and the `r = 3` base case
  `cliqueMatchingRemainderConjecture_three` noted in Section 8 is proved under standard Lean
  axioms.
- **Statement clarifications**: three minor boundary/factor clarifications (with Lean
  counterexamples to the literal wordings) are documented in `## Formalization Notes`; none
  affects the statements of Theorems 1.1, 1.3, 1.4, or 1.5.

---

## Main Formalized Results

Let `G ~ G(Fin n, p n)` be the Erdős–Rényi random graph with edge probability `p(n)` and non-edge
probability `q(n) = 1 - p(n)` (`σ (p n)`), so `Gᶜ ~ G(Fin n, q n)`. Let `S(H)`
(`maxTriangleMatchingVerts H`) be the vertex set of the canonical largest triangle-matching in `H`
of size `s(H) = |S(H)| / 3` (`maxTriangleMatchingSize H`), and `H - S(H)` (`remainderGraph H`) the
induced subgraph on `V(H) \ S(H)`.

1. **Optimal Coloring Structure Theorem (Theorem 1.5, Eq. (1.1))**:
   - `whp_hasNearPerfectMatching_remainderGraph` &
     `isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph`: for `n⁻¹ log n ≪ q ≪ n^{-2/3}`,
     `remainderGraph G` has a near-perfect matching with failure probability `n^{-ω(1)}`.
   - `whp_chromaticNumber_eq_ceil_six` & `whp_chromaticNumber_eq_ceil_two`: for
     `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, with high probability
     `G.chromaticNumber = ⌈(3n - |S(Gᶜ)|) / 6⌉₊ = ⌈(n - s(Gᶜ)) / 2⌉₊`.
   - `cliqueMatchingRemainderConjecture_three`: establishes `CliqueMatchingRemainderConjecture 3`.
2. **Concentration of `χ(G(n, p))` (Theorem 1.1, Theorem 2.2)**:
   - `exists_const_chromaticNum_concentration` & `chromaticNum_concentration`: for each `ε > 0`,
     there exists `C = C(ε) > 0` such that whenever `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, eventually
     `ℙ(|χ(G(n, p)) - 𝔼[χ(G(n, p))]| ≥ C n^{3/2} (1 - p)^{3/2}) ≤ ε`.
3. **Smooth Non-Concentration of `χ(G(n, p))` (Theorem 1.3, Theorem 2.3)**:
   - `exists_abs_const_frequently_chromaticNum_not_concentrated`,
     `frequently_chromaticNum_not_concentrated`, &
     `frequently_chromaticNum_not_concentrated_of_diam_le`: there exist absolute constants
     `ε > 0` and `c > 0` such that whenever `n ↦ σ (p n)` satisfies `IsSmoothProb` and
     `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, for infinitely many `n ∈ ℕ`, every interval (or bounded set)
     `I_n` of length/diameter at most `c n^{3/2} (1 - p)^{3/2}` satisfies
     `ℙ(χ(G(n, p)) ∈ I_n) ≤ 1 - ε`.
4. **Central Limit Theorem for `χ(G(n, p))` (Theorem 1.4, Theorem 2.4)**:
   - `tendstoInDistribution_chromaticNum`, `isTheta_variance_chromaticNum`, &
     `tendstoInDistribution_chromaticNum_and_isTheta_variance`: when
     `n⁻¹ log n ≪ 1 - p ≪ n^{-7/9}`, `(χ(G(n, p)) - 𝔼[χ(G(n, p))]) / √Var(χ(G(n, p)))` converges in
     distribution to `gaussianReal 0 1`, and `Var(χ(G(n, p))) = Θ(n³ (1 - p)³)`.
5. **Joint Intended-Domain Non-Vacuity Witness**:
   - `joint_main_results_witnessDenseProb`: unconditionally instantiates smoothness, all asymptotic
     regime bounds, the remainder-matching structure theorem, the exact `whp` chromatic formula,
     concentration, anti-concentration, asymptotic normality, and `Θ(n³ (1 - p)³)` variance scaling
     simultaneously on `witnessDenseProb` (`p(n) = 1 - n^{-4/5}`).

---

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Contents |
|:--- |:--- |:--- |
| Sections 1–2 (Def. 1.2, Lemma 2.1, Eq. (1.1)) | `Defs.lean`, `Asymptotics.lean` | Equipartitions, near-perfect matchings, Hall's theorem, canonical `S_r(G)` / `S(G)`, deterministic chromatic bounds, `4`-clique moments, `IsSmoothProb`, `powerLawProb` / `witnessProb` / `witnessDenseProb`, Section 8 conjecture definitions |
| Section 3 & Appendix A (Lemmas 3.1, 3.3, 3.6, A.1, Theorem A.2) | `TriangleUpperTail.lean`, `DeletionMethod.lean`, `PseudorandomRegularity.lean`, `NeighborBounds.lean` | Triangle upper-tail inequality, deletion method, pseudorandom regularity event `R`, bounds on `Λ₁(T)`, `Λ₂(T)`, `Z(T, A)`, and superpolynomial decay of `⋃_T D(T)` |
| Section 4 (Theorem 4.1, Lemmas 4.2–4.4) | `HallEquipartition.lean` | Good graph family `G`, random equipartition via `setBernoulli`, small/medium/huge Hall subset regimes `W₁, W₂, W₃`, dual complement reduction, and deterministic remainder-matching theorem |
| Section 5 (Theorem 5.1, Cor. 5.2, Lemmas 5.3–5.4, Theorem 2.4) | `SubgraphCentralLimit.lean`, `RucinskiCLT.lean`, `RucinskiSufficiency.lean`, `InterTriangleMoments.lean`, `TriangleMatchingCLT.lean` | Both directions of Ruciński's subgraph CLT via variance lower bounds and joint cumulants, intersecting-triangle moments `𝔼[y(G)]` and `𝔼[y(G)²]`, and CLT for `s(G(n, q))` |
| Section 6 (Lemmas 6.1, 6.3, 6.5–6.8, Obs. 6.2, Theorem 2.2) | `VertexExposure.lean`, `MartingaleDifferences.lean`, `Concentration.lean` | Vertex-exposure filtration and martingale, splice representation, backwards-degree regularity, step-triangle bounds, Freedman's inequality, quadratic-variation bound, and concentration of `s(G(n, q))` |
| Section 7 (Lemmas 7.1–7.4, 7.6, Obs. 7.7, Theorem 2.3) | `HeckelCoupling.lean`, `SprinklingCoupling.lean`, `NonConcentration.lean` | Planted-triangle total-variation bound (`d_TV ≤ 𝔼[K₃]^{-1/2}`), `3`-vertex and `α(n)`-step couplings, sprinkling coupling on bounded-degree base graphs, interval-drift induction, and non-concentration of `s(G(n, q))` |
| Section 1 Main Theorems & Section 8 `r = 3` (Theorems 1.1, 1.3–1.5, Conj. 8.1) | `StructureTheorem.lean`, `CentralLimitTheorem.lean` | Structure theorem for `G - S(G)`, `CliqueMatchingRemainderConjecture 3`, exact `whp` chromatic formulas, concentration, smooth non-concentration, CLT & variance order for `χ(G(n, p))`, and `joint_main_results_witnessDenseProb` |

# Formalization of `arXiv:2405.03587v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes document mathematical statement and pseudocode discrepancies observed in the
compiled source of `arXiv:2405.03587v1` (`part_2_prng.tex`, lines
1–1190, before `\end{document}`), together with the formal counterexamples and amended statements
in `PaperLib/Combinatorics/SimplePolytope/GTheorem.lean` and `Papers/arxiv_2405_03587/`.

1. **Section 4, lines 592–596 and proof of Proposition 4.15 (lines
   630–643) — equality vs. inequality in Barnette's lower bound and division by $s - 2$**:
   - *Compiled source text*: Line 595 writes the consequence of McMullen's conditions (citing
     Brøndsted 1983, p. 132) as an equality
     $f_0(P) = (d - 1) f_{d - 1}(P) - (d + 1)(d - 2)$, and the proof of Proposition 4.15
     (lines 633–640) substitutes $d = j + 2$, $f_0(P) = t$, $f_{j + 1}(P) = s + j$ into this
     equality to obtain $(t - s) / (s - 2) = j$.
   - *Discrepancy*:
     (a) In Brøndsted (1983), p. 132 (Barnette's lower bound theorem), the relation derived from
         $f_0 = \sum_{i = 0}^d g_i(f)$ and $g_i \ge g_1 = f_{d - 1} - d$ ($1 \le i \le d - 1$) is
         the *inequality* $f_0(P) \ge (d - 1) f_{d - 1}(P) - (d + 1)(d - 2)$, not an equality.
         Equality fails for non-stacked simple polytopes in dimensions $d \ge 4$, starting with
         the 4-dimensional hypercube $I^4$, which is a simple 4-polytope satisfying all of
         McMullen's conditions with $f_0(I^4) = 16$ and $f_3(I^4) = 8$, whereas
         $(4 - 1) \cdot 8 - (4 + 1)(4 - 2) = 14 \ne 16$.
     (b) In the proof of Proposition 4.15, dividing by $s - 2$ is undefined when $s = f_0(G) = 2$
         (for instance the single-edge complete graph $K_2$, which satisfies the standing
         assumption $f_1(K_2) = 1 \ne 0$).
   - *Counterexamples*: `CombPolytope.isMcMullenFVector_cubeCombPolytope_four` and
     `CombPolytope.not_f0_eq_lowerBound_cube_four`
     (`PaperLib/Combinatorics/SimplePolytope/GTheorem.lean`) exhibit a genuine simple
     4-polytope (`cubeCombPolytope 4`) satisfying McMullen's conditions for which
     $f_0 \ne (4 - 1) f_3 - (4 + 1)(4 - 2)$;
     `Papers.arxiv_2405_03587.SimpleGraph.not_dual_isMcMullenFVector_completeGraph_two`
     (`Papers/arxiv_2405_03587/DualPolyhedra.lean`) verifies the $s = 2$ case on $K_2$.
   - *Amended statements*: `CombPolytope.lowerBound_f0_of_isMcMullenFVector` proves the sharp
     inequality $f_0 \ge (d - 1) f_{d - 1} - (d + 1)(d - 2)$ unconditionally for all $d \ge 2$ from
     `IsMcMullenFVector d f`, and `CombPolytope.dim_add_one_le_f0_of_isMcMullenFVector` proves
     $f_0 \ge d + 1$, from which Proposition 2.1 / 4.15
     (`Papers.arxiv_2405_03587.SimpleGraph.exists_not_dual_isMcMullenFVector_iterCone`) follows for
     *every* finite simple graph, including $s = 2$. Furthermore,
     `Papers.arxiv_2405_03587.SimpleGraph.not_dual_isMcMullenFVector_iterCone_of_pos`,
     `Papers.arxiv_2405_03587.SimpleGraph.not_isEulerianSphere_iterCone_of_pos`, and
     `Papers.arxiv_2405_03587.SimpleGraph.exists_not_dual_isCompactSimpleHPolytope_iterCone` show
     that for every $j \ge 1$, the cone $C^j(G)$ has reduced Euler characteristic $0$ and fails
     Dehn–Sommerville symmetry (hence cannot be dual to any compact simple $H$-polytope) already
     for all $j \ge 1$.

2. **Section 6 (lines 763–838) — pseudocode transcription discrepancies**:
   - *Compiled source text*:
     (a) In the cone $f$-vector algorithm (line 772), the `Else` branch writes $y_i = x_i + x_{i+1}$
         (which also reads out of bounds at $i = n$) rather than $y_i = x_{i-1} + x_i$ (as stated
         correctly in Section 3, line 266).
     (b) In the $f \to h$ algorithm (lines 805–813), the inner loop overwrites $h_k$ on each
         iteration instead of accumulating $\sum_{i = 0}^k (-1)^{k - i} \binom{n - i}{n - k}
         f_{i - 1}$ (Section 4, line 538), and omits the $(-1)^k$ factor at $i = 0$.
     (c) In the $h \to f$ algorithm (lines 826–838), the body duplicates the $f \to h$ loop rather
         than computing $f_{n - 1 - k} = \sum_{q = k}^n \binom{q}{k} h_{n - q}$ (Section 4,
         lines 543 and 688).
   - *Counterexamples*:
     - `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.not_printedConeStep_eq_faceCount`
       (`Papers/arxiv_2405_03587/SimplicialCone.lean`) verifies on `cone exampleOneComplex`
       (which has $f$-vector $(4, 4, 1)$) that $f_1 + f_2 = 5 \ne 8 = f_1(C^2(\mathcal{K}))$.
     - `Papers.arxiv_2405_03587.CombPolytope.not_printedFToH_eq_hVector_square`
       (`Papers/arxiv_2405_03587/BitConversion.lean`) verifies on the 2-dimensional square
       (dual $f$-vector $(4, 4)$, $h$-vector $(1, 2, 1)$) that retaining only the final $i = 1$
       assignment produces $4 \ne 2 = h_1$.
   - *Repaired implementations and proofs*:
     `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.coneFVectorStep` and
     `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.coneFVectorIter_eq_ofFn`
     (`SimplicialCone.lean`) implement and verify the exact cone $f$-vector recurrence;
     `Papers.arxiv_2405_03587.CombPolytope.fToHVector`,
     `Papers.arxiv_2405_03587.CombPolytope.hToFVector`,
     `Papers.arxiv_2405_03587.CombPolytope.hToFVector_fToHVector`, and
     `Papers.arxiv_2405_03587.CombPolytope.fToHVector_hToFVector` (`BitConversion.lean`) implement
     the Section 4 formulas and prove they are mutual algebraic inverses agreeing with
     `PreAbstractSimplicialComplex.hNumber` and `PreAbstractSimplicialComplex.augFaceCount`.

## Source & Attribution

- **Title**: Non-detectable Patterns Hidden within Sequences of Bits
- **Authors**: David Allen, José J. La Luz, Guarionex Salivia, and Jonathan Hardwick
- **Copyright**: Copyright © 2024 David Allen, José J. La Luz, Guarionex Salivia, and Jonathan
  Hardwick (retained under the source license below).
- **Source**: [https://arxiv.org/abs/2405.03587](https://arxiv.org/abs/2405.03587)
  (`arXiv:2405.03587v1`, staged at `part_2_prng.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind
  (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2405_03587.lean`,
  `Papers/arxiv_2405_03587/*.lean`, `Papers/arxiv_2405_03587/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating and verifying
  the mathematical definitions, theorems, proofs, and vector/bit-conversion algorithms of the
  source preprint in Lean 4, including explicit repairs for statement and pseudocode discrepancies
  documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, examples, lemmas, propositions,
  theorems, and vector/bit-conversion algorithms in Sections 2–6 of `arXiv:2405.03587v1` are
  formalized on genuine combinatorial and geometric carriers (`PreAbstractSimplicialComplex`,
  `SimpleGraph`, `Convex`, `CombPolytope`, `GeomHPolytope`, `GeomHPolytope.stdSimplex`,
  `Nat.macaulayUpper`).
- **Out of scope (empirical experiments)**: Section 7 and Appendices A–B report empirical
  $p$-value charts from executing the external NIST SP 800-22 statistical test suite on
  10-megabit streams; these numerical experiments are not mathematical theorems and are not
  formalized.

## Section-to-Module Mapping

| Paper section (`part_2_prng.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 3 (Simplicial Complexes, Cones, $f$-Vectors) & Section 4 Lemma 4.13 (`f vector cone`) | `Papers.arxiv_2405_03587.SimplicialCone` | `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.fullSimplexComplex`, `exampleOneComplex`, `iterCone`, `dimension_iterCone`, `faceCount_cone_zero`, `faceCount_cone_succ`, `faceCount_iterCone_top`, `coneFVectorStep`, `coneFVectorIter`, `coneFVectorIter_eq_ofFn`, `not_printedConeStep_eq_faceCount`, `Papers.arxiv_2405_03587.SimpleGraph.toSimplicialComplex`, `Papers.arxiv_2405_03587.SimpleGraph.dimension_iterCone_toSimplicialComplex`, `Papers.arxiv_2405_03587.SimpleGraph.faceCount_iterCone_zero`, `Papers.arxiv_2405_03587.SimpleGraph.faceCount_iterCone_one_succ`, `Papers.arxiv_2405_03587.SimpleGraph.faceCount_iterCone_one_eq_sum`, `Papers.arxiv_2405_03587.SimpleGraph.faceCount_iterCone_top` |
| Section 2 & Section 4 (Convexity, Simple Polytopes, Dehn–Sommerville, $g$-Theorem, Proposition 2.1 / 4.15, Theorem 2.2 / 4.17) | `Papers.arxiv_2405_03587.DualPolyhedra` & `PaperLib.Combinatorics.SimplePolytope.GTheorem` | `Papers.arxiv_2405_03587.Convex.convex_iff_convexCombination`, `Papers.arxiv_2405_03587.CombPolytope.IsSimpleCombPolytope.dehnSommerville`, `Papers.arxiv_2405_03587.CombPolytope.sum_hVector_eq_fVector_zero`, `CombPolytope.mcmullenG`, `CombPolytope.IsMcMullenFVector`, `CombPolytope.f0_eq_sum_mcmullenG`, `CombPolytope.lowerBound_f0_of_isMcMullenFVector`, `GeomHPolytope.billera_lee_stanley_g_theorem`, `CombPolytope.isMcMullenFVector_simplexCombPolytope`, `CombPolytope.isMcMullenFVector_cubeCombPolytope_four`, `CombPolytope.not_f0_eq_lowerBound_cube_four`, `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.dualPolytopeFVector`, `Papers.arxiv_2405_03587.SimpleGraph.exists_not_dual_isMcMullenFVector_iterCone`, `Papers.arxiv_2405_03587.SimpleGraph.not_dual_isMcMullenFVector_iterCone_of_pos`, `Papers.arxiv_2405_03587.SimpleGraph.not_isEulerianSphere_iterCone_of_pos`, `Papers.arxiv_2405_03587.SimpleGraph.exists_not_dual_isCompactSimpleHPolytope_iterCone`, `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.IsSymmetrical`, `Papers.arxiv_2405_03587.CombPolytope.IsSimpleCombPolytope.isSymmetrical_dual_of_hVector_eq_one`, `Papers.arxiv_2405_03587.CombPolytope.isSymmetrical_dual_simplexCombPolytope` |
| Section 4 Definition 4.7 & Sections 5–6 ($f \leftrightarrow h$ Conversions and Minimal-Width Bit Serialization) | `Papers.arxiv_2405_03587.BitConversion` | `Papers.arxiv_2405_03587.CombPolytope.fToHVector`, `Papers.arxiv_2405_03587.CombPolytope.hToFVector`, `Papers.arxiv_2405_03587.CombPolytope.fToHVector_eq_hNumber`, `Papers.arxiv_2405_03587.CombPolytope.hToFVector_hNumber_eq_augFaceCount`, `Papers.arxiv_2405_03587.CombPolytope.hToFVector_fToHVector`, `Papers.arxiv_2405_03587.CombPolytope.fToHVector_hToFVector`, `Papers.arxiv_2405_03587.CombPolytope.not_printedFToH_eq_hVector_square`, `Papers.arxiv_2405_03587.Nat.toBitsMSB`, `Papers.arxiv_2405_03587.Nat.head_toBitsMSB_of_pos`, `Papers.arxiv_2405_03587.Nat.ofBitsMSB`, `Papers.arxiv_2405_03587.Nat.ofBitsMSB_toBitsMSB`, `Papers.arxiv_2405_03587.Nat.concatBitsMSB`, `Papers.arxiv_2405_03587.Nat.length_concatBitsMSB` |
| Umbrella re-export | `Papers.arxiv_2405_03587` | Re-exports `SimplicialCone`, `DualPolyhedra`, and `BitConversion` |

## Non-Vacuity & Sharpness Witnesses

- **Standard $n$-simplex $\Delta^n$ and $4$-cube $I^4$**:
  `CombPolytope.isMcMullenFVector_simplexCombPolytope`, `GeomHPolytope.isMcMullenFVector_stdSimplex`,
  and `CombPolytope.isMcMullenFVector_cubeCombPolytope_four` verify under standard Lean axioms
  that `CombPolytope.IsMcMullenFVector` is inhabited on genuine combinatorial and geometric simple
  polytopes, while `Papers.arxiv_2405_03587.CombPolytope.isSymmetrical_dual_simplexCombPolytope` and
  `Papers.arxiv_2405_03587.CombPolytope.geomNerve_stdSimplex_card_eq_choose` instantiate Theorem
  2.2 / 4.17 on the standard $n$-simplex.
- **Sharpness & counterexamples**:
  `Papers.arxiv_2405_03587.SimpleGraph.dimension_iterCone_bot_ne_succ` verifies the necessity of
  $f_1(G) \ne 0$ for $\dim(C^j(G)) = j + 1$;
  `CombPolytope.not_isMcMullenFVector_macaulay_violation` verifies the independence of the
  Macaulay growth condition; `CombPolytope.not_f0_eq_lowerBound_cube_four` demonstrates strict
  inequality in Barnette's lower bound on the 4-cube;
  `Papers.arxiv_2405_03587.SimpleGraph.not_dual_isMcMullenFVector_completeGraph_two` covers the
  $s = 2$ graph $K_2$;
  `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.not_isSymmetrical_exampleOneComplex` shows
  `IsSymmetrical` is non-trivial; and
  `Papers.arxiv_2405_03587.PreAbstractSimplicialComplex.not_printedConeStep_eq_faceCount` and
  `Papers.arxiv_2405_03587.CombPolytope.not_printedFToH_eq_hVector_square` document the Section 6
  pseudocode discrepancies.

# Smooth Geometry of Skew PBW Extensions over Commutative Polynomial Rings I

Lean 4 (`v4.36.0`, module system) formalization of:

> **Andrés Rubiano and Armando Reyes**, *Smooth geometry of skew PBW extensions over commutative polynomial rings I*, `arXiv:2409.18947v1` (`math.QA`, 2025-05-26), [https://arxiv.org/abs/2409.18947](https://arxiv.org/abs/2409.18947).

All definitions, constructions, lemmas, propositions, theorems, examples, and remarks in the paper are formalized across reusable paper-independent `PaperLib` modules and `Papers/arxiv_2409_18947/` modules, together with machine-checked counterexamples and sharp repairs for the paper's typographical and scope discrepancies.

## Source & Attribution

- **Title:** Smooth geometry of skew PBW extensions over commutative polynomial rings I
- **Authors:** Andrés Rubiano, Armando Reyes
- **Original Copyright:** Copyright (c) 2025 the author(s)
- **Source Repository Pin:** [https://arxiv.org/abs/2409.18947](https://arxiv.org/abs/2409.18947) (`arXiv:2409.18947v1`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer (CC BY 4.0 §5):** The original work and this Lean 4 adaptation are provided as-is without warranties of any kind, express or implied.
- **Adaptation & Non-Endorsement:** Adapted (AI-generated Lean 4 formalization) by translating and formalizing the mathematical definitions, statements, and proofs into Lean 4 (`Papers.arxiv_2409_18947` and supporting `PaperLib` modules). No endorsement by the original authors is implied.

## Formalization Notes

Every theorem and proposition in `arXiv:2409.18947v1` (`main.tex`) is proved from first principles under standard Lean axioms. Six mathematical discrepancies between the printed text and the true algebraic/differential conditions are documented collegially below, each accompanied by both an explicit machine-checked counterexample to the literal printed claim and a complete proof of the sharp repaired statement:

1. **Characteristic-zero hypothesis (`[CharZero k]`) across connectedness and ODE steps (`main.tex:123, 488, 865, 1143, 1339, 1857, 2033, 2226, 2523`):**
   `main.tex:123` specifies only that $\Bbbk$ is a field, whereas connectedness $\ker(d|_{\Omega^0 A}) = \Bbbk$ of the twisted exterior calculus and the polynomial ODE characterization in Example 2.11(i), Remark 4.3, and Theorems 3.3, 3.5, 3.7, 4.2, 4.5, and 4.7 require $\mathrm{char}(\Bbbk) = 0$. Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, $\mathbb{F}_2[x]$ is not differentially smooth (`Papers.arxiv_2409_18947.not_isDifferentiallySmooth_mvPolynomial_finOne_zmod2`), the paper's twisted exterior calculi on $\mathbb{F}_2[t][x_1, x_2]$ and $\mathbb{F}_2[t_1, t_2][x_1, x_2]$ fail connectedness at $t^2$ (`Papers.arxiv_2409_18947.singleVar_zmod2_calculus_not_isConnected`, `Papers.arxiv_2409_18947.twoVar_zmod2_calculus_not_isConnected`), and $h(t_1) = t_1^2$ satisfies $h'(t_1) = 0$ without being constant (`Papers.arxiv_2409_18947.remark43_zmod2_nonconst`). Adding `[CharZero k]` restores all smoothness results.

2. **Omitted $q_{1,2}^{(1)}, q_{1,2}^{(2)} \neq 0$ branches in Proposition 3.2(1) (`main.tex:592–593`, Table 1 at `main.tex:605–630`):**
   Proposition 3.2(1) states that $\nu_t, \nu_{x_1}, \nu_{x_2}$ simultaneously extend to algebra automorphisms "only in cases (a), (b), (c), (d), (e), (g) and (i)", all of which set $q_{1,2}^{(1)} = q_{1,2}^{(2)} = 0$. In fact, $\mathbb{Q}[t] \otimes_{\mathbb{Q}} U(\mathfrak{n}_2)$ ($x_2 x_1 = x_1 x_2 + x_1$, $q_{1,2}^{(1)} = 1 \neq 0$) admits simultaneous commuting automorphism extensions and is differentially smooth while lying outside both printed and repaired Table 1 (`Papers.arxiv_2409_18947.singleVar2_n2Lie_auto_smooth_not_table1`). The exact necessary and sufficient condition is formalized in `Papers.arxiv_2409_18947.IsSingleVar2ExactAuto` and `Papers.arxiv_2409_18947.singleVar2_auto_iff_exact`.

3. **Typographical exponent in Table 1 row `(g₂)` (`main.tex:624`):**
   In Table 1 row `(g)` subcase 2 ($a_1 \neq 1, a_2 = 1, b_2 = 0, p_1(t) = 0, p_2(t) = p_2 \in \Bbbk$), the printed restriction $c_{1,2} = a_1^{-1}$ should be $c_{1,2} = a_1$. Printed `(g₂)` admits no automorphism extension whenever $p_2 \neq 0$ and $a_1^2 \neq 1$ (`Papers.arxiv_2409_18947.singleVar2_printed_g2_no_nuX`, `Papers.arxiv_2409_18947.singleVar2_printed_g2_no_auto`), whereas repaired `(g₂)` (`c 0 1 = a 0` in `Papers.arxiv_2409_18947.IsSingleVar2Table1Valid`) is realized by an explicit two-step Ore extension (`Papers.arxiv_2409_18947.singleVar2_g2_repaired_witness`) and validates Proposition 3.2 and Theorem 3.3 (`Papers.arxiv_2409_18947.singleVar2_table1_auto_and_comm`, `Papers.arxiv_2409_18947.singleVar2_table1_isDifferentiallySmooth`).

4. **Five typographical entries in Table 4 (`main.tex:1630–1674`, Proposition 4.1) and one index typo in `main.tex:1914`:**
   - Row `(d₂)` (`main.tex:1645`): prints $c_{1,2} = a_{211}$ instead of $c_{1,2} = a_{211}^{-1}$ (`Papers.arxiv_2409_18947.twoVar2_printed_d2_no_nuX`).
   - Row `(e₂)` (`main.tex:1648`, and `main.tex:1764` in the proof): prints $c_{1,2} = a_{211}$ (equal to $1$ in case `(e)`, causing division by zero in $p_1 = b_{11} q_{1,2}^{(2)} / (c_{1,2} - 1)$) instead of $c_{1,2} = a_{222}^{-1}$ (`Papers.arxiv_2409_18947.twoVar2_printed_e2_no_nuX`).
   - Row `(g₂)` (`main.tex:1654`): prints $b_{21} = -a_{211}^{-1} b_{11}$ and "$q_{1,2}^{(0)} \in \Bbbk$ and $c_{1,2} = 0$" instead of $b_{21} = -a_{111}^{-1} b_{11}$ and "$q_{1,2}^{(0)} = 0$ or $c_{1,2} = 1$" (`Papers.arxiv_2409_18947.twoVar2_g2_repaired_witness`).
   - Row `(j₂)` (`main.tex:1661`): prints $b_{12} = -a_{122}^{-1} b_{22}$ and "$q_{1,2}^{(0)} \in \Bbbk$ and $c_{1,2} = 0$" instead of $b_{12} = -a_{222}^{-1} b_{22}$ and "$q_{1,2}^{(0)} = 0$ or $c_{1,2} = 1$" (`Papers.arxiv_2409_18947.twoVar2_j2_repaired_witness`).
   - Row `(k₂)` (`main.tex:1664`): prints $c_{1,2} = a_{222}$ instead of $c_{1,2} = a_{222}^{-1}$ (`Papers.arxiv_2409_18947.twoVar2_printed_k2_no_nuX`, `Papers.arxiv_2409_18947.twoVar2_k2_repaired_witness`).
   - Proof of Theorem 4.2 (`main.tex:1914`): prints $dx_2 \wedge dx_1 = -c_{i,j} dx_1 \wedge dx_2$ for $-c_{1,2} dx_1 \wedge dx_2$.
   With these five repairs in `Papers.arxiv_2409_18947.IsTwoVar2Table4Valid`, `Papers.arxiv_2409_18947.twoVar2_conds_iff` gives an exact `↔` characterization, and `Papers.arxiv_2409_18947.twoVar2_table4_auto_and_comm` and `Papers.arxiv_2409_18947.twoVar2_table4_isDifferentiallySmooth` establish Proposition 4.1 and Theorem 4.2.

5. **Omitted index exclusions and subscript order in Equations `(4.59)`, `(4.62)`, and `(4.63)` (`main.tex:2064–2072` in Proposition 4.4; `main.tex:2374–2381` in Proposition 4.6):**
   - `(4.59)` omits $s \neq i, j$ and `(4.62)` omits $k \neq s, i, j$ (refuted at $n = 3$ by `Papers.arxiv_2409_18947.twoVar3_printed_459_462_refutation`).
   - `(4.63)` writes $q_{k,s}^{(s)}$ instead of $q_{s,k}^{(s)}$ in the sum over $k > s$ (refuted at $n = 4$ by $\mathbb{Q}[t_1, t_2] \otimes_{\mathbb{Q}} U(\mathfrak{g}_4)$ in `Papers.arxiv_2409_18947.twoVar4_printed_463_refutation`).
   Under `Papers.arxiv_2409_18947.TwoVarNRepairedConds`, Propositions 4.4 and 4.6 hold in full (`Papers.arxiv_2409_18947.twoVar3_auto_and_comm`, `Papers.arxiv_2409_18947.twoVarN_auto_and_comm`).

6. **Off-pair vanishing $q_{i,j}^{(s)} = 0$ ($s \neq i, j$) required in Theorems 4.5 and 4.7 (`main.tex:2226–2228, 2523–2525`, proof steps `main.tex:2259, 2552`):**
   Existence of the diagonal $(\nu, \mathrm{id})$-twisted derivation $\partial_{x_s}$ in the proof of Theorems 4.5 and 4.7 forces $q_{i,j}^{(s)} = 0$ for all $i < j$ with $s \notin \{i, j\}$ (`Papers.arxiv_2409_18947.twoVar_diagonal_leibniz_obstruction`, `Papers.arxiv_2409_18947.twoVar_twistedMultiDeriv_diagonal_obstruction`). In particular, $\mathbb{Q}[t_1, t_2] \otimes_{\mathbb{Q}} U(\mathfrak{h}_3)$ ($x_2 x_1 = x_1 x_2 + x_3$, $q_{1,2}^{(3)} = 1$) satisfies both the printed and repaired automorphism conditions yet admits no diagonal twisted derivation $\partial_{x_3}$ (`Papers.arxiv_2409_18947.twoVar3_heis3_diagonal_obstruction`). Adding `∀ i j s, i < j → s ≠ i → s ≠ j → qk i j s = 0` proves Theorems 4.5 and 4.7 (`Papers.arxiv_2409_18947.twoVar3_isDifferentiallySmooth`, `Papers.arxiv_2409_18947.twoVarN_isDifferentiallySmooth`).

## Module Organization

### Reusable `PaperLib` Foundations

- `PaperLib.Algebra.OreExtension.SkewPBW`: Skew PBW extensions (`SkewPBW.IsSkewPBWExtension`), PBW monomials, degree-lexicographic leading exponent/degree, Gallego–Lezama endomorphism/derivation system `(σ_i, δ_i)`, and structural classes (`IsQuasiCommutative`, `IsBijective`, `IsDerivationType`, `IsEndomorphismType`, `IsSemiCommutative`).
- `PaperLib.Algebra.OreExtension.QuasiCommutativePBW`: Lezama–Reyes (2014, Theorem 2.3) isomorphism between quasi-commutative skew PBW extensions and iterated injective Ore extensions of endomorphism type.
- `PaperLib.Algebra.OreExtension.SkewPBWDimension`: Finite generation and Gelfand–Kirillov dimension (`gkDim`) of skew PBW extensions over polynomial rings.
- `PaperLib.RingTheory.Noncommutative.DifferentialCalculus`: Differential calculi over algebras, connectedness, dimension, volume forms (`piVolume`, `nuVolume`), integral forms, divergences (hom-connections), higher divergences, Leibniz rule, curvature, and flatness.
- `PaperLib.RingTheory.Noncommutative.IntegrableCalculus`: Integrable differential calculi and Brzeziński–Sitarz (2017, Theorem 2.2) four-way `List.TFAE` equivalence (`DifferentialCalculus.isIntegrable_tfae`).
- `PaperLib.RingTheory.Noncommutative.DifferentialSmoothness`: Dual-form projectivity and integrability criteria (Brzeziński–Sitarz 2017, Lemmas 2.6–2.7), `DifferentialCalculus.IsDifferentiallySmooth`, and algebra-equivalence transport.
- `PaperLib.RingTheory.Noncommutative.NodalPlane`: Fiber-product isomorphism, `gkDim = 1`, and non-smoothness of `k[x, y] / ⟨x y⟩`.
- `PaperLib.RingTheory.Noncommutative.TwistedExteriorCalculus`: Brzeziński–El Kaoutit–Lomp (2010) twisted multi-derivation exterior algebra `TwistedExteriorForm`.
- `PaperLib.RingTheory.Noncommutative.TwistedExteriorSmoothness`: Smoothness criterion for twisted multi-derivation calculi, smoothness of `MvPolynomial (Fin n) k` over characteristic-zero fields, and non-smoothness of `(ZMod 2)[X]`.

### Paper Modules (`Papers/arxiv_2409_18947/`)

- `Papers/arxiv_2409_18947.lean`: Top-level public re-export umbrella.
- `Papers/arxiv_2409_18947/Prelims.lean`: 1-to-1 recalls in `Papers.arxiv_2409_18947` of all Section 2 definitions and propositions.
- `Papers/arxiv_2409_18947/Defs.lean`: Affine polynomial endomorphisms/equivalences, division-free divided-difference `σ`-derivations, Ore-step PBW lifting, `IsSingleVarSkewPBW`, `IsTwoVarSkewPBWGeneral`, `IsTwoVarSkewPBW`, and GK dimension `n + 1` / `n + 2`.
- `Papers/arxiv_2409_18947/ExteriorCalculus.lean`: Universal algebra-homomorphism and twisted-derivation lifting for general, single-variable, and two-variable skew PBW extensions.
- `Papers/arxiv_2409_18947/SmoothnessBridge.lean`: PBW-basis connectedness under `[CharZero k]` and general smoothness bridges (`IsSingleVarSkewPBW.isDifferentiallySmooth`, `IsTwoVarSkewPBW.isDifferentiallySmooth`).
- `Papers/arxiv_2409_18947/AutoLift.lean`: Affine-triangular automorphism promotion (`spbw_affineTriangular_algEquiv`) and `n`-generator variable commutation engine (`SkewPBWVarAutoConds`).
- `Papers/arxiv_2409_18947/Examples.lean`: Example 2.3 `(i)–(vi)` (iterated Ore vs. Weyl algebra, Lezama–Reyes Theorem 2.3 and UEA, Bell–Goodearl PBW extensions, 3D skew polynomial / Smith algebras, diffusion algebras, skew bi-quadratic / bi-quadratic algebras and quantum plane).
- `Papers/arxiv_2409_18947/ExamplesSmooth.lean`: Example 2.11 `(i)–(ii)` (Brzeziński 2015 Lemma 3.1 & Proposition 3.3 for `k[t][x; σ_{q,r}, δ_{p(t)}]`, `k[x_1, x_2]`, `A_1(k)`, `U(n_2)`, `O_q(k)`) and Remark 2.12 (`ℂ[x, y] / ⟨x y⟩`).
- `Papers/arxiv_2409_18947/SingleVar.lean`: Proposition 3.1 (`singleVar_x_mul_X_pow`), polynomial ODE classification, and general `n`-generator single-variable automorphism and smoothness engines.
- `Papers/arxiv_2409_18947/SingleVar2.lean`: Proposition 3.2 (`IsSingleVar2Table1Valid`, `singleVar2_table1_auto_and_comm`, `singleVar2_invalid_no_solution`, `singleVar2_auto_iff_exact`) and Theorem 3.3 (`singleVar2_table1_isDifferentiallySmooth`).
- `Papers/arxiv_2409_18947/SingleVarHighDim.lean`: Proposition 3.4, Theorem 3.5, Lemma 3.6, Theorem 3.7, and Remark 3.8 (`dualFormPairs_rescale_units`, `dualFormPairs_nonunique_of_ne_zero`).
- `Papers/arxiv_2409_18947/TwoVar.lean`: Leibniz-rule reduction (`twoVar_leibniz_reduction`) and general `n`-generator two-variable automorphism and smoothness engines.
- `Papers/arxiv_2409_18947/TwoVar2.lean`: Proposition 4.1 (`IsTwoVar2Table4Valid`, `twoVar2_conds_iff`, `twoVar2_table4_auto_and_comm`) and Theorem 4.2 (`twoVar2_table4_isDifferentiallySmooth`).
- `Papers/arxiv_2409_18947/TwoVarHighDim.lean`: Remark 4.3 (`twoVar_secondType_const_of_twistedDeriv`), Proposition 4.4, Theorem 4.5, Proposition 4.6 (`TwoVarNRepairedConds`, `twoVarN_auto_and_comm`), and Theorem 4.7 (`twoVarN_isDifferentiallySmooth`).
- `Papers/arxiv_2409_18947/ErrataOneVar.lean`: Counterexamples and non-vacuity witnesses for characteristic zero, Table 1 omitted $q_{1,2}^{(k)} \neq 0$ branches, Table 1 `(g₂)`, and 3-generator Table 2/3 smoothness (`singleVar3_table2_nonvacuity`).
- `Papers/arxiv_2409_18947/ErrataTable4.lean`: Counterexamples and repaired two-step Ore witnesses for Table 4 `(d₂)`, `(e₂)`, `(g₂)`, `(j₂)`, and `(k₂)`.
- `Papers/arxiv_2409_18947/ErrataHighDim.lean`: Counterexamples to printed `(4.59)`, `(4.62)`, and `(4.63)`, diagonal twisted-derivation obstruction for $\mathbb{Q}[t_1, t_2] \otimes U(\mathfrak{h}_3)$, and non-vacuity witness for Theorems 4.5 and 4.7 (`twoVar3_smooth_nonvacuity`).

## Source-to-Declaration Correspondence

| Paper Item | Source (`main.tex`) | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 2.1 (`defpbwextension`) | `L130–149` | `Papers.arxiv_2409_18947.IsSPBWExtension`, `spbwMonomial`, `spbwExp`, `spbwDeg`, `spbwSigma`, `spbwDelta` |
| Definition 2.2 (`quasicommutativebijective`) | `L157–172` | `IsSPBWQuasiCommutative`, `IsSPBWBijective`, `IsSPBWDerivationType`, `IsSPBWEndomorphismType`, `IsSPBWSemiCommutative` |
| Example 2.3(i) | `L178–183` | `oreExtension_twoStep_isSkewPBWExtension`, `weylAlgebra_fin1_isSkewPBWExtension`, `weylAlgebra_fin1_not_isQuasiCommutative` |
| Example 2.3(ii) | `L184–185` | `quasiCommutative_isIteratedInjOreExtension`, `universalEnvelopingAlgebra_isSkewPBWExtension`, `universalEnvelopingAlgebra_isDerivationType` |
| Example 2.3(iii) | `L186–187` | `IsBellGoodearlPBW`, `IsBellGoodearlPBW.toIsSkewPBWExtension`, `universalEnvelopingAlgebra_isBellGoodearlPBW` |
| Example 2.3(iv) | `L188–194` | `Is3DSkewPolyAlgebra`, `Is3DSkewPolyAlgebra.toIsSkewPBWExtension`, `smithAlgebra_linear_isSkewPBWExtension` |
| Example 2.3(v) | `L195–210` | `IsDiffusionAlgebra`, `IsDiffusionAlgebra.toIsSkewPBWExtension`, `twoSpeciesDiffusion_isSkewPBWExtension` |
| Example 2.3(vi) | `L211–222` | `IsSkewBiQuadraticAlgebra`, `IsBiQuadraticAlgebra`, `quantumPlane_isBiQuadraticAlgebra`, `quantumPlane_isSkewPBWExtension` |
| Definition 2.4 | `L252–260` | `IsDGAlgebra`, `IsDifferentialCalculus`, `IsConnectedCalculus`, `HasCalculusDimension`, `IsVolumeForm`, `piVolumeForm`, `nuVolumeEquiv` |
| Definition 2.5 | `L288–310` | `IntegralForm`, `Divergence`, `higherDivergence`, `higherDivergence_leibniz` |
| Definition 2.6 | `L312–317` | `divergenceCurvature`, `IsFlatDivergence`, `higherDivergence_comp_eq_zero` |
| Definition 2.7 | `L325–336` | `IsIntegrableCalculus` |
| Proposition 2.8 (`integrableequiva`) | `L342–367` | `integrableCalculus_tfae` |
| Proposition 2.9 (`BrzezinskiSitarz2017Lemmas2.6and2.7`) | `L455–469` | `rightDegreePiece_projective_of_dualFormPair`, `rightDegreePiece_finite_of_dualFormPair`, `leftDegreePiece_projective_of_dualFormPair`, `leftDegreePiece_finite_of_dualFormPair`, `integrable_of_dualFormPairs` |
| Definition 2.10 (`BrzezinskiSitarz2017Definition2.4`) | `L480–482` | `IsDifferentiallySmooth` |
| Example 2.11(i) | `L488–489` | `isDifferentiallySmooth_mvPolynomial`, `not_isDifferentiallySmooth_mvPolynomial_finOne_zmod2` |
| Example 2.11(ii) | `L490–527` | `IsBrzezinskiSmoothCase`, `brzezinski_automorphisms_iff`, `brzezinski_nu_comm`, `isDifferentiallySmooth_brzezinski_oreExtension`, `isDifferentiallySmooth_weylAlgebra_fin1`, `isDifferentiallySmooth_universalEnveloping_n2Lie`, `isDifferentiallySmooth_quantumPlane` |
| Remark 2.12 | `L532–534` | `not_isDifferentiallySmooth_complex_nodalPlaneQuotient` |
| Proposition 3.1 (`commrel`) | `L563–569` | `singleVar_x_mul_X_pow` |
| Proposition 3.2 (`autoSkewPBW`) | `L582–642` | `IsSingleVar2Table1Valid`, `singleVar2_table1_auto_and_comm`, `singleVar2_invalid_no_solution`, `singleVar2_auto_iff_exact`, `singleVar2_n2Lie_auto_smooth_not_table1`, `singleVar2_printed_g2_no_nuX`, `singleVar2_g2_repaired_witness` |
| Theorem 3.3 (`smoothPBW2`) | `L865–867` | `singleVar2_table1_isDifferentiallySmooth` |
| Proposition 3.4 (`autoSkewPBWdim3`) | `L981–1023` | `singleVar3_table2_auto_and_comm` |
| Theorem 3.5 (`smoothPBW3`) | `L1143–1145` | `singleVar3_table2_isDifferentiallySmooth`, `singleVar3_table2_nonvacuity` |
| Lemma 3.6 (`autoSkewPBWdimn`) | `L1295–1337` | `IsSingleVarTableNValid`, `singleVarTableN_auto_and_comm` |
| Theorem 3.7 (`smoothPBWn`) | `L1339–1341` | `singleVarTableN_isDifferentiallySmooth` |
| Remark 3.8 | `L1461–1463` | `dualFormPairs_rescale_units`, `dualFormPairs_nonunique_of_ne_zero` |
| Proposition 4.1 (`autoSkewPBW22`) | `L1604–1686` | `IsTwoVar2Table4Valid`, `twoVar2_conds_iff`, `twoVar2_table4_auto_and_comm`, `twoVar2_printed_d2_no_nuX`, `twoVar2_printed_e2_no_nuX`, `twoVar2_printed_k2_no_nuX`, `twoVar2_k2_repaired_witness`, `twoVar2_g2_repaired_witness`, `twoVar2_j2_repaired_witness` |
| Theorem 4.2 (`smoothPBW22`) | `L1857–1859` | `twoVar2_table4_isDifferentiallySmooth` |
| Remark 4.3 (`otherauto`) | `L1993–2034` | `twoVar_secondType_const_of_twistedDeriv`, `remark43_zmod2_nonconst` |
| Proposition 4.4 (`autoSkewPBW23`) | `L2049–2084` | `twoVar3_auto_and_comm`, `twoVar3_printed_459_462_refutation` |
| Theorem 4.5 (`smoothPBW23`) | `L2226–2228` | `twoVar3_isDifferentiallySmooth`, `twoVar3_heis3_diagonal_obstruction`, `twoVar3_smooth_nonvacuity` |
| Proposition 4.6 (`autoSkewPBW2n`) | `L2360–2393` | `TwoVarNRepairedConds`, `twoVarN_auto_and_comm`, `twoVar4_printed_463_refutation` |
| Theorem 4.7 (`smoothPBW2n`) | `L2523–2525` | `twoVarN_isDifferentiallySmooth`, `twoVar_diagonal_leibniz_obstruction`, `twoVar_twistedMultiDeriv_diagonal_obstruction` |

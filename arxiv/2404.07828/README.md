# Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Aleks Kissinger and John van de Wetering,
*"Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)"*
(`arXiv:2404.07828`, QPL 2024, DOI `10.4204/EPTCS.406.4`), proved unconditionally under standard
Lean axioms (`0` `sorry`, `0` custom axioms). All declarations reside inside
`namespace Papers.arxiv_2404_07828` and are exported via `Papers/arxiv_2404_07828.lean`.

Two minor statement-level discrepancies in the compiled source text—the row-count parity condition
in Theorem 3.2 / Theorem A.3 (`thm:indicator`) and the unsigned phase-gadget signs in Example 4.4
(`[[8, 3, 2]]` colour code)—are documented with compiling counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes) below; all downstream results (including Theorems 3.4,
4.1, Corollary 3.6, Examples 4.3–4.4, and Appendices A–B) are proved unconditionally in full.

## Source & Attribution

- **Title**: *Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)*
- **Author(s)**: Aleks Kissinger, John van de Wetering
- **Copyright**: Copyright © 2024 Aleks Kissinger, John van de Wetering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07828 (`arXiv:2404.07828v3`); DOI: https://doi.org/10.4204/EPTCS.406.4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization directly reuses canonical upstream structures and theorems rather than
duplicating them:

- **`CslibFrontier`** (`CslibFrontier.Computability.Circuit.Quantum.Basic`,
  `CslibFrontier.Computability.Coding.ReedMuller`):
  - `Cslib.Quantum.Gate`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`,
    `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Circuit.IsOver`,
    `Cslib.Quantum.Circuit.matrix` for diagonal unitaries, `D₃`, and `CNOT + T` circuits
    (Theorem 1.2, Corollary 3.6, Section 4).
  - `Cslib.Code.reedMuller` for binary Reed–Muller codes `RM(r, m)` (Definition A.1, Theorem A.2,
    Theorem 3.2 / A.3).
- **`TauCeti`** (`TauCeti.InformationTheory.Coding.EuclideanDual`,
  `TauCeti.InformationTheory.Coding.Matrix`):
  - `Submodule.euclideanDual`, `Matrix.generatedBy`, `Matrix.checkedBy` for Reed–Muller duality
    (Theorem A.2) and CSS stabilizer/normalizer codes (Section 4).
- **`PaperLib`** (`PaperLib.InformationTheory.Coding.CSSCode.Basic`):
  - `QuantumCoding.CSSCode`, `Commutes`, `xStabilizerCode`, `zStabilizerCode`, `xNormalizerCode`,
    `zNormalizerCode`, `logicalDim`, `xDist`, `zDist`, `dist` for CSS code presentations and exact
    `[[15, 1, 3]]` and `[[8, 3, 2]]` parameter verifications (Section 4, Examples 4.3–4.4).

## Module Overview

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2404_07828.lean` | Public umbrella re-exporting all 19 modules |
| `Triorthogonal.lean` | Boolean Fourier transform (`eq:Boolean-IFourier`), `diagGate`, `phaseGadgetUnitary`, `cczGate` (`eq:ccz`), `IsTriorthogonal`, `IsSemiTriorthogonal`, Example 1.1 (`sn14Matrix`) |
| `ReedMullerIndicator.lean` | Binary Reed–Muller duality (Theorem A.2), `indicatorPoly` (Definition 3.1), Theorem 3.2 / A.3 sharp repairs & odd-row counterexample |
| `CliffordHierarchy.lean` | Pauli/Clifford/`D₃` predicates, Theorem 1.2 (`thm:gadget-triortho`), non-vacuity witnesses |
| `ZXCalculus.lean` | `ZXDiagram` PROP syntax, `sem` (`eq:spiders`), `ScalarEq`, `CliffordZXEq` (Figure 1), `CliffordZXEq.sound` |
| `ZXDerived.lean` | Derived Clifford ZX identities, Hadamard layers, X-spider rules, and the Hopf law (`CliffordZXEq.hopf`) |
| `ScalableWire.lean` | Wire-routing equivalences (`midSwap`), binary matrix stacking (`vstack`, `hstack`, `blockDiag`, `permMatrix`), register-wire helpers |
| `ScalableRegisters.lean` | Scalable bold Z/X spider layers (`zCopy`, `xAdd`, `zMerge`) and bialgebra/fusion laws |
| `ScalableArrows.lean` | Scalable matrix arrows (`rowArrow`, `arrow`, `eq:arrow-def`) and exact semantics (`sem_arrow`) |
| `ScalableZX.lean` | Scalable arrow copy, composition, stacking, and block-diagonal laws (`eq:arrow-copy`, `eq:arrow-block-matrix`) |
| `PhaseGadgetDiag.lean` | Scalable phase-gadget diagrams `D_M` (`eq:phase-gadget-scalable`), semantics, fusion (`eq:gadget-fusion`), commutativity, and arrow pushing |
| `SpiderNestDefs.lean` | Bitstring matrices `B_n`, `snMatrix`, inductive spider-nest maps `s_n` (Definition 2.1, `eq:sn-def`), and CNOT-fork decomposition |
| `SpiderNest.lean` | Theorem 2.2 (`thm:sn-char`, `eq:sn-char`), `sn-char-2`, and `CliffordS4Eq` (`eq:s4-rule`) with soundness (`CliffordS4Eq.sound`) |
| `DiagCliffordCZ.lean` | Diagonal Clifford phase-gadget pullback, `CZ` diagram factorization, and `π/2`-gadget identities |
| `DiagClifford.lean` | Canonical normal form and completeness of `CliffordZXEq` for `π/2` diagonal Clifford phase gadgets |
| `SpiderNestSep.lean` | Lemma 3.3 (`lem:sn-sep`, `eq:sn-sep`) and monomial-block cancellation (`eq:sn-x-spiders`) |
| `Completeness.lean` | Theorem 3.4 (`thm:diag-complete`): diagonal completeness of Clifford + S4 for `π/4` phase gadgets |
| `CNOTComplete.lean` | Corollary 3.6 (`cor:CNOT+T`): `CNOT + T` circuit normal form and completeness of Clifford + S4 |
| `TransversalCSS.lean` | `cssCodeOfLS` bridge to `QuantumCoding.CSSCode`, graphical encoder (`encoder-scalable`), Theorem 4.1 (`thm:char-transversal`), Remark 4.2 |
| `CSSExamplesAndAlgos.lean` | Appendix B (`app:algos`) weight-`≤ 3` spanning & `ZMod 8` matrix `N̂` kernel characterisation, Example 4.3 (`[[15, 1, 3]]`), Example 4.4 (`[[8, 3, 2]]`) |

## Source-to-Lean Correspondence

All declarations below live under `namespace Papers.arxiv_2404_07828` (with ZX-diagram combinators
and equivalence rules under `Papers.arxiv_2404_07828.ZXDiagram`).

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eq. `eq:spiders` & generators (`main.tex:190-213`) | `ZXDiagram`, `ZXDiagram.zSpiderMat`, `ZXDiagram.sem`, `ZXDiagram.sem_zSpider_apply`, `ZXDiagram.sem_xSpider_apply` |
| Fig. 1 (`fig:zx-rules`, `main.tex:238-243`) | `ZXDiagram.CliffordZXEq`, `ZXDiagram.CliffordZXEq.sound`, `ZXDiagram.CliffordZXEq.hopf` |
| Eq. `eq:ccz` (`main.tex:223-230`) | `cczGate`, `cczGate_eq_phasePoly` |
| Eq. `eq:gadget-fusion` (`main.tex:233-235`) | `ZXDiagram.CliffordZXEq.phaseGadgetDiag_fusion` |
| Eq. `eq:Boolean-IFourier` (`main.tex:256-258`) | `xor_val_eq_sum_nonempty_powerset`, `xor_val_mod_eight`, `phasePolyWeight_mod_eight` |
| Triorthogonal / semi-triorthogonal (`main.tex:267-290`) | `IsTriorthogonal`, `IsSemiTriorthogonal`, `IsTriorthogonal.isSemiTriorthogonal` |
| Example 1.1 (`eq:sn-1-4-matrix`, `main.tex:275-285`) | `sn14Matrix`, `isTriorthogonal_sn14Matrix`, `phaseGadgetUnitary_sn14Matrix` |
| Theorem 1.2 (`thm:gadget-triortho`, `main.tex:295-297`) | `gadget_triortho`, `phaseGadgetUnitary_eq_one_iff`, `isClifford_phaseGadgetUnitary_iff`, `phaseGadgetUnitary_mem_diagCliffordHierarchy3`, `gadget_triortho_witnesses` |
| Scalable ZX arrows & rules (`eq:arrow-def`, `eq:arrow-copy`, `eq:arrow-block-matrix`, `main.tex:305-341`) | `ZXDiagram.arrow`, `ZXDiagram.sem_arrow`, `ZXDiagram.CliffordZXEq.arrow_copy_z`, `ZXDiagram.CliffordZXEq.arrow_copy_x`, `ZXDiagram.CliffordZXEq.arrow_vstack`, `ZXDiagram.CliffordZXEq.arrow_hstack`, `ZXDiagram.CliffordZXEq.arrow_block`, `ZXDiagram.CliffordZXEq.arrow_comp` |
| Eq. `eq:phase-gadget-scalable` (`main.tex:346-348`) | `ZXDiagram.phaseGadgetDiag`, `ZXDiagram.sem_phaseGadgetDiag` |
| Definition 2.1 (`def:sn`, `eq:sn-def`, `main.tex:353-358`) | `ZXDiagram.spiderNestMap`, `ZXDiagram.bitstringMatrix`, `ZXDiagram.snMatrix` |
| Theorem 2.2 (`thm:sn-char`, `eq:sn-char`, `main.tex:386-401`) | `ZXDiagram.CliffordZXEq.spiderNestMap_eq_direct`, `ZXDiagram.CliffordZXEq.spiderNestMap_eq_scalable` |
| Eq. `sn-char-2` (`main.tex:403-407`) | `ZXDiagram.CliffordZXEq.spiderNestMap_xSpider` |
| S4-rule (`eq:s4-rule`, `eq:s4-as-gadgets`, `main.tex:412-431`) | `ZXDiagram.CliffordS4Eq`, `ZXDiagram.CliffordS4Eq.sound`, `ZXDiagram.isTriorthogonal_snMatrix_four` |
| Definition 3.1 (`main.tex:418-420`) | `indicatorPoly`, `indicatorPoly_apply` |
| Theorem 3.2 (`thm:indicator`, `main.tex:422-424`) & Theorem A.3 (`main.tex:616-624`) | `isSemiTriorthogonal_iff_indicatorPoly_mem_of_even`, `isSemiTriorthogonal_iff_indicatorPoly_mod_zero`, `indicatorPoly_literal_counterexample` (see [Formalization Notes](#formalization-notes)) |
| Lemma 3.3 (`lem:sn-sep`, `eq:sn-sep`, `main.tex:435-443`) | `ZXDiagram.CliffordS4Eq.spiderNestMap_sep` |
| Eqs. `eq:sn-x-spiders` / `eq:triortho-map2` (`main.tex:446-453`) | `ZXDiagram.CliffordS4Eq.phaseGadgetDiag_monomialBlock_eq_id`, `ZXDiagram.CliffordS4Eq.phaseGadgetDiag_monomial_eq_id` |
| Theorem 3.4 (`thm:diag-complete`, `main.tex:456-467`) | `ZXDiagram.CliffordS4Eq.phaseGadgetDiag_eq_id_iff`, `ZXDiagram.CliffordS4Eq.phaseGadgetDiag_eq_iff`, `ZXDiagram.CliffordS4Eq.phaseGadgetDiag_complete` |
| Corollary 3.6 (`cor:CNOT+T`, `main.tex:475-480`) | `phaseTGate`, `cnotTGateSet`, `cnotTToZX`, `sem_cnotTToZX`, `ZXDiagram.CliffordZXEq.cnotT_normalForm`, `ZXDiagram.CliffordS4Eq.cnotT_complete`, `ZXDiagram.CliffordS4Eq.cnotT_complete_scalarEq` |
| CSS presentation & encoder (`encoder-scalable`, `main.tex:495-503`) | `cssCodeOfLS`, `cssCodeOfLS_commutes`, `cssCodeOfLS_logicalDim`, `cssEncoderMap`, `ZXDiagram.cssEncoderZX`, `ZXDiagram.sem_cssEncoderZX`, `IsSingleQubitTransversalP`, `isSingleQubitTransversalP_unitary_prod` |
| Theorem 4.1 (`thm:char-transversal`, `main.tex:505-522`) | `ZXDiagram.transversalBlock`, `ZXDiagram.CliffordZXEq.phaseGadgetDiag_transversalBlock`, `ZXDiagram.CliffordZXEq.transversal_push`, `ZXDiagram.CliffordS4Eq.transversal_push_eq_encoder`, `char_transversal_fixed`, `char_transversal` |
| Remark 4.2 (`main.tex:524-526`) | `IsMultiBlockTransversalP`, `char_transversal_multiBlock` |
| Example 4.3 (`[[15, 1, 3]]` QRM, `main.tex:537-551`) | `qrm15CSSCode`, `qrm15_commutes`, `qrm15_logicalDim`, `qrm15_xDist`, `qrm15_zDist`, `qrm15_dist`, `qrm15_triorthogonal`, `qrm15_transversal_T_dag`, `qrm15_transversal_zx` |
| Example 4.4 (`[[8, 3, 2]]` colour code, `main.tex:553-566`) | `cc8CSSCode`, `cc8_commutes`, `cc8_logicalDim`, `cc8_xDist`, `cc8_zDist`, `cc8_dist`, `cc8_displayed_triorthogonal`, `cc8_displayed_transversal`, `cc8_displayed_eq_neg_conj_ccz`, `cc8_displayed_ne_ccz`, `cc8_signed_triorthogonal`, `cc8_signed_transversal_ccz`, `cc8_signed_transversal_zx` (see [Formalization Notes](#formalization-notes)) |
| Definition A.1 (`main.tex:589-591`) | `reedMullerBinary` (reusing `Cslib.Code.reedMuller`) |
| Theorem A.2 (`thm:rm-dual`, `main.tex:595-612`) | `reedMullerBinary_euclideanDual`, `reedMullerBinary_three_euclideanDual` |
| Appendix B (`app:algos`, `main.tex:626-665`) | `WeightLeThreeIndex`, `card_weightLeThreeIndex`, `weightLeThreeMatrix`, `selectorMatrix`, `repeatRows`, `hatMatrix`, `exists_weightLeThree_phaseGadgetUnitary`, `isTriorthogonal_repeatRows_iff_hatMatrix_mulVec_eq_zero`, `isTriorthogonal_transversalBlock_repeatRows_iff`, `transversal_eq_iff_hatMatrix_kernel`, `exists_hatMatrix_kernel_of_transversal` |

## Formalization Notes

1. **Theorem 3.2 / Theorem A.3 (`thm:indicator`, `main.tex:422-424` and `main.tex:616-624`, `arXiv:2404.07828`) — zero-row / row-count parity condition:**
   The paper states that an arbitrary binary matrix $M$ with $n$ columns is semi-triorthogonal if
   and only if its indicator polynomial $P_M$ lies in $\mathrm{RM}(n - 4, n)$. In the proof in
   Appendix A (`main.tex:623`), semi-triorthogonality requires $[P_M]$ to be orthogonal to all
   non-constant monomials $[x_i x_j x_k]$ (equivalently $[x_i]$, $[x_i x_j]$, $[x_i x_j x_k]$),
   which span the subspace of polynomials in $\mathrm{RM}(3, n)$ vanishing at $\vec 0$, whereas
   orthogonality to the constant monomial $[1] \in \mathrm{RM}(3, n)$ additionally forces $M$ to
   have an even number of rows. Adding or removing a single all-zero row $\vec 0$ preserves
   semi-triorthogonality (and leaves $U_M$ unchanged) while toggling the constant-monomial inner
   product $[1] \cdot [P_M]$.
   - **Witness:** `Papers.arxiv_2404_07828.indicatorPoly_literal_counterexample` exhibits two
     explicit odd-row-count triorthogonal (hence semi-triorthogonal) witnesses: the paper's own
     `15 × 4` Example 1.1 matrix `sn14Matrix` and the `1 × 4` zero matrix `0`, neither of whose
     indicator polynomials lies in `reedMullerBinary 0 4` (or even `reedMullerBinary 3 4`).
   - **Sharp repairs:** `Papers.arxiv_2404_07828.isSemiTriorthogonal_iff_indicatorPoly_mem_of_even`
     establishes the exact equivalence
     `IsSemiTriorthogonal M ↔ indicatorPoly M ∈ reedMullerBinaryInt ((n : ℤ) - 4) n` whenever
     `Even k` (the row count is even), and
     `Papers.arxiv_2404_07828.isSemiTriorthogonal_iff_indicatorPoly_mod_zero` establishes the
     unconditional equivalence for all row counts:
     `IsSemiTriorthogonal M ↔ ∃ c : ZMod 2, indicatorPoly M + c • zeroIndicator n ∈ reedMullerBinaryInt ((n : ℤ) - 4) n`.
   - **Downstream impact:** None. In Theorem 3.4 (`thm:diag-complete`), adding a single all-zero
     row to $M$ leaves $D_M$ invariant in `CliffordZXEq`
     (`ZXDiagram.CliffordZXEq.phaseGadgetDiag_zeroRow`), so the proof of Theorem 3.4
     (`ZXDiagram.CliffordS4Eq.phaseGadgetDiag_complete`) and Corollary 3.6
     (`ZXDiagram.CliffordS4Eq.cnotT_complete`) go through unconditionally.

2. **Example 4.4 (`main.tex:553-566`, `arXiv:2404.07828`) — signs of phase gadgets in the `[[8, 3, 2]]` colour code:**
   The displayed `16 × 4` matrix (`main.tex:556-563`) is indeed triorthogonal
   (`cc8_displayed_triorthogonal`), and its right-hand block `(L, S)` defines the `[[8, 3, 2]]`
   colour code (`cc8_logicalDim`, `cc8_xDist`, `cc8_zDist`, `cc8_dist`). Taking $P = I_8$
   (physical $T^{\otimes 8}$) and the displayed upper-left block $H = B_3$ (all 8 three-bitstrings
   with positive $\pi/4$ phases) therefore implements $D_{B_3}^\dagger$
   (`cc8_displayed_transversal`). However, because all rows of $B_3$ enter with positive signs
   rather than the alternating signs of Eq. `eq:ccz`, the resulting logical gate is
   $D_{B_3}^\dagger = \mathrm{diag}(1, -1, -1, -1, -1, -1, -1, -1) = -X^{\otimes 3}\,\mathrm{CCZ}\,X^{\otimes 3}$,
   which is Clifford-equivalent to $\mathrm{CCZ}$ rather than literally equal to $\mathrm{CCZ}$.
   - **Witnesses:** `Papers.arxiv_2404_07828.cc8_displayed_eq_neg_conj_ccz` proves the exact
     Clifford-conjugation identity $D_{B_3}^\dagger = -X^{\otimes 3}\,\mathrm{CCZ}\,X^{\otimes 3}$,
     and `Papers.arxiv_2404_07828.cc8_displayed_ne_ccz` proves
     `(phaseGadgetUnitary cc8H_displayed)⁻¹ ≠ cczGate` (evaluated on $|100\rangle$).
   - **Sharp repair:** On the exact same `[[8, 3, 2]]` code `(cc8L, cc8S)`, applying $T$
     (multiplicity `1`) on the even-parity physical qubits $\{0, 3, 5, 6\}$ and $T^\dagger$
     (multiplicity `7`) on the odd-parity physical qubits $\{1, 2, 4, 7\}$ (`cc8P_signed`)
     together with the signed Eq. `eq:ccz` phase-gadget matrix `cc8H_ccz`
     (`phaseGadgetUnitary_cc8H_ccz : phaseGadgetUnitary cc8H_ccz = cczGate`) yields a
     triorthogonal block matrix (`cc8_signed_triorthogonal`) and implements literal `cczGate`
     (`cc8_signed_transversal_ccz` and `cc8_signed_transversal_zx`).

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2404_07828
lake exe axioms --module Papers.arxiv_2404_07828
lake exe runLinter --no-build
```

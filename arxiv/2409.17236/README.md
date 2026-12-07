# Measuring Entanglement by Exploiting its Anti-symmetric Nature (`arXiv:2409.17236v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peyman Azodi, Benjamin Lienhard, and Herschel A. Rabitz, *"Measuring Entanglement by Exploiting its Anti-symmetric Nature"* (`arXiv:2409.17236v1`).

## Source & Attribution

- **Title**: *Measuring Entanglement by Exploiting its Anti-symmetric Nature*
- **Author(s)**: Peyman Azodi, Benjamin Lienhard, Herschel A. Rabitz
- **Copyright**: Copyright © 2024 Peyman Azodi, Benjamin Lienhard, Herschel A. Rabitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17236 (`arXiv:2409.17236v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: Formalizes every definition, identity, bound, and proof in the compiled main text of `MainV3.tex` (`arXiv:2409.17236v1`, lines `1–496` up to `\end{document}`; lines `497–1326` and ancillary files lie after `\end{document}` and are not part of the compiled document) under standard Lean axioms.
- **Paper-independent prerequisite foundation**: The multivariable Girard–Waring partition identity expressing symmetric power sums in terms of elementary symmetric polynomials was formalized independently in `PaperLib.Algebra.GirardWaring.SymmetricPowerSum` (`PaperLib/Algebra/GirardWaring/SymmetricPowerSum.lean`), building on Mathlib's Newton identities.

## Formalization & Notation Notes

- **Eq. `(\ref{EEf})` (`MainV3.tex:383–392`)**: In Eq. `(\ref{EEf})`, after summing out $p_1$ in terms of $(p_2, \dots, p_r)$, the printed display writes $\sum_{l=1}^r l p_l$ in two summation bounds while keeping $p_2 \ge 0, \dots, p_r \ge 0$ and $(k - \sum_{l=2}^r l p_l)!$ in the denominator, and uses $\mathbf{S}_{\mathrm{vN}}(\rho_{\mathcal{M}}) \gtrsim \mathbf{S}_r(\rho_{\mathcal{M}})$ informally to indicate that $\mathbf{S}_r$ approximates $\mathbf{S}_{\mathrm{vN}}$ (line 383). In `TruncatedEntropy.lean`, `truncatedEntropyTerm` and `truncatedEntropy` sum over tail partition tuples supported on $\{2, \dots, r\}$ (`waringTailTuples`), establishing the exact Waring-series reindexing (`truncatedEntropyTerm_eq_vonNeumannWaringTerm`), `S_1 = 0`, `S_n = S_vN` (`truncatedEntropy_card_eq_vonNeumannEntropy`), `S_r = S_vN` when `|v_l|^2 = 0` for `l > r`, the closed form for `e_2 = a(1 - a)` (`truncatedEntropy_two_eq_of_eq_mul_one_sub`), and unconditional `Summable` convergence of `S_2`.
- **Supplemental Material & multi-replica remarks**: References to external Supplemental Material numerical plots (lines 383, 392) and the unproved remark on `r - 1` beamsplitters across `r` replicas (line 468) are prose references to uncompiled/external material; the complete `r = 2` fermionic beamsplitter protocol in the compiled paper (lines 394–469) is formalized in full in `FockCAR.lean` and `FermionicProbes.lean`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers.arxiv_2409_17236` (`Papers/arxiv_2409_17236.lean`) | Root umbrella module re-exporting all paper modules. |
| `Papers.arxiv_2409_17236.Defs` | Bipartite coordinates, projected states `projectedR`/`projectedM`, reduced density matrix `reducedDensityMatrix` (built on `Matrix.pureVecDensity` and `Matrix.partialTraceRight`), Rényi entropies `H^(2)`/`H^(α)`, `entanglementMeasureQ2`, exterior `r`-form covectors `braWedge`, Gram determinant `gramInner`, and `higherOrderVolumeSq`. |
| `Papers.arxiv_2409_17236.HigherOrderVolumes` | Linear/Rényi-2 identities, permutation antisymmetry of `braWedge`, Gram pairing `evalBraWedge_braWedge_ketTensor`, equality `|v_r|^2 = principalMinorSum = e_r`, the complete `Q̃_M^(2)` identity chain, and unitary basis invariance of `ρ_M` and `|v_r|^2`. |
| `Papers.arxiv_2409_17236.FockCAR` | Finite-mode fermionic Fock space (`FockSpace I = EuclideanSpace ℂ (Finset I)`), creation/annihilation operators via `TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates`, canonical anti-commutation relations (CAR), and multi-fermion Fock state orthonormality. |
| `Papers.arxiv_2409_17236.FermionicProbes` | Single-fermion embedding, two-copy input state, 50:50 beamsplitter CAR transformation, bunching-port projection and decompositions, `P_{Fermion bunching} = |v_2|^2 = Q̃_M^(2)`, vanishing on product states, `< 1/2` bound, purity criterion, and basis invariance. |
| `Papers.arxiv_2409_17236.SymmetricMeasures` | Algebraic independence of ESPs, unique representation of order-`r` symmetric entanglement measures in `|v_1|^2, ..., |v_{min r n}|^2`, Girard–Newton and `ordBellPoly` purity formulas, and Waring series for `S_vN`. |
| `Papers.arxiv_2409_17236.TruncatedEntropy` | Factorial decay `|v_i|^2 ≤ 1/i!` (strict for `i ≥ 2`), truncated entanglement entropy `S_r`, `S_1 = 0`, `S_n = S_vN`, effective-rank truncation `S_r = S_vN`, real-root closed form for `S_2`, and unconditional convergence (`Summable`) of `S_2`. |
| `Papers.arxiv_2409_17236.Examples` | Concrete domain witnesses: two-qubit Bell and product states, non-degenerate three-level (`n = 3`) qutrit state (`|v_3|^2 = 1/36 > 0`), and general `d`-level maximally entangled family. |
| `PaperLib.Algebra.GirardWaring.SymmetricPowerSum` | Paper-independent integral and characteristic-zero multivariable Girard–Waring partition identities for symmetric power sums `MvPolynomial.psum` in terms of `MvPolynomial.esymm`. |

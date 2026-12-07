# On the Energy Barrier of Hypergraph Product Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *On the energy barrier of hypergraph product codes* by Guangqi Zhao, Andrew C. Doherty, and Isaac H. Kim (`arXiv:2407.20526v1`, DOI `10.1103/PhysRevLett.134.180601`).

All definitions and theorems are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2407_20526` on canonical `Mathlib`, `TauCeti`, `CslibFrontier`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *On the energy barrier of hypergraph product codes*
- **Author(s)**: Guangqi Zhao, Andrew C. Doherty, Isaac H. Kim
- **Copyright**: Copyright © 2024 Guangqi Zhao, Andrew C. Doherty, Isaac H. Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20526v1 (`arXiv:2407.20526v1`); DOI: https://doi.org/10.1103/PhysRevLett.134.180601
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

The formalization proves the main theorem (Eq. (1), Theorem 2) and every supporting definition, lemma, proposition, appendix identity, and application in `main.tex`:

- For any `(w_c, w_q)` quantum stabilizer code, any stabilizer has energy barrier `Δ(s) ≤ (w_c / 2) * w_q ≤ w_c * w_q` (Lemma 1), and multiplying a logical operator `L` by a stabilizer `s` satisfies `Δ(Ls) ≤ max (Δ(L), w_c * w_q)` (Theorem 1), giving exact invariance `Δ(Ls) = Δ(L)` whenever `w_c * w_q ≤ Δ(L)` or `w_c * w_q ≤ Δ(Ls)`.
- For any hypergraph product CSS code `HGP(H₁, H₂)`, canonical logical-`Z` operators form a complete set of logical-`Z` coset representatives (`k = k₁k₂ + k₁ᵀk₂ᵀ`), and their energy barrier satisfies `Δ(z) ≥ min(Δ(H₁), Δ(H₂ᵀ))` via column-sum weight reduction (Lemma 4), path localization (Lemma 2), and reduction from composite to elementary canonical operators (Lemma 3), yielding Proposition 1.
- Combining both sides via the exact `X`/`Z` swap and transpose dualities yields the unconditional tight bounds `Δ(H) ≤ Δ_can(H) ≤ max(Δ(H), (w_c / 2) * w_q) ≤ Δ(H) + w_c * w_q` and exact equality `Δ(H) = min(Δ(H₁), Δ(H₂), Δ(H₁ᵀ), Δ(H₂ᵀ))` whenever the parent barriers are at least `w_c * w_q` (Theorem 2, Eq. (1)).
- Concrete applications formalize the bipartite vertex expander energy-barrier lower bound, an unconditional probabilistic existence proof of two-sided sparse expanding parent codes furnishing a joint intended-domain witness for Theorem 2 at arbitrarily large barriers, and the toric code (Figure 2).

The formalization directly reuses canonical upstream carriers:

- `PaperLib.InformationTheory.Coding.StabilizerCode.Basic`: `PauliOp`, `StabilizerCode`, `CSSCode`, `CSSCode.toStabilizerCode`, `StabilizerCode.IsNontrivialLogical`, `StabilizerCode.numLogicalQubits`.
- `PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct` and `PaperLib.InformationTheory.Coding.CSSCode.DistanceBounds`: `QuantumCoding.CSSCode.hgpHZ` and `QuantumCoding.CSSCode.hgpHX` (wrapped in `hgpCSSCode` with `hX = hgpHZ` and `hZ = hgpHX` to match the paper's `H_X` / `H_Z` convention).
- `TauCeti.InformationTheory.Hamming`, `TauCeti.InformationTheory.Coding.EuclideanDual`, and `TauCeti.InformationTheory.Coding.InformationSet`: `hammingNorm`, `hammingDist`, `Matrix.checkedBy`, `Matrix.generatedBy`, `Matrix.finrank_checkedBy`, `Submodule.euclideanDual`, `TauCeti.exists_isInformationSet`.
- `CslibFrontier.Foundations.Combinatorics.Expander.Bipartite`: `Cslib.Bipartite.IsLeftBounded`, `Cslib.Bipartite.IsVertexExpander`, `Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors`.
- `Mathlib`: `Matrix`, `Matrix.kronecker`, `ZMod 2`, `Finset`, `Equiv.Perm`, `ENat`, `Filter.atTop`, `LinearMap`, `Module.finrank`.

## Module Structure

| Module | File | Contents |
| :--- | :--- | :--- |
| Root umbrella | [Papers/arxiv-2407.20526.lean](Papers/arxiv_2407_20526/) | Public re-export of all six submodules |
| Foundations | [Defs.lean](Papers/arxiv_2407_20526/Defs.lean) | `StabilizerGenerators`, `pauliEnergy`, stabilizer Hamiltonian identity, `PauliPath`, `pauliEnergyBarrier`, Definition 1 (`quantumEnergyBarrierENat`, `quantumEnergyBarrier`), `ClassicalPath`, `classicalEnergyBarrierENat`, `classicalEnergyBarrier`, `cssStabilizerGenerators` |
| Stabilizer barrier | [StabilizerBarrier.lean](Papers/arxiv_2407_20526/StabilizerBarrier.lean) | `IsSparseGenerators`, `IsSparseCSS`, Lemma 1 (`lemma_energy_barrier_stabilizer_only`), Theorem 1 (`thm_energy_barrier_bound_stabilizer`), equality above `w_c * w_q`, CSS matrix-sparsity counterparts |
| Hypergraph product | [HypergraphProduct.lean](Papers/arxiv_2407_20526/HypergraphProduct.lean) | `hgpCSSCode`, `hgpGenerators`, Appendix A reshaping (`reshapeVec`, `reshapeVec_kronecker_mulVec`, `hammingNorm_kronecker_mulVec`), reshaped energy identity, `X`/`Z` swap and transpose dualities, `IsComplementCoordSet`, `IsCanonicalZ`, `IsElementaryCanonicalZ`, completeness (`exists_unique_canonicalZ_equiv`), basis-expansion form, `hgp_numLogicalQubits_eq` |
| Canonical barrier | [CanonicalBarrier.lean](Papers/arxiv_2407_20526/CanonicalBarrier.lean) | `PauliPath.IsSupportedOn`, `columnSum`, Lemma 4 (`lemma_pauli_weight_reduction`), Lemma 2 (`lemma_path_within_subset_col`, `lemma_path_within_subset_row`), exact elementary barriers, Lemma 3 (`lemma_energy_barrier_of_composite_logical`), Proposition 1 (`proposition_canonical_z_energy_barrier`), `iInf_canonicalZ_pauliEnergyBarrier_eq` |
| Main theorem | [MainTheorem.lean](Papers/arxiv_2407_20526/MainTheorem.lean) | Unconditional upper bound (`quantumEnergyBarrierENat_hgp_le_canonical`), tight max and additive `O(1)` bounds (`hgpCanonicalEnergyBarrierENat_le_max`, `hgpCanonicalEnergyBarrierENat_le_add`), Theorem 2 (`thm_hypergraph_ldpc_energy_barrier_enat`, `_of_sparseGenerators`, `_of_parent_degrees`, `_nat`, `_fullRowRank`, `_asymptotic`) |
| Applications | [Applications.lean](Papers/arxiv_2407_20526/Applications.lean) | `IsCodeExpanding`, `classicalEnergyBarrierENat_ge_of_bipartiteVertexExpander`, `exists_twoSided_sparse_expanding_matrix`, joint Theorem 2 quantum expander witness (`exists_thm2_all_four_nontrivial_witness`), toric code witness (`toricCode_witness`) |

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_20526` | Notes |
| :--- | :--- | :--- |
| Energy cost `ε(P)` and Hamiltonian `Ĥ` (`main.tex:73-76`) | `pauliEnergy`, `StabilizerGenerators.hamiltonian`, `inner_hamiltonian_eq_pauliEnergy`, `pauliEnergy_cssStabilizerGenerators` | Exact ground-state expectation identity and binary syndrome weight formula |
| Pauli path `w(P₀, P_t)`, `ε_max(r)`, `Δ(P)` (`main.tex:79-84`) | `PauliPath`, `PauliPath.maxEnergy`, `pauliEnergyBarrier` | Single-qubit steps (`weight (P_i⁻¹ * P_{i+1}) ≤ 1`) |
| Definition 1 (`main.tex:87-94`) | `quantumEnergyBarrierENat`, `quantumEnergyBarrier`, `classicalEnergyBarrierENat`, `classicalEnergyBarrier` | Infimum over nontrivial logical operators (`ℕ∞` and `ℕ`) and classical counterpart |
| Lemma 1 (`main.tex:105-115`) | `lemma_energy_barrier_stabilizer_only`, `pauliEnergyBarrier_le_half_mul_of_mem_stabilizer`, `lemma_energy_barrier_stabilizer_only_css` | Proves both sharp `(w_c / 2) * w_q` and stated `w_c * w_q` bounds |
| Theorem 1 (`main.tex:118-132`) | `thm_energy_barrier_bound_stabilizer`, `thm_energy_barrier_bound_stabilizer_css` | `Δ(Ls) ≤ max (Δ(L), w_c * w_q)` |
| Stabilizer-equivalence remark (`main.tex:133`) | `pauliEnergyBarrier_mul_eq_of_le`, `pauliEnergyBarrier_mul_eq_of_le_css` | `Δ(L) = Δ(Ls)` whenever `w_c * w_q ≤ Δ(L)` or `w_c * w_q ≤ Δ(Ls)` |
| Hypergraph product CSS parity-check matrices and `k = k₁k₂ + k₁ᵀk₂ᵀ` (`main.tex:139-155`) | `hgpCSSCode`, `hgpGenerators`, `isSparseCSS_hgpCSSCode`, `hgp_numLogicalQubits_eq` | Built directly on `QuantumCoding.CSSCode.hgpHZ` and `QuantumCoding.CSSCode.hgpHX` |
| Canonical & elementary logical-`Z` operators (`main.tex:157-175`) | `IsComplementCoordSet`, `exists_isComplementCoordSet`, `IsCanonicalZ`, `IsElementaryCanonicalZ`, `exists_unique_canonicalZ_equiv`, `isCanonicalZ_iff_basis_expansion` | Complete set of logical-`Z` representatives in basis-expansion form |
| Toric code example, Figure 2 (`main.tex:185-192`) | `cyclicRepetitionMatrix`, `toricCode_witness` | For `L ≥ 3`: `k(H)=k(Hᵀ)=1`, `(4,2)` CSS-sparse, `k=2`, `Δ(H)=2`, `Δ_Q ≤ 2` |
| Upper bound on canonical / quantum barrier (`main.tex:196-198`) | `pauliEnergyBarrier_elementary_col`, `pauliEnergyBarrier_elementary_row`, `quantumEnergyBarrierENat_hgp_le_canonical` | Exact elementary barrier equals classical codeword barrier |
| Proposition 1 (`main.tex:201-206`) | `proposition_canonical_z_energy_barrier`, `proposition_canonical_z_energy_barrier_nat`, `iInf_canonicalZ_pauliEnergyBarrier_eq` | Exact canonical-`Z` barrier matches `min(Δ(H₁), Δ(H₂ᵀ))` |
| Lemma 2 (`main.tex:211-214, 324-337`) | `lemma_path_within_subset_col`, `lemma_path_within_subset_row` | Existence of optimal path supported on `V₁ × {α}` or `{β} × C₂` |
| Lemma 3 (`main.tex:217-220, 339-391`) | `lemma_energy_barrier_of_composite_logical`, `iInf_elementaryCanonicalZ_le_of_canonicalZ` | Composite canonical logical-`Z` reduced to elementary canonical logical-`Z` |
| Unconditional additive `O(1)` bound (Abstract & `main.tex:44, 230`) | `hgpCanonicalEnergyBarrierENat_le_max`, `hgpCanonicalEnergyBarrierENat_le_add` | `Δ(H) ≤ Δ_can(H) ≤ max(Δ(H), (w_c / 2) * w_q) ≤ Δ(H) + w_c * w_q` |
| Theorem 2, Eq. (1) (`main.tex:64-67, 235-242`) | `thm_hypergraph_ldpc_energy_barrier_enat`, `_of_sparseGenerators`, `_of_parent_degrees`, `_nat`, `_fullRowRank`, `_asymptotic` | Finite-size (`ℕ∞` and `ℕ`) and asymptotic LDPC family forms |
| Quantum expander application (`main.tex:242`) | `classicalEnergyBarrierENat_ge_of_bipartiteVertexExpander`, `exists_twoSided_sparse_expanding_matrix`, `exists_thm2_all_four_nontrivial_witness` | Bipartite vertex expander bridge (`Cslib.Bipartite.IsVertexExpander`) and joint Theorem 2 witness |
| Appendix A vector reshaping & reshaped energy (`main.tex:257-285`) | `reshapeVec`, `unreshapeMat`, `reshapeVec_kronecker_mulVec`, `hammingNorm_kronecker_mulVec`, `pauliEnergy_hgp_pauliZ` | Exact `(A ⊗ B) v ↦ A V Bᵀ` and `ε(z) = wt(H₁ Z⁽¹⁾ + Z⁽²⁾ H₂)` |
| Column-sum prescription & Lemma 4 (`main.tex:288-321`) | `columnSum`, `lemma_pauli_weight_reduction` | `wt(H₁ z^{1,s}) ≤ wt(H₁ Z⁽¹⁾ + Z⁽²⁾ H₂)` for any `L_c ∈ ker(H₂)` |

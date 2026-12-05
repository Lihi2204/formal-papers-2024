# Formalization of `arXiv:2410.18592`

Lean 4 formalization of Liang Xiong and Jianzhou Liu, *The Role of Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue Distributions* (`arXiv:2410.18592v1`, source file `JMPv2.tex`).

## Scope

- All definitions, constructions, theorems, lemmas, corollaries, numerical examples, counterexamples, and sharp repairs are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_18592`, built on canonical shared `Hypermatrix` (`PaperLib.LinearAlgebra.NonnegativeTensor.*`) and `Matrix` (`PaperLib.LinearAlgebra.Matrix.HMatrix`, `PaperLib.Analysis.Matrix.Perturbation`) carriers.
- **Discrepancies & Refuted Claims**: Several compiled statements in `JMPv2.tex` are false as literally stated. Every such discrepancy is backed by a formally proved counterexample theorem under standard Lean axioms and documented in [Formalization Notes](#formalization-notes). In particular, the reverse direction of Theorem 9 (`JMPv2.tex:895-921`), the `H`-matrix and higher-spin copositivity conclusions of Corollary 3 (`JMPv2.tex:940-945`), and the literal form of Lemma 3(2) / Theorem 6 case (2) (`JMPv2.tex:674, 686-688`) are formally refuted; all repairable claims (Theorems 1–3, 5–8, 10, 14, 16, 18; Lemmas 6–7; Corollaries 2 and 5) are proved in their sharp repaired forms alongside counterexamples to the literal statements.

## Refuted Key Results

- **Theorem 9 (`JMPv2.tex:895-921`, `arXiv:2410.18592`) — reverse implication (`A` symmetric `⇒ 𝒜` strongly symmetric)**:
  Refuted by `Papers.arxiv_2410_18592.not_isStronglySymmetric_of_isSymm_tensorGeneratedMatrix` (with non-vacuity witness `Papers.arxiv_2410_18592.exists_isStronglySymmetric_and_isSymm_tgm`; see [Formalization Notes](#formalization-notes) §3). The valid forward direction (holding for all symmetric, hence all strongly symmetric, tensors) is proved in `Papers.arxiv_2410_18592.isSymm_tensorGeneratedMatrix_of_isSymmetric` and `Papers.arxiv_2410_18592.isSymm_tensorGeneratedMatrix_of_isStronglySymmetric`.
- **Corollary 3 (`JMPv2.tex:940-945`, `arXiv:2410.18592`) — `H`-matrix conclusion and higher-spin (`j ≥ 2`) TGM copositivity for Qi–Xu–Xu strongly symmetric hierarchically dominated nonnegative spin-`j` tensors**:
  Refuted under all standing hypotheses (including Remark 2's strict diagonal condition `s_{kk}(𝒜) < |a_{k⋯k}|`) by `Papers.arxiv_2410_18592.not_corollary_3_tgm_isHMatrix` (spin-1 equal mixture of `+x, +y, +z` coherent states) and for higher-spin copositivity by `Papers.arxiv_2410_18592.not_corollary_3_tgm_copositive_spin_two` (spin-2 `+z` coherent state), paired with standing-hypothesis non-vacuity witness `Papers.arxiv_2410_18592.corollary_3_nonvacuity_spin_one` (see [Formalization Notes](#formalization-notes) §4). The valid conclusions (TGM symmetry, complete positivity, PSD, classicality for **all** integer spins `j ≥ 1`, and TGM copositivity for `j = 1` or under `s_{kk} ≤ |a_{k⋯k}|`) are proved directly from `IsHierarchicallyDominatedNonneg` in `Papers.arxiv_2410_18592.corollary_3_valid_of_isHierarchicallyDominatedNonneg`.
- **Lemma 3(2) (`JMPv2.tex:674`) and Theorem 6 case (2) (`JMPv2.tex:686-688`, `arXiv:2410.18592`) — literal irreducible doubly diagonally dominant condition**:
  Refuted by `Papers.arxiv_2410_18592.not_lemma_3_8_part2_literal` and `Papers.arxiv_2410_18592.not_theorem_6_case2_literal` (see [Formalization Notes](#formalization-notes) §2), and proved under the sharp Li–Tsatsomeros nonzero-edge condition in `Papers.arxiv_2410_18592.isHMatrix_of_isBlockIrreducible_doublyDiagDominant_strict_edge` and `Papers.arxiv_2410_18592.theorem_6_isHTensor_of_irred_conditions`.
- **Downstream results not formalized (depend on refuted claims)**: None — Theorem 10 uses only the valid forward direction of Theorem 9 and is proved in repaired form (`Papers.arxiv_2410_18592.theorem_10_strongly_symmetric_spin_classicality`, with counterexample without `a_{kk⋯k} ≥ 0` in `Papers.arxiv_2410_18592.not_theorem_10_without_nonneg_diag`).

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2410_18592.lean` | Umbrella re-exporting all six submodules |
| `Papers/arxiv_2410_18592/Defs.lean` | Core definitions (`IsHTensor`, `tgmWeight`, `tensorGeneratedMatrix`, `offDiagSliceSum`, matrix dominance classes, `repMatrix`, `IsWeaklyChainedDiagDominantTensor` on canonical `Hypermatrix.digraph`, `IsStronglySymmetric`, Qi–Xu–Xu `IsHierarchicallyDominatedNonneg` with complete positivity and PSD, `offDiagRowSumS`, `IsStrictlySDiagDominant`), Remark 1, Eq. (12), and `0 ∉ σ(𝒜)` for `H`-tensors |
| `Papers/arxiv_2410_18592/MatrixCriteria.lean` | Weighted AM–GM (Lemma 7 + boundary counterexample), Perron–Frobenius `H`-matrix criteria, Lemma 1, Lemma 3 (+ part (2) counterexample and nonzero-edge repair), weakly chained matrix criterion, and matrix Brauer, Ostrowski, and `S`-type inclusion theorems |
| `Papers/arxiv_2410_18592/TensorMatrixBridge.lean` | AM–GM double-counting bound, Theorem 1 (+ counterexample), Theorem 2 (+ counterexample), Theorem 4, Corollary 1, Lemma 4, Lemma 6 (+ counterexample), Theorem 9 (forward proof + converse disproof), Theorem 11, Remark 5, and Theorem 12 |
| `Papers/arxiv_2410_18592/SpinStates.lean` | Pauli matrices and `m`-qubit tensor operators, symmetric subspace projector and `IsSpinState`, Pauli expansion formula, representation tensor `spinRepTensor`, general Pauli-SWAP trace identity, spin coherent states and `IsClassicalSpinState`, Giraud–Braun–Braun spin-1 equivalence (`j = 1`), higher-spin diagonal obstruction `s_{00}(𝒜) ≥ (m-2)(m-3)/2` (`m ≥ 4`), and spin-1 witnesses |
| `Papers/arxiv_2410_18592/HTensorCriteria.lean` | Theorem 3, Lemma 2, Theorem 5, Corollary 2, Theorem 6 (+ literal case (2) disproof), Lemma 5, Theorem 7, Theorem 8 (+ higher-spin obstruction and spin-1 non-vacuity witness), Theorem 10 (+ counterexample without `a_{k⋯k} ≥ 0`), and Corollary 3 (disproofs under all standing hypotheses, non-vacuity witness, and unified valid theorem for all `j ≥ 1`) |
| `Papers/arxiv_2410_18592/EigenvalueInclusion.lean` | Theorem 14 (disproof + sharp repair), Theorem 16 (disproof + repaired theorem), Corollary 4, Theorem 18 (disproof + sharp repair), Corollary 5 (disproof + sharp repair), and Numerical Examples 1 and 2 |

## Source & Attribution

- **Title**: *The Role of Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue Distributions*
- **Author(s)**: Liang Xiong, Jianzhou Liu
- **Copyright**: Copyright © 2024 Liang Xiong, Jianzhou Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18592 (`arXiv:2410.18592v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source inspected: `JMPv2.tex` (`arXiv:2410.18592v1`, Liang Xiong and Jianzhou Liu, *The Role of Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue Distributions*).

During formalization under standard Lean axioms, the following discrepancies were identified in compiled statements of `JMPv2.tex`. Each entry below is backed by a formally proved counterexample theorem in `namespace Papers.arxiv_2410_18592` and, where a sharp repair exists, by a formally proved repaired theorem.

---

### 1. Omitted diagonal nonnegativity condition `|a_{i⋯i}| ≥ s_{ii}(𝒜)` in tensor-generated matrix bridges

- **Locations**: Theorem 1 (`JMPv2.tex:361-363`), Theorem 2 (`JMPv2.tex:487-489`), Theorem 3 (`JMPv2.tex:578-580`), Theorem 5 (`JMPv2.tex:650-652`), Corollary 2 (`JMPv2.tex:662-664`), Theorem 6 (`JMPv2.tex:686-688`), Theorem 7 (`JMPv2.tex:730-732`), and Lemma 6 (`JMPv2.tex:838-840`).
- **Issue**: Remark 2 (`JMPv2.tex:512-514`) states that diagonal dominance is discussed under the standing assumption `|a_{i⋯i}| > s_{ii}(𝒜)`. However, the formal statements of Theorems 1–3, 5–7, Corollary 2, and Lemma 6 omit `|a_{i⋯i}| ≥ s_{ii}(𝒜)` (which ensures the diagonal entries `A_{ii} = |a_{i⋯i}| - s_{ii}(𝒜)` of the tensor-generated matrix `A` are nonnegative, so `|A_{ii}| = |a_{i⋯i}| - s_{ii}(𝒜)`). Without this condition, `A_{ii}` can be strictly negative with `|A_{ii}| = s_{ii}(𝒜) - |a_{i⋯i}|` dominating the off-diagonal row sum, making `A` a strictly diagonally dominant `H`-matrix even when `a_{i⋯i} = 0` and `𝒜` is not diagonally dominant, not an `H`-tensor, and not positive semidefinite.
- **Formally proved counterexamples**:
  - `Papers.arxiv_2410_18592.not_isHTensor_of_isHMatrix_tensorGeneratedMatrix_without_diag_cond` and `Papers.arxiv_2410_18592.not_isDiagDominantTensor_of_isRowDiagDominant_tgm_without_diag_cond`: order-4, dimension-2 real tensor `𝒜` with `a_{0001} = a_{1110} = 1` and all other entries `0`. Its tensor-generated matrix is `A = !![-2/3, 1/3; 1/3, -2/3]`, which is strictly diagonally dominant (hence an `H`-matrix), while `𝒜` is neither diagonally dominant nor an `H`-tensor.
  - `Papers.arxiv_2410_18592.not_isPositiveSemidefiniteTensor_of_isHMatrix_tgm_without_diag_cond`: order-8, dimension-2 real symmetric tensor with `a_{0⋯0} = a_{1⋯1} = 0` and `-1` on permutations of `(0^6, 1^2)` and `(1^6, 0^2)`. Its tensor-generated matrix is `A = !![-16, 12; 12, -16]` (strictly diagonally dominant, hence an `H`-matrix), while `𝒜(1, 1)^8 = -56 < 0`.
- **Sharp repair**: Explicitly including `tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖` (matching Remark 2) makes Theorems 1, 2, 3, 5, 6 (with item 2 below), 7, Corollary 2, and Lemma 6 hold verbatim (`Papers.arxiv_2410_18592.isHTensor_of_isHMatrix_tensorGeneratedMatrix`, `isDiagDominantTensor_of_isRowDiagDominant_tgm`, `isPositiveSemidefiniteTensor_of_even_isSymmetric_isHMatrix_tgm`, etc.).

---

### 2. Irreducible doubly diagonally dominant matrices with a single strict pair (Lemma 3(2) and Theorem 6 case (2))

- **Locations**: Lemma 3 part (2) (`JMPv2.tex:674`) and Theorem 6 (`JMPv2.tex:686-688`) applied to Lemma 3(2).
- **Issue**: Lemma 3(2) asserts that any irreducible doubly diagonally dominant matrix `A` with strict inequality for at least one pair `i ≠ j` is an `H`-matrix. This is false when strict inequality holds only on non-edges of the directed graph of `A`.
- **Formally proved counterexamples**:
  - `Papers.arxiv_2410_18592.not_lemma_3_8_part2_literal`: the `3 × 3` irreducible matrix `A = !![1, 1, 1; 1, 2, 0; 1, 0, 2]` satisfies `|a_{ii}||a_{jj}| ≥ P_i P_j` for all `i ≠ j` with strict inequality for `(1, 2)` (`2 · 2 = 4 > 1 · 1`), yet its comparison matrix annihilates `(2, 1, 1)ᵀ`, so `det M(A) = 0` and `A` is not an `H`-matrix.
  - `Papers.arxiv_2410_18592.not_theorem_6_case2_literal`: viewing the same `3 × 3` matrix as an order-2 tensor `𝒜` (which satisfies `s_{ii}(𝒜) = 0 < |a_{ii}|`), its tensor-generated matrix is `A` itself, yet `𝒜` is not an `H`-tensor.
- **Sharp repair**: Requiring strict inequality `P_{i₀}(A) P_{j₀}(A) < |a_{i₀ i₀}| |a_{j₀ j₀}|` on at least one nonzero off-diagonal entry (`a_{i₀ j₀} ≠ 0`, following Li–Tsatsomeros 1997, Theorem 2.5) makes both Lemma 3(2) and Theorem 6(2) valid (`Papers.arxiv_2410_18592.isHMatrix_of_isBlockIrreducible_doublyDiagDominant_strict_edge`, `Papers.arxiv_2410_18592.theorem_6_isHTensor_of_irred_conditions`).

---

### 3. Converse direction of Theorem 9: symmetry of `A` does not imply strong symmetry of `𝒜`

- **Location**: Theorem 9 (`JMPv2.tex:895-921`).
- **Issue**: Theorem 9 states that a tensor `𝒜` is strongly symmetric if and only if its tensor-generated matrix `A` is symmetric. The forward implication holds (in fact, for every ordinarily symmetric tensor `𝒜`, `A` is symmetric: `Papers.arxiv_2410_18592.isSymm_tensorGeneratedMatrix_of_isSymmetric`). However, the reverse implication is irreparably false: equality of the averaged sums `s_{ij}(𝒜) = s_{ji}(𝒜)` does not imply entrywise equality, and every ordinarily symmetric tensor produces a symmetric tensor-generated matrix without needing to be strongly symmetric.
- **Formally proved disproof**:
  - `Papers.arxiv_2410_18592.not_isStronglySymmetric_of_isSymm_tensorGeneratedMatrix`: order-3, dimension-2 real nonnegative symmetric tensor `𝒜` with `a_{000} = a_{111} = 10`, `a_{π(0,0,1)} = 1`, and `a_{π(1,1,0)} = 2`. It satisfies `s_{ii}(𝒜) < |a_{iii}|` for all `i`, and its tensor-generated matrix `A = !![9, 3; 3, 8]` is symmetric (and strictly diagonally dominant), yet `𝒜` is not strongly symmetric since `[{0,0,1}] = {0,1} = [{1,1,0}]` while `a_{001} = 1 ≠ 2 = a_{110}`.
  - Non-vacuity witness for the valid forward direction: `Papers.arxiv_2410_18592.exists_isStronglySymmetric_and_isSymm_tgm`.

---

### 4. Spin-`j` classicality statements in Section 4 (Theorem 8, Theorem 10, and Corollary 3)

- **Locations**: Theorem 8 (`JMPv2.tex:844-857`), Theorem 10 (`JMPv2.tex:925-931`), and Corollary 3 (`JMPv2.tex:940-945`).
- **Issues**:
  1. **Theorem 8 proof gap & higher-spin diagonal obstruction (`JMPv2.tex:844-857`)**: The proof asserts that positive semidefiniteness of `𝒜` implies classicality of the spin-`j` state by quoting the reverse direction (classicality `⇒ 𝒜 x^{2j} ≥ 0`), which is generally only necessary (not sufficient) for `j ≥ 2`. Moreover, for every integer spin `j ≥ 2` (`m = 2j ≥ 4`), every spin-`j` density matrix satisfies `s_{00}(𝒜) ≥ (2j - 2)(2j - 3) / 2 ≥ 1 = |𝒜_{0⋯0}|` (`Papers.arxiv_2410_18592.tgmWeight_zero_zero_ge_of_isSpinState`, `tensorGeneratedMatrix_zero_zero_nonpos_of_isSpinState`, and `not_exists_spin_state_ge_two_hstand_isHMatrix`), so no spin-`j` state with `j ≥ 2` can simultaneously satisfy `|a_{k⋯k}| ≥ s_{kk}(𝒜)` and have an `H`-matrix tensor-generated matrix. For `j = 1`, positive semidefiniteness of `𝒜` genuinely implies classicality (Giraud–Braun–Braun 2008, proved in `Papers.arxiv_2410_18592.isClassicalSpinState_two_of_isPositiveSemidefiniteTensor`), so under the Remark 2 standing condition `|a_{k⋯k}| ≥ s_{kk}(𝒜)` Theorem 8 holds for all integer `j ≥ 1` (`Papers.arxiv_2410_18592.theorem_8_spin_classicality`) and is non-vacuous at `j = 1` (`theorem_8_nonvacuity_spin_one`).
  2. **Theorem 10 missing nonnegative-diagonal condition (`JMPv2.tex:925-931`)**: Theorem 10 states `|a_{ii⋯i}| ≥ s_{ii}(𝒜)` without requiring `a_{ii⋯i} ≥ 0` (even though its proof invokes Lemma 6, which requires `a_{kk⋯k} ≥ 0`). Without `a_{ii⋯i} ≥ 0`, the claim is false even for spin-1: `Papers.arxiv_2410_18592.not_theorem_10_without_nonneg_diag` shows that the entangled symmetric Bell state `|Ψ⁺⟩⟨Ψ⁺|` has strongly symmetric representation tensor `diag(1, 1, 1, -1)` whose tensor-generated matrix is `I₄` (an `H`-matrix with `|a_{ii}| = 1 ≥ 0 = s_{ii}`), yet `𝒜` is not positive semidefinite and the state is not classical. Adding `a_{kk⋯k} ≥ 0` repairs Theorem 10 (`Papers.arxiv_2410_18592.theorem_10_strongly_symmetric_spin_classicality`).
  3. **Corollary 3 false `H`-matrix and higher-spin copositivity conclusions (`JMPv2.tex:940-945`)**: Corollary 3 asserts that if a spin-`j` representation tensor `𝒜` is a Qi–Xu–Xu (2014) strongly symmetric hierarchically dominated nonnegative tensor, then its tensor-generated matrix `A` is a symmetric `H`-matrix (written "`H`-tensor" in `JMPv2.tex:941`) and a copositive matrix. Both the `H`-matrix conclusion and higher-spin (`j ≥ 2`) TGM copositivity are false:
     - `Papers.arxiv_2410_18592.not_corollary_3_tgm_isHMatrix` refutes the `H`-matrix claim under **all** standing hypotheses including Remark 2's strict diagonal condition `s_{kk}(𝒜) < |a_{k⋯k}|`: the spin-1 equal mixture `ρ = (1/3)(|+x⟩⟨+x|^{⊗ 2} + |+y⟩⟨+y|^{⊗ 2} + |+z⟩⟨+z|^{⊗ 2})` has Qi–Xu–Xu representation weights `h {0, 1} = h {0, 2} = h {0, 3} = 1/3` and strictly positive diagonals `(1, 1/3, 1/3, 1/3)` with `s_{kk} = 0`, yet its TGM comparison matrix annihilates `(1, 1, 1, 1)ᵀ` (`det M(A) = 0`), so `A` is not an `H`-matrix.
     - `Papers.arxiv_2410_18592.not_corollary_3_tgm_copositive_spin_two` refutes TGM copositivity for `j = 2` (`m = 4`): the coherent spin-2 state `|+z⟩⟨+z|^{⊗ 4}` has Qi–Xu–Xu weight `h {0, 3} = 1`, yet `A_{00} = 1 - 3 = -2 < 0`, so `e₀ᵀ A e₀ < 0`.
     - Non-vacuity witness under all standing hypotheses: `Papers.arxiv_2410_18592.corollary_3_nonvacuity_spin_one` (the maximally mixed spin-1 state `maxMixedSpinOne` has `h {0} = 1`, `h {1} = h {2} = h {3} = 1/3`, `s_{kk} = 0 < |a_{kk}|`, and `A = diag(1, 1/3, 1/3, 1/3)` is an `H`-matrix).
     - All valid parts — TGM symmetry, complete positivity, positive semidefiniteness, spin-`j` classicality for **every** integer `j ≥ 1`, and TGM copositivity for `j = 1` (or under `s_{kk} ≤ |a_{k⋯k}|`) — are proved directly from `IsHierarchicallyDominatedNonneg` in `Papers.arxiv_2410_18592.corollary_3_valid_of_isHierarchicallyDominatedNonneg`.

---

### 5. Modified Brauer's Ovals of Cassini set (Theorem 14)

- **Location**: Theorem 14 (`JMPv2.tex:1017-1042`).
- **Issue**: The set `𝒟_{i,j}(𝒜) = {z : (|z - a_{i⋯i}| - s_{ii}(𝒜))(|z - a_{j⋯j}| - s_{jj}(𝒜)) ≤ P_i(A) P_j(A)}` fails to contain eigenvalues `λ` for which both factors `|λ - a_{i⋯i}| - s_{ii}(𝒜)` and `|λ - a_{j⋯j}| - s_{jj}(𝒜)` are negative and their positive product exceeds `P_i(A) P_j(A)`. In the proof (`JMPv2.tex:1040-1041`), the tensor-generated matrix `B` of `ℬ = λℐ - 𝒜` has negative diagonal entries, so `B` being an `H`-matrix does not imply `ℬ` is an `H`-tensor.
- **Formally proved counterexample**: `Papers.arxiv_2410_18592.not_theorem_14_literal` — order-4, dimension-2 real nonnegative strictly diagonally dominant tensor with `a_{0000} = a_{1111} = 10`, `a_{0001} = a_{1110} = 1` (all other entries `0`). Here `λ = 10` is a real `H`-eigenvalue (eigenvector `(1, 0)`), `s_{00} = s_{11} = 2/3`, `P_0 = P_1 = 1/3`, and `(-2/3)(-2/3) = 4/9 > 1/9 = P_0 P_1`, so `10 ∉ 𝒟(𝒜)`.
- **Sharp repair**: Clamping each factor to `max(0, |z - a_{i⋯i}| - s_{ii}(𝒜))` (equivalently taking the union with the inner disks `{z : |z - a_{i⋯i}| ≤ s_{ii}(𝒜)}`) restores the inclusion for all tensors with `m ≥ 2`, `n ≥ 2` (`Papers.arxiv_2410_18592.eigenvalueSet_subset_repairedBrauerSetTensor`, `repairedBrauerSetTensor_eq_union_innerDisks`).

---

### 6. Modified Ostrowski set typo (Theorem 16)

- **Location**: Theorem 16 (`JMPv2.tex:1059-1084`).
- **Issue**: The statement (`JMPv2.tex:1066`) writes `|z - |a_{i⋯i}| + s_{ii}(𝒜)| ≤ P_i(A)^γ Q_i(A)^{1-γ}`, whereas the proof (`JMPv2.tex:1076`) uses `|z - a_{i⋯i}| - s_{ii}(𝒜) ≤ P_i(A)^γ Q_i(A)^{1-γ}`. The literal statement fails whenever `a_{i⋯i}` is negative (or complex).
- **Formally proved counterexample**: `Papers.arxiv_2410_18592.not_theorem_16_literal` — `𝒜 = -10 ℐ` (`m = 2, n = 2`) has eigenvalue `λ = -10`, while `|-10 - |-10| + 0| = 20 > 0`.
- **Sharp repair**: Using `|z - a_{i⋯i}| - s_{ii}(𝒜) ≤ P_i(A)^γ Q_i(A)^{1-γ}` (matching `JMPv2.tex:1076`) yields a valid inclusion theorem for all `γ ∈ [0, 1]` (`Papers.arxiv_2410_18592.eigenvalueSet_subset_modifiedOstrowskiSetTensor`).

---

### 7. Weighted AM–GM equality boundary case (Lemma 7)

- **Location**: Lemma 7 (`JMPv2.tex:1086-1092`).
- **Issue**: The equality characterization `p^γ q^{1-γ} = γ p + (1 - γ) q ↔ p = q` is stated for `0 ≤ γ ≤ 1`, but fails at the boundary values `γ = 0` and `γ = 1`, where equality holds for all `p, q > 0`.
- **Formally proved counterexample & repair**: `Papers.arxiv_2410_18592.weighted_am_gm_eq_iff_boundary_counterexample` (`p = 1, q = 2, γ = 0`), with the inequality proved for all `γ ∈ [0, 1]` (`weighted_am_gm`) and the equality characterization proved for `0 < γ < 1` (`weighted_am_gm_eq_iff`).

---

### 8. Modified `S`-type inclusion sets (Theorem 18 and Corollary 5)

- **Locations**: Theorem 18 (`JMPv2.tex:1160-1205`) and Corollary 5 (`JMPv2.tex:1208-1221`).
- **Issue**: Both statements wrap `|z - a_{i⋯i}| - s_{ii}(𝒜)` in an outer absolute value `||z - a_{i⋯i}| - s_{ii}(𝒜)|`, and Corollary 5 additionally omits the singleton disk `Γ_i^{{i}}(𝒜)`. When `|λ - a_{i⋯i}| < s_{ii}(𝒜)`, the outer absolute value turns a negative quantity positive, allowing an eigenvalue `λ` to escape both the disk and pair sets (the exact same `B_{ii} < 0` failure as in Theorem 14).
- **Formally proved counterexamples**: `Papers.arxiv_2410_18592.not_theorem_18_literal` and `Papers.arxiv_2410_18592.not_corollary_5_literal` — same order-4, dimension-2 nonnegative strictly diagonally dominant tensor (`a_{0000} = a_{1111} = 10`, `a_{0001} = a_{1110} = 1`), `S = {0}`, `λ = 10`.
- **Sharp repair**: Removing the outer absolute value on `|z - a_{i⋯i}| - s_{ii}(𝒜)` repairs Theorem 18 without adding any extra sets (`Papers.arxiv_2410_18592.eigenvalueSet_subset_repairedSTypeSetTensor`), and specializing the repaired Theorem 18 to `S = {i}` (retaining `{z : |z - a_{i⋯i}| ≤ s_{ii}(𝒜)}`) repairs Corollary 5 (`Papers.arxiv_2410_18592.eigenvalueSet_subset_repairedSingletonSet`).

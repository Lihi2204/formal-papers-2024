# Wiener Pairs of Banach Algebras of Operator-Valued Matrices (`arXiv:2407.16416v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered when formalizing Lukas Köhldorfer and Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416v3`, `main.tex`), together with compiling Lean counterexamples on infinite sequence spaces (`ℓ²(ℤ; ℓ²(ℕ; ℂ))`, `ℓ²(ℤ; ℂ)`, and `ℓ²(ℕ; ℂ)`) and the amended theorems proved in the main development.

### 1. Operator-Norm Convergence of Matrix Product Entries (Remark 2.6)

- **Source location**: `main.tex`, lines 357–359 (Remark 2.6).
- **Note**: The remark states that for `A, B ∈ B(ℓ²(X; H))`, each entry `[AB]_{k,l} = ∑_{n ∈ X} A_{k,n} B_{n,l}` converges in the operator-norm topology of `B(H)`. In infinite dimensions this series converges in the strong operator topology (SOT) and need not converge (or even be unconditionally summable) in the operator-norm topology of `B(H)`.
- **Counterexample**: `erratum_rem26_opMatrix_comp_not_summable` in [Errata.lean](Papers/arxiv_2407_16416/Errata.lean) exhibits unitary/isometric operators `A, B` on `ℓ²(erratumIndexZ; ℓ²(ℕ; ℂ))` with `‖(opMatrix A k₀ n).comp (opMatrix B n k₀)‖ = 1` for every `n : erratumIndexZ`, so the entrywise composition series is not summable in operator norm.
- **Amended formalization**: `opMatrix_comp_hasSum_sot` in [Common.lean](Papers/arxiv_2407_16416/Common.lean) proves SOT convergence `HasSum (fun n ↦ opMatrix A k n (opMatrix B n l x)) (opMatrix (A ∘L B) k l x)` for every `x : H`, and `opMatrix_comp_hasSum_norm` proves operator-norm convergence whenever `Summable (fun n ↦ ‖opMatrix A k n ∘L opMatrix B n l‖)`.

### 2. Weighted Schur Norm Limit Along Approximating Weights (Lemma 3.9)

- **Source location**: `main.tex`, lines 637–642 (Lemma 3.9) and its proof application at line 662 (proof of Theorem 3.10).
- **Note**: The lemma states `lim_{n→∞} ‖A‖_{S^1_{ν_n}} = ‖A‖_{S^1_ν}` for self-adjoint `A ∈ S^1_ν`. Because `ν_n(x) = ν(x)^{1/n}` decreases pointwise to `1` on compact sets (and to `1` at every lattice point), the weighted `S^1_{ν_n}` norm of a self-adjoint matrix converges to the *unweighted* Schur norm `‖A‖_{S^1}`, which is what line 662 in the proof of Theorem 3.10 actually uses.
- **Counterexample**: `erratum_lem39_approx_norm_not_tendsto` in [Errata.lean](Papers/arxiv_2407_16416/Errata.lean) evaluates `A = E_{0,1} + E_{1,0}` for `ν = polyWeight 1` on `erratumIndexZ ⊆ ℝ¹`, showing `IsSelfAdjoint A`, `‖A‖ = 2`, and `Tendsto (fun n ↦ ‖toApproxSchur hν n A‖) atTop (𝓝 1)`.
- **Amended formalization**: `SchurMatrix.tendsto_norm_approx_schur_unweighted` in [SchurInverseClosed.lean](Papers/arxiv_2407_16416/SchurInverseClosed.lean) proves `Tendsto (fun n ↦ ‖toApproxSchur hν n A‖) atTop (𝓝 ‖toUnweightedSchur hν.one_le A‖)` for all `A : SchurMatrix ν 1 X H`, which yields the intended spectral-radius inequality in `SchurMatrix.schur_spectralRadius_eq`.

### 3. Subconvolutivity Inequality in Off-Diagonal Decay Algebras (Lemma 4.1, Eq. (4.3))

- **Source location**: `main.tex`, lines 688–698 (Lemma 4.1, Eq. (4.3)).
- **Note**: Eq. (4.3) writes `∑_{n ∈ X} ν(k - n)⁻¹ ν(n - l)⁻¹ < C ν(k - l)` instead of the subconvolutivity bound `∑_{n ∈ X} ν(k - n)⁻¹ ν(n - l)⁻¹ ≤ C ν(k - l)⁻¹` (cf. Remark 4.2, line 701). Under the literal un-inverted bound with `ν(k - l)` on the right-hand side, `J_ν` need not be closed under matrix multiplication.
- **Counterexample**: `erratum_lem41_literal_v2_fails_algebra_closure` in [ErrataLemma41.lean](Papers/arxiv_2407_16416/ErrataLemma41.lean) constructs an admissible weight `ν` on `ℝ¹` satisfying both Eq. (4.2) (`∑_l ν(k - l)⁻¹ ≤ 8`) and the literal inequality Eq. (4.3) (`< 9 * ν(k - l)`) on `erratumIndexZ`, together with `A ∈ J_ν` of norm `1` whose square `opMatrixMul A A` has `jaffardENorm ν erratumIndexZ (opMatrixMul A.toMatrix A.toMatrix) = ⊤`.
- **Amended formalization**: `JaffardMatrix.mulOfSubconv` and `JaffardMatrix.ringOfSubconv` in [JaffardSpace.lean](Papers/arxiv_2407_16416/JaffardSpace.lean) and `jaffard_inverseClosed_and_symmetric_of` in [OffDiagonalJaffard.lean](Papers/arxiv_2407_16416/OffDiagonalJaffard.lean) assume the inverse-weight subconvolutivity condition `∑_{n ∈ X} ν(k - n)⁻¹ ν(n - l)⁻¹ ≤ C ν(k - l)⁻¹`.

### 4. Involution Isometry and Commutator Symmetry in Section 4 and Section 6 (Eq. (4.4), Eq. (6.1), Eq. (6.3), and Step 2 of Theorem 6.3)

- **Source locations**:
  - `main.tex`, lines 705–707 (Eq. (4.4)) for `‖|A‖|_{J_ν}`.
  - `main.tex`, lines 911–914 (Eq. (6.1)) for `‖|A‖|_{D(δ^α)}`.
  - `main.tex`, lines 934–943 (Eq. (6.3) and Step 2 of Theorem 6.3) for `δ_j(A) = [M_j, A]`.
- **Discrepancies**:
  1. Left-regular operator norms `sup_{‖B‖=1} ‖A * B‖` on a `⋆`-algebra whose underlying norm is isometric under `⋆` need not themselves satisfy `‖|A^*‖| = ‖|A‖|`.
  2. In Step 2 of Theorem 6.3, the un-rotated real commutator `δ_j(A) = [M_j, A]` with matrix entries `(k_j - l_j) A_{k,l}` is skew-symmetric rather than symmetric under involution (`δ_j(A^*) = -(δ_j(A))^*`, since `((l_j - k_j) A_{l,k}^*) = -((k_j - l_j) A_{l,k})^*`). Multiplying by `i` (`δ_j(A) = i [M_j, A]` with entries `i (k_j - l_j) A_{k,l}`) makes each `δ_j` a symmetric closed `⋆`-derivation (`δ_j(A^*) = δ_j(A)^*`) without changing entrywise norms `|i (k_j - l_j)| = |k_j - l_j|`.
- **Counterexamples**:
  - `erratum_eqnorm_jaffardOpNorm_not_star_isometry` in [ErrataEqnorm.lean](Papers/arxiv_2407_16416/ErrataEqnorm.lean) constructs `A ∈ J_{ν_2}(ℕ; ℂ)` with `jaffardOpNorm hv2 (star A) ≤ 1 < 2 ≤ jaffardOpNorm hv2 A`.
  - `erratum_realCommutator_star_sign` in [ErrataEqnorm.lean](Papers/arxiv_2407_16416/ErrataEqnorm.lean) exhibits `a, b ∈ S^1_{ν_1}(ℕ; ℂ)` where `b` is the un-rotated commutator `[M_0, a]` and `star b = -(b')` for `b' = [M_0, star a]`, with `star b ≠ b'`.
  - `erratum_eqnorm_anisotropic_not_star_isometry` in [ErrataEqnorm.lean](Papers/arxiv_2407_16416/ErrataEqnorm.lean) constructs `A ∈ D(δ^{![5]})` over `S^1_{ν_1}(ℕ; ℂ)` with `eqnorm 𝒜 ![5] (star A) ≤ 12 < 189 / 12 ≤ eqnorm 𝒜 ![5] A`.
- **Amended formalization**: `JaffardMatrix.jaffardSymOpNorm` ([JaffardSpace.lean](Papers/arxiv_2407_16416/JaffardSpace.lean)) defines a submultiplicative, star-isometric norm equivalent to `‖·‖_{J_ν}` (while `jaffardSolidMatrixAlgebra` in [OffDiagonalJaffard.lean](Papers/arxiv_2407_16416/OffDiagonalJaffard.lean) equips `J_s` with the `B_{ν_δ, s - δ}` Banach `⋆`-algebra norm satisfying `‖star A‖ = ‖A‖`). For anisotropic algebras, `AnisotropicSolidAlgebra` ([AnisotropicDecay.lean](Papers/arxiv_2407_16416/AnisotropicDecay.lean)) equips `AnisotropicCarrier 𝒜 α := (coordDerivations 𝒜).IterDomain α` with the binomial-weighted graph norm `∑ β ≤ α, (multiBinom α β : ℝ) * ‖δ^β x‖` from `PaperLib.Analysis.StarAlgebra.DerivationInverse`, which is an equivalent Banach `⋆`-algebra norm satisfying `‖star x‖ = ‖x‖`, while [AnisotropicDecay.lean](Papers/arxiv_2407_16416/AnisotropicDecay.lean) also formalizes `eqnorm` and proves `eqnorm_equiv_norm`, `eqnorm_mul_le`, and `eqnorm_star_le`. Meanwhile, `coordDiffWeight j k l = Complex.I * ((k.1 j - l.1 j : ℝ) : ℂ)` yields symmetric commuting closed `⋆`-derivations `coordDerivation` and `coordDerivations` in [AnisotropicDecay.lean](Papers/arxiv_2407_16416/AnisotropicDecay.lean).

## Source & Attribution

- **Title**: *Wiener pairs of Banach algebras of operator-valued matrices*
- **Author(s)**: Lukas Köhldorfer, Peter Balazs
- **Copyright**: Copyright © 2025 Lukas Köhldorfer, Peter Balazs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16416 (`arXiv:2407.16416v3`); DOI: https://doi.org/10.1016/j.jmaa.2025.129525; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Summary

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries of Sections 1–6 of Lukas Köhldorfer and Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416v3`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where a literal statement or norm choice in the source preprint requires a mathematical correction (Remark 2.6, Lemma 3.9, Lemma 4.1 Eq. (4.3), left-regular involution isometry in Eq. (4.4) and Eq. (6.1), and the sign of the un-rotated commutator in Eq. (6.3)), the formalization proves the sharp amended statements in the main modules and ships compiling Lean counterexamples to the literal claims on `ℓ²(X; H)` (with `H = ℓ²(ℕ; ℂ)` or `ℂ`) in `## Formalization Notes`.

## Section-to-Module Map

- **Sections 1–2 (Wiener pairs, Hulanicki's lemma, admissible weights, relatively separated index sets, Bochner sequence spaces, and `B(ℓ²(X; H))` matrices)**: [Common.lean](Papers/arxiv_2407_16416/Common.lean) (`IsWienerPair`, `hulanicki_proposition`, `hulanicki_proposition_gelfand`, `admissible_props`, `separatedlemma_a`, `separatedlemma_b`, `weightedLp_bochnerDualEquiv`, `riesz_thorin_bochner`, `lemma_bounded_two_of_clm`, `lemma_bounded_two_of_fullDomain`, `opMatrix_comp_hasSum_sot`, `opMatrix_comp_hasSum_norm`, `adjoint_matrix`, `SolidMatrixAlgebra`).
- **Section 3 (Weighted Schur-type algebras `S_ν^p` and spectral invariance)**:
  - [SchurSpace.lean](Papers/arxiv_2407_16416/SchurSpace.lean): Banach space structure on `SchurMatrix`, `SchurMatrix.topEquivWeightedLp`, and Schur's boundedness criterion `SchurMatrix.schurImpliesBounded`.
  - [SchurAlgebra.lean](Papers/arxiv_2407_16416/SchurAlgebra.lean): Banach `⋆`-algebra structure on `SchurMatrix ν 1 X H`, solid matrix algebra embedding `SchurMatrix.solidMatrixAlgebra`, and polynomial-weight spectral radius identity `SchurMatrix.spectralRadius_polyWeight_eq_unweighted`.
  - [SchurInverseClosed.lean](Papers/arxiv_2407_16416/SchurInverseClosed.lean): Barnes spectral-radius identity and polynomial Wiener pair (`barnes_polyWeight_isWienerPair`), Gröchenig–Leinert approximation sequence `toApproxSchur` and norm limit `tendsto_norm_approx_schur_unweighted`, and inverse-closedness / symmetry of `S_ν^1` (`schur_spectralRadius_eq`, `schur_isWienerPair`, `schur_isSymmetricStarAlgebra`).
- **Section 4 (Jaffard-type off-diagonal decay algebras `J_ν` and Brandenburg algebras `B_{u,s}`)**:
  - [JaffardSpace.lean](Papers/arxiv_2407_16416/JaffardSpace.lean): `JaffardMatrix`, subconvolutivity algebra criteria `JaffardMatrix.mulOfSubconv` and `JaffardMatrix.ringOfSubconv`, and symmetrized operator norm `JaffardMatrix.jaffardSymOpNorm`.
  - [OffDiagonalJaffard.lean](Papers/arxiv_2407_16416/OffDiagonalJaffard.lean): Brandenburg algebras `BusMatrix` (`brandenburg_spectralRadius_eq`, `brandenburg_isWienerPair`, `brandenburg_isSymmetricStarAlgebra`) and Jaffard's lemma (`jaffard_inverseClosed_and_symmetric_of`, `jaffard_inverseClosed_and_symmetric`).
- **Section 5 (Operator-valued Baskakov–Gohberg–Sjöstrand algebras `C_ν`)**:
  - [BaskakovBasic.lean](Papers/arxiv_2407_16416/BaskakovBasic.lean): `BaskakovMatrix`, side-diagonal decomposition `sideDiagOp`, and boundedness embedding `toOpOfOneLe`.
  - [BaskakovAlgebra.lean](Papers/arxiv_2407_16416/BaskakovAlgebra.lean): Banach `⋆`-algebra structure, modulation-operator / weighted-convolution bridge `toWeightedConv`, and spectral invariance (`baskakov_isWienerPair`, `baskakov_isSymmetricStarAlgebra`, `baskakov_spectrum_eq`).
- **Section 6 (Anisotropic decay algebras `D(δ^α)` via commuting coordinate derivations)**:
  - [AnisotropicDecay.lean](Papers/arxiv_2407_16416/AnisotropicDecay.lean): one-dimensional and commuting closed `⋆`-derivation Wiener-pair theorems (`derivation_dim_one_wienerPair`, `commuting_derivations_inverseClosed`), rotated coordinate derivations `coordDerivation` and `coordDerivations`, characterization `mem_iterDomain_iff_anisoDecay`, and `anisotropicA`.
  - [AnisotropicExamples.lean](Papers/arxiv_2407_16416/AnisotropicExamples.lean): anisotropic polynomial, Schur, and Baskakov–Gohberg–Sjöstrand corollaries (`anisotropicpolynomial`, `anisotropicschur`, `anisotropicCv`).
- **Counterexamples and intended-domain witnesses**:
  - [Errata.lean](Papers/arxiv_2407_16416/Errata.lean), [ErrataLemma41.lean](Papers/arxiv_2407_16416/ErrataLemma41.lean), [ErrataEqnorm.lean](Papers/arxiv_2407_16416/ErrataEqnorm.lean): compiling counterexamples to the source discrepancies listed in `## Formalization Notes`.
  - [Witnesses.lean](Papers/arxiv_2407_16416/Witnesses.lean): non-diagonal bounded operators on `ℓ²(ℕ; ℂ)` over `ℤ² ∪ {(1/2, 0)} ⊆ ℝ²` and `ℤ²` witnessing joint satisfiability of the main theorems (`witness_intended_domain_irregTwoD`, `witness_baskakov_non_diagonal`).
- **Root export**: [../arxiv_2407_16416.lean](Papers/arxiv_2407_16416/).

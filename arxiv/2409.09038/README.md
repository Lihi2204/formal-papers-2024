# Joint Spectrum of Matrix and Operator Tuples on Spaces over Bicomplex Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite compiled lines of `main.tex` (`arXiv:2409.09038v1` / `arXiv:2409.09038v1`, 2024-08-26, strictly up to `\end{document}` at line 380). Every discrepancy below is backed by a compiling Lean 4 counterexample proved on canonical carriers satisfying all standing assumptions of the paper under standard Lean axioms.

### 1. Diagonal Tuples of Simultaneous Triangularization vs. Restricted Spectrum

- **Location**: Section 2, `main.tex`, lines 224–226.
- **Preprint statement**: Given a commuting bicomplex matrix tuple `(A₁, …, A_m)` with simultaneous bicomplex unitary upper-triangularization `V A_j V^*` (`V = e₁ U' + e₂ U''`), the preprint states that the `d` diagonal tuples of `V A_j V^*` constitute the restricted spectrum `σ_{r,p}(A₁, …, A_m) = { (λ_i^1, …, λ_i^m) | i = 1, …, d }`.
- **Note**: Every diagonal tuple `i ↦ (V A_j V^*)_{i,i}` belongs to `σ_{r,p}(A)` (`diag_mem_bcMatrixRestrictedSpectrum_of_isUpperTriangular`), and `σ_{r,p}(A)` equals the Cartesian pairing over independent indices `(p₁, p₂) ∈ Fin d × Fin d` of the `e₁`- and `e₂`-diagonal tuples (`bcMatrixRestrictedSpectrum_eq_range_diag_pair`). However, for `d ≥ 2`, the `d` simultaneous diagonal tuples (`i = p₁ = p₂`) can miss off-diagonal pairings `(p₁, p₂)` with `p₁ ≠ p₂`, so `|σ_{r,p}(A)|` can be up to `d² > d`.
- **Counterexample and formalization**: `Papers.arxiv_2409_09038.exists_not_bcMatrixRestrictedSpectrum_eq_range_diag` in [MatrixSpectrum.lean](Papers/arxiv_2409_09038/MatrixSpectrum.lean) exhibits `A : Fin 1 → Matrix (Fin 2) (Fin 2) BC` with `A 0 = diag(0, 1)` where `σ_{r,p}(A)` has cardinality `4` while any simultaneous diagonalization has at most `2` diagonal tuples; `bcMatrixRestrictedSpectrum_eq_range_diag_pair` states the exact Cartesian pairing identity.

### 2. Omitted Exponent Inside the Complex Tuple Operator Norm

- **Location**: Section 2, `main.tex`, lines 235–239.
- **Preprint statement**: The preprint writes `‖T₁‖_p = sup_{‖x₁‖_p = 1} (∑_{j=1}^m ‖A_j' x₁‖_p)^{1/p}` (and analogously for `‖T₂‖_p`) alongside the spectral radius inequality `r_p(T) ≤ ‖T‖_p = √((‖T₁‖_p + ‖T₂‖_p) / 2)`.
- **Note**: The inner norm `‖A_j' x₁‖_p` is missing the exponent `p` needed for `1`-homogeneity of `‖T₁‖_p`. With the literal unexponentiated sum `∑ j, ‖A_j' x₁‖_p`, scaling `(A₁, …, A_m)` by `t > 0` scales `‖T₁‖_p` as `t^{1/p}` while `r_p(T)` scales as `t^{1/2}`, causing `r_p(T) ≤ ‖T‖_p` to fail even for a `1 × 1` scalar matrix (`m = 1, d = 1, p = 2, A₀ = [4]`, giving `√2 < 2`).
- **Counterexample and formalization**: `Papers.arxiv_2409_09038.exists_not_bcSpectralRadius_le_literal_opNorm` in [MatrixSpectrum.lean](Papers/arxiv_2409_09038/MatrixSpectrum.lean) disproves the inequality with the literal unexponentiated norm on `A₀ = [4]` at `p = 2`; `tupleOpNorm`, `bcTupleOpNorm`, and `bcSpectralRadius_le_bcTupleOpNorm` restore the inner exponent `p` (`‖A_j' x₁‖_p ^ p`) and prove `r_p(A) ≤ ‖A‖_p` for all `1 ≤ p`, `0 < d`, and commuting tuples `A`.

### 3. Unboundedness of the Bicomplex Joint Approximate Point Spectrum

- **Location**: Section 1 (`main.tex`, line 197) and Section 3 (lines 326–337).
- **Preprint statement**: The introduction states that "the joint approximate spectrum is bounded whereas the other parts are un bounded," and Section 3 deduces only the one-way inclusion `σ_{ap}(T₁, T₂) ⊂ (σ_{ap}(T₁', T₂') e₁ + (ℂ × ℂ) e₂) ∪ ((ℂ × ℂ) e₁ + σ_{ap}(T₁'', T₂'') e₂)`.
- **Note**: Both inclusions hold, yielding exact set equality (`bcJointApproxPointSpectrum_eq_union` / `bcJointApproxPointSpectrum_eq_idem_union`): whenever `(μ₁, μ₂) ∈ σ_{ap}(T₁', T₂')` with approximate unit eigenvectors `u_n ∈ e₁ H`, every pair `((μ₁, μ₂) e₁ + (γ₁, γ₂) e₂)` for arbitrary `(γ₁, γ₂) ∈ ℂ × ℂ` lies in `σ_{ap}(T₁, T₂)` using the same sequence `u_n` (`e₂ • u_n = 0`). Consequently, `σ_{ap}(T₁, T₂)` is unbounded whenever it is nonempty (`bcJointApproxPointSpectrum_unbounded`), while the complex component spectra `σ_{ap}(T₁', T₂')` and `σ_{ap}(T₁'', T₂'')` remain bounded (`isBounded_complexJointApproxPointSpectrum`).
- **Counterexample and formalization**: `Papers.arxiv_2409_09038.exists_not_isBounded_bcJointApproxPointSpectrum` in [OperatorWitnesses.lean](Papers/arxiv_2409_09038/OperatorWitnesses.lean) constructs commuting diagonal operators `T₁ = diag(1, 2)`, `T₂ = diag(3, 4)` on `WithLp 2 (Fin 2 → BC)` whose `bcJointApproxPointSpectrum` is unbounded; `bcJointApproxPointSpectrum_eq_union` and `bcJointApproxPointSpectrum_unbounded` establish the full characterization.

### 4. Disjointness Subtraction in the Bicomplex Joint Residual Spectrum

- **Location**: Section 3, `main.tex`, Theorem at lines 344–348.
- **Preprint statement**: For a commuting bounded operator pair `(T₁, T₂)`, the preprint states
  `σ_r(T₁, T₂) = conj(σ_p(T₁'*, T₂'*)) e₁ + (ℂ × ℂ) e₂ ∪ (ℂ × ℂ) e₁ + conj(σ_p(T₁''*, T₂''*)) e₂`.
- **Note**: Under Dash's (1973) definition of the joint residual spectrum (`bcJointResidualSpectrum`), points in the joint point spectrum `σ_p(T₁, T₂)` are excluded (matching the dense-range equivalence `mem_bcJointResidualSpectrum_iff_not_dense_range`). If `μ* ∈ σ_p(T₁'*, T₂'*)` while `γ ∈ σ_p(T₁'', T₂'')`, then `λ = μ e₁ + γ e₂` lies in the right-hand union above yet also lies in `σ_p(T₁, T₂)` (via an `e₂ H`-eigenvector) and hence not in `σ_r(T₁, T₂)`. The same exclusion also shows that the direct componentwise union `{ λ | λ' ∈ σ_r(T₁', T₂') } ∪ { λ | λ'' ∈ σ_r(T₁'', T₂'') }` does not equal `σ_r(T₁, T₂)` in general.
- **Counterexample and formalization**: `Papers.arxiv_2409_09038.exists_not_bcJointResidualSpectrum_eq_union` in [OperatorWitnesses.lean](Papers/arxiv_2409_09038/OperatorWitnesses.lean) exhibits commuting bounded operators `(shiftLeftIdSum, 0)` on `BicomplexHilbertSum (lp 2 ℂ) (lp 2 ℂ)` at `λ = (e₂, 0)`, disproving both the preprint's literal union formula and the naive componentwise residual-spectrum union; `bcJointResidualSpectrum_eq_union_sdiff` establishes the exact equality after subtracting `bcJointPointSpectrum T₁ T₂`.

## Source & Attribution

- **Title**: *Joint spectrum of matrix and operator tuples on spaces over bi complex numbers*
- **Author(s)**: Akshay Rane
- **Copyright**: Copyright © 2024 Akshay Rane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09038 (`arXiv:2409.09038v1`, `arXiv:2409.09038v1`, submitted 2024-08-26); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled mathematical content of Akshay S. Rane's preprint `arXiv:2409.09038v1` (`main.tex`, lines 1–380 up to `\end{document}`) in Lean 4 inside `namespace Papers.arxiv_2409_09038`.

- **Discrepancies and repairs**: Four mathematical statements in `main.tex` fail literally as written; each is documented with a compiling Lean counterexample in `## Formalization Notes` alongside its amended theorem:
  1. Simultaneous bicomplex unitary upper-triangularization diagonal tuples form a subset of the restricted spectrum (`diag_mem_bcMatrixRestrictedSpectrum_of_isUpperTriangular`), whereas equality requires pairing independent `e₁`- and `e₂`-diagonal indices (`bcMatrixRestrictedSpectrum_eq_range_diag_pair`; disproved as literal diagonal equality in `exists_not_bcMatrixRestrictedSpectrum_eq_range_diag`).
  2. Restoring the omitted `p`-th power inside the complex tuple operator norm yields `bcSpectralRadius_le_bcTupleOpNorm` for all `1 ≤ p` and `0 < d` (literal formula disproved in `exists_not_bcSpectralRadius_le_literal_opNorm`).
  3. The bicomplex joint approximate point spectrum satisfies exact union equality (`bcJointApproxPointSpectrum_eq_union`) and is unbounded whenever nonempty (`bcJointApproxPointSpectrum_unbounded`; contradicting the boundedness claim in the introduction via `exists_not_isBounded_bcJointApproxPointSpectrum`).
  4. Under Dash's disjoint residual spectrum convention, the idempotent cylinder union requires removing `bcJointPointSpectrum` (`bcJointResidualSpectrum_eq_union_sdiff`; literal union and naive componentwise union disproved in `exists_not_bcJointResidualSpectrum_eq_union`).
- **Typographical normalizations**: Minor TeX typographical slips in `main.tex`—right-additivity notation `<x+z>` in Section 1, strict `<` instead of `≤` in the hyperbolic triangle inequality, the domain typo `T^* : H_2 \to H_1` in the definition of `bcAdjoint`, missing `m` on `\mathbb{C} e_1`/`\mathbb{C} e_2` in Section 2, and the omitted outer square root on the direct-sum Euclidean norm in Section 3—are normalized directly in the formal definitions.

## Module Structure

- [Papers/arxiv_2409_09038.lean](Papers/arxiv_2409_09038/): Root export module re-exporting all six formalization modules.
- [BicomplexAlgebra.lean](Papers/arxiv_2409_09038/BicomplexAlgebra.lean): Bicomplex scalars `BC = Multicomplex ℝ 2`, imaginary/hyperbolic units, the three conjugations (`barConj`, `daggerConj`, `starConj`), canonical idempotents `e₁`, `e₂`, hyperbolic algebra `Hyp` and cone, Euclidean and hyperbolic norms, `BicomplexInnerProductModule`, `BicomplexHilbertSpace`, and finite-dimensional `Fin d → BC` / `WithLp 2 (Fin d → BC)` models.
- [BicomplexHilbert.lean](Papers/arxiv_2409_09038/BicomplexHilbert.lean): Bounded `BC`-linear operator decomposition (`bcOperatorEquiv`, `bcOperator_idem_decomp`), bicomplex adjoint `bcAdjoint` and `bcAdjoint_idem_decomp`, infinite-dimensional `lp (fun _ : ℕ ↦ BC) 2`, `BicomplexHilbertSum`, `WithLp 2 (H₁ × H₂)`, and non-vacuity witnesses.
- [MatrixSpectrum.lean](Papers/arxiv_2409_09038/MatrixSpectrum.lean): Section 2 bicomplex matrix joint point spectrum, restricted spectrum, simultaneous bicomplex unitary upper-triangularization, `ℓ^p` geometric spectral radius inequality, and Section 2 counterexamples.
- [KoszulVasilescu.lean](Papers/arxiv_2409_09038/KoszulVasilescu.lean): Complex Koszul complex, Vasilescu's `2 × 2` block characterization (`isUnit_vasilescuBlock_iff`), boundedness of complex Taylor and approximate point spectra, and Dash's residual spectrum equivalence.
- [OperatorJointSpectrum.lean](Papers/arxiv_2409_09038/OperatorJointSpectrum.lean): Section 3 bicomplex operator Taylor joint spectrum (`bcJointSpectrum`), approximate point spectrum (`bcJointApproxPointSpectrum`), point spectrum (`bcJointPointSpectrum`), and repaired residual spectrum (`bcJointResidualSpectrum`) with unboundedness and dense-range characterizations.
- [OperatorWitnesses.lean](Papers/arxiv_2409_09038/OperatorWitnesses.lean): Concrete finite- and infinite-dimensional Section 3 operator witnesses and Section 3 counterexamples.
